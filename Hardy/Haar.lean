import Hardy.Integrate
noncomputable section
namespace Hardy
open Filter Topology Polynomial
variable {A : Partition} {t : Vertex → ℝ}

/-- Standard finite-torus identities. c and r are the weighted coefficients at
ξ and -ξ. The geometric progression b is arbitrary, even b=1 is allowed.
No injectivity or order preservation is required of the character map. -/
structure ProductFejer (C : Coordinates A t) (k : ℕ) where
  dim : ℕ
  grid : ℕ → Finset Freq
  size : ∀ a i, i ∈ grid a → i.length = dim
  digit : ∀ a i, i ∈ grid a → ∀ j ∈ i, |j| ≤ (a:ℤ)
  c : ℕ → Freq → C.Y →ₗ[ℂ] ℂ
  r : ℕ → Freq → C.Y →ₗ[ℂ] ℂ
  low : ∀ (f : C.Y), f.val ∈ C.cone k false → ∀ a i, i ∈ grid a → c a i f ≠ 0 → 0 ≤ leading i
  high : ∀ (g : C.Y), g.val ∈ C.cone k true → ∀ a i, i ∈ grid a → r a i g ≠ 0 → leading i < 0
  sup₁ : ∀ a (b : ℤ) (f : C.Y) (s : ℝ), 0 ≤ s → Small f.val s → ∀ z : ℂ, ‖z‖ = 1 →
    ‖∑ i ∈ grid a, c a i f * z ^ encode b i‖ ≤ s
  sup₂ : ∀ a (b : ℤ) (f : C.Y) (s : ℝ), 0 ≤ s → Small f.val s → ∀ z : ℂ, ‖z‖ = 1 →
    ‖∑ i ∈ grid a, r a i f * z ^ (-encode b i)‖ ≤ s
  haar : box C.Y C.Y →ₗ[ℂ] ℂ
  short : ShortForm haar
  one : ∀ u, (∀ x : Sample, x.depth = k → u.val (x,x) = 1) → haar u = 1
  parseval : ∀ (u : box C.Y C.Y) (f g : C.Y), u.val = rect f.val g.val →
    Tendsto (fun a => ∑ i ∈ grid a, c a i f * r a i g) atTop (𝓝 (haar u))
  avg : ℕ → ℤ → box C.Y C.Y →ₗ[ℂ] ℂ
  bound : ∀ a b, ShortForm (avg a b)
  orth : ∀ (u : box C.Y C.Y) (f g : C.Y), u.val = rect f.val g.val → ∀ a (b : ℤ),
    avg a b u = ∑ i ∈ grid a, ∑ j ∈ grid a,
      if encode b i = encode b j then c a i f * r a j g else 0

def assembled (F : Boxes t) (A : Partition)
    (ha : ∀ v (f : Fin (width v) → ℂ), Measurable (fun z => f (A.arc v z)))
    (l : Form UnitZ) (h : Contractive l)
    (hl : ∀ i j : ℤ, l (fun z => z.val^i * z.val^(-j)) = if i = j then 1 else 0)
    (k : ℕ) : ProductFejer (coordinates F A ha) k where
  dim := (F k).dim
  grid := (F k).grid
  size := (F k).size
  digit := (F k).digit
  c a i := ((F k).c a i).comp ((piece k).comp (cylinder Set.univ).subtype)
  r a i := ((F k).r a i).comp ((piece k).comp (cylinder Set.univ).subtype)
  low f hf a i hi hn := le_of_not_gt fun e => hn ((hf a i hi).1 e)
  high f hf a i hi hn := lt_of_not_ge fun e => hn ((hf a i hi).2 rfl e)
  sup₁ a b f s hs hf z hz := by
    have hh := (F k).contraction a (curvePoint b ⟨z,hz⟩) (piece k f.val) s hs (fun x => hf _)
    rw [(F k).left_curve a b _ _ (piece_regular f.property k)] at hh
    exact hh
  sup₂ a b f s hs hf z hz := by
    have hh := (F k).contraction a (curvePoint b ⟨z,hz⟩) (piece k f.val) s hs (fun x => hf _)
    rw [(F k).right_curve a b _ _ (piece_regular f.property k)] at hh
    exact hh
  haar := (F k).integral.comp ((pull (fun x => (sample k x,sample k x))).comp
    (box (cylinder Set.univ) (cylinder Set.univ)).subtype)
  short u r hr hb := (F k).bound _ _ hr (fun x => hb (sample k x,sample k x))
  one u hu := by
    change (F k).integral (fun x => u.val (sample k x,sample k x)) = 1
    rw [show (fun x => u.val (sample k x,sample k x)) = 1 from funext fun _ => hu _ rfl]
    exact (F k).mass
  parseval u f g e := by
    change Tendsto (fun a => ∑ i ∈ (F k).grid a, (F k).c a i (piece k f.val) *
      (F k).r a i (piece k g.val)) atTop (𝓝 ((F k).integral (fun x => u.val (sample k x,sample k x))))
    rw [e]
    exact (F k).parseval _ _ (piece_regular f.property k) (piece_regular g.property k)
  avg a b := (integratePair l (fun z => (F k).conv a (curvePoint b z))).comp
    ((pull (fun w : Cube Vertex × Cube Vertex => (sample k w.1,sample k w.2))).comp
      (box (cylinder Set.univ) (cylinder Set.univ)).subtype)
  bound a b u r hr hb := pair_short h (fun z => (F k).contraction a (curvePoint b z))
    (fun w => u.val (sample k w.1,sample k w.2)) r hr (fun w => hb _)
  orth u f g e a b := by
    change integratePair l (fun z => (F k).conv a (curvePoint b z))
      (fun w => u.val (sample k w.1,sample k w.2)) = _
    rw [e]
    exact (F k).formula l hl a b _ _ (piece_regular f.property k) (piece_regular g.property k)

theorem product_tori (t : Vertex → ℝ) :
    ∃ (A : Partition) (C : Coordinates A t), Nonempty (∀ k, ProductFejer C k) := by
  obtain ⟨A,hA⟩ := partition_exists
  obtain ⟨l,h,hl⟩ := circle_haar
  let F : Boxes t := fun k => (finite_fejer _ (active_finite k) t).some
  exact ⟨A,coordinates F A hA,⟨assembled F A hA l h hl⟩⟩

namespace ProductFejer
variable {C : Coordinates A stamp} {k : ℕ} (T : ProductFejer C k)
abbrev incl (C : Coordinates A stamp) : C.axes.R →ₗ[ℂ] ↥(box C.Y C.Y) :=
  Submodule.inclusion (box_mono C.axes.analytic le_rfl)
abbrev emb (C : Coordinates A stamp) : C.E →ₗ[ℂ] ↥C.Y := Submodule.inclusion C.axes.analytic

theorem vanish (u : C.axes.R) (f : C.E) (g : C.Y) (hg : g.val ∈ C.cone k true)
    (h : u.val = rect f.val g.val) : T.haar (incl C u) = 0 := by
  apply tendsto_nhds_unique (T.parseval (incl C u) (emb C f) g h)
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun a => Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
  by_cases hc : T.c a i (emb C f) = 0
  · rw [hc,zero_mul]
  · have hl := T.low _ (f.property.2 k) a i hi hc
    rw [show T.r a i g = 0 from by_contra fun hr => (not_lt.mpr hl) (T.high _ hg a i hi hr),mul_zero]

theorem diagonal (u : C.axes.R) (f : C.E) (g : C.Y) (h : u.val = rect f.val g.val) :
    Tendsto (fun a : ℕ => T.avg a (4*a+1) (incl C u)) atTop (𝓝 (T.haar (incl C u))) := by
  apply (T.parseval (incl C u) (emb C f) g h).congr'
  refine Eventually.of_forall fun a => ?_
  dsimp only
  rw [T.orth (incl C u) (emb C f) g h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j hj hji
    exact if_neg fun e => hji (separate a i j ((T.size a i hi).trans (T.size a j hj).symm)
      (T.digit a i hi) (T.digit a j hj) e).symm

abbrev means (F : ∀ k, ProductFejer C k) : C.axes.Means where
  closedY := C.closedY
  closedE := C.closedE
  cut := C.cut
  d k := (F k).haar.comp (incl C)
  short k u := (F k).short (incl C u)
  const k u := (F k).one (incl C u)
  positive u f g hg h := hg.2.mono fun k hk => (F k).vanish u f g hk h
end ProductFejer
end Hardy
