import Hardy.Diagonal

noncomputable section
namespace Hardy
open Filter Topology
variable {X Q Ω σ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]

def perp (J : Submodule ℂ (Op X)) : Set (Tests X) :=
  {i | ∀ U ∈ J, i.val U = 0}

/-- Hahn–Banach distance formula, with slack so no proximinality is needed. -/
axiom distance_dual (J : Submodule ℂ (Op X)) (U : Op X) (r : ℝ) (hr : 0 < r)
    (h : ∀ i ∈ perp J, ‖i.val U‖ ≤ r) : ∃ V ∈ J, ‖V-U‖ < 2*r

theorem scalar_descent (J : Submodule ℂ (Op X)) (f : Tests X → ℂ)
    (hf : f ∈ uclose (LinearMap.range evaluation))
    (h : ∀ i ∈ perp J, f i = 0) : f ∈ uclose (J.map evaluation) := by
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨_,⟨U,rfl⟩,ha⟩ := hf _ hp
  have hu : ∀ i ∈ perp J, ‖i.val U‖ ≤ ε/3 := by
    intro i hi
    have hh := ha i
    rw [h _ hi,sub_zero] at hh
    exact hh.le
  obtain ⟨V,hv,hv'⟩ := distance_dual J U _ hp hu
  refine ⟨_,⟨V,hv,rfl⟩,fun i => ?_⟩
  have hd := (i.val.le_opNorm (V-U)).trans
    (mul_le_of_le_one_left (norm_nonneg _) i.property)
  rw [map_sub] at hd
  change ‖i.val V - f i‖ < ε
  have hi : ‖i.val U - f i‖ < ε/3 := ha i
  rw [← dist_eq_norm] at hd hi ⊢
  linarith [dist_triangle (i.val V) (i.val U) (f i)]

/-- Standard compactness of the operator represented by an injective
tensor. The first space is complete (H-infinity with its supremum norm). -/
axiom injective_compact (f : Tests X → Hinf)
    (h : f ∈ uclose (elementary Hinf (LinearMap.range evaluation))) : RelCompact f

theorem tensor_map {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ι : Type} (V : Submodule ℂ (ι → ℂ))
    (p : A →L[ℂ] B) (f : ι → A) (hf : f ∈ uclose (elementary A V)) :
    (fun i => p (f i)) ∈ uclose (elementary B V) := by
  intro ε he
  obtain ⟨a,ha,h⟩ := hf (ε/(‖p‖+1)) (by positivity)
  refine ⟨fun i => p (a i),?_,fun i => ?_⟩
  · clear h
    induction ha using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨v,u,hu,rfl⟩ := hg
      exact Submodule.subset_span ⟨p v,u,hu,by funext; simp⟩
    | zero => simp only [Pi.zero_apply,map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => simpa [Pi.add_def] using (elementary B V).add_mem hx hy
    | smul a x _ hx => simpa [Pi.smul_def] using (elementary B V).smul_mem a hx
  · rw [← map_sub]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖p‖+1)).mp (h i),
      norm_nonneg (a i-f i),p.le_opNorm (a i-f i)]

/-- Data still needed from the ordered tori and the analytic windows.
The 'row' is the source tensor sliced by the pullback of i. -/
structure Transport (R : Representation X) (L : RawLevels Q Ω σ)
    (P : FourierData L) (a : ℕ → ℕ) where
  W : WindowTest R
  lift : L.reps →ₗ[ℂ] (Tests X → Hinf)
  belongs : ∀ u, lift u ∈ uclose (elementary Hinf (LinearMap.range evaluation))
  contract : ∀ u (r : ℝ), 0 ≤ r → (∀ w, ‖u.val w‖ ≤ r) → ∀ i, ‖lift u i‖ ≤ r
  congr : ∀ u v, L.proj u = L.proj v → lift u - lift v ∈
    uclose (elementary Hinf ((orbitIdeal W.x).map evaluation))
  row : L.reps → Tests X → Ω → ℂ
  evaluate : ∀ u i w, i ∈ perp (orbitIdeal W.x) →
    ∃ j, row u i w = L.slice j (L.proj u)
  row_bound : ∀ u i (r : ℝ), 0 ≤ r → (∀ w, ‖row u i w‖ ≤ r) → ‖lift u i‖ ≤ r
  finiteR : Set (↥L.reps)
  denseR : ∀ u : L.reps, ∀ ε : ℝ, 0 < ε → ∃ v ∈ finiteR, ∀ w, ‖u.val w-v.val w‖ ≤ ε
  restriction : ∀ u v : L.reps, ∀ r : ℝ, 0 ≤ r → (∀ w, ‖u.val w-v.val w‖ ≤ r) →
    ∀ k, dist (P.restricted u k (a k)) (P.restricted v k (a k)) ≤ r
  comparison : ∀ u ∈ finiteR, Tendsto (fun k => W.test k (fun i => R.s (lift u i)) -
                 P.restricted u k (a k)) atTop (𝓝 0)

variable {R : Representation X} {L : RawLevels Q Ω σ} {P : FourierData L} {a : ℕ → ℕ}

def Transport.toLift (D : Transport R L P a)
    (hk : ∀ U, R.p U = 0 ↔ compactBall U) (S : Split X ↥R.p.ker) (hs : S.s = R.s) :
    FourierLift (ι := Tests X) S L P a where
  C := boundaries D.W.x
  ambient := ambientT X
  incl := boundary_inclusion _
  lift := D.lift
  belongs u := tensor_map _ S.s _ (D.belongs u)
  compact u := injective_compact _ (D.belongs u)
  contract u r hr h i := by rw [hs,R.isometry]; exact D.contract u r hr h i
  congr u v h := by
    simpa only [Pi.sub_apply,map_sub,boundaries,tensorCoeff] using tensor_map _ S.s _ (D.congr u v h)
  annihilator := perp (orbitIdeal D.W.x)
  slice_test u φ := scalar_descent _ _ ((tensorCoeff Hinf (LinearMap.range evaluation)).slice
    _ (D.belongs u) φ)
  read i hi u h := by
    apply norm_le_zero_iff.mp
    apply D.row_bound u i 0 le_rfl
    intro w
    obtain ⟨j,hj⟩ := D.evaluate u i w hi
    rw [hj,h j,norm_zero]
  test := D.W.test
  short k f _ := D.W.contractive k f
  finiteM := ↑(elementary (Op X) ((orbitIdeal D.W.x).map evaluation))
  elemMem _ h := boundary_inclusion D.W.x (in_uclose h)
  denseM := by
    intro g hg ε he
    obtain ⟨v,hv,h⟩ := hg ε he
    exact ⟨v,hv,fun i => by rw [norm_sub_rev]; exact (h i).le⟩
  elemKill := D.W.kills_span hk
  finiteR := D.finiteR
  denseR := D.denseR
  restriction := D.restriction
  elemCompare u hu := by rw [hs]; exact D.comparison u hu

theorem announcement [CompleteSpace X] [Nontrivial X] [CompleteSpace Q]
    (M : TaylorModel X) (L : RawLevels Q Ω σ) (P : FourierData L)
    (D : ∀ a, Transport M.R L P a) :
    (∃ (a : ℕ → ℕ) (F : Tests X → Op X), Cycle (boundaries (D a).W.x) F ∧
      UnitDistance (boundaries (D a).W.x) F ∧
      NonzeroKernel (boundaries (D a).W.x) (ambientT X)) ∧
    ¬ AP Hinf ∧ ¬ AP (Op X) ∧ ¬ UAP DiscAlgebra := by
  obtain ⟨S,hs,_⟩ := M.has_split
  exact conditional_main S L P (fun a => (D a).toLift M.kernel S hs)

end Hardy
