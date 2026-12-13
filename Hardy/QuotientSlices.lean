import Hardy.UniformQuotient
noncomputable section
namespace Hardy
open Filter Topology
variable {A : Partition} (H : Axes A) {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
namespace Axes
abbrev R := box H.E H.Y
abbrev N := box H.E H.Z
abbrev Quot (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] := UniformQuotient H.R H.N Q

theorem emb : H.N ≤ H.R := box_mono le_rfl H.strictly

theorem quotient_exists : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B),
    CompleteSpace B ∧ Nonempty (H.Quot B) :=
  uniform_quotient _ _ (box_closed _ _) (box_bound (H.bdd H.analytic) H.bounded)
    (box_closed _ _) H.emb

def smallZ : Set (↥H.Y) := {g | g.val ∈ H.Z ∧ Small g.val 1}

structure Slice where
  x : Sample
  ψ : H.Y →ₗ[ℂ] ℂ
  short : ShortForm ψ
  kills : ∀ g ∈ H.smallZ, ψ g = 0

def row (hc : UniformClosed H.Y) (x : Sample) : H.R →ₗ[ℂ] ↥H.Y where
  toFun u := ⟨_,box_rows H.E hc u.property x⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {H}
theorem slice_exists (hc : UniformClosed H.Y) (D : H.Quot Q) (i : H.Slice) :
    ∃ g : Q →L[ℂ] ℂ, ∀ u, g (D.p u) = i.ψ (H.row hc i.x u) := by
  let f := i.ψ.comp (H.row hc i.x)
  have hh : ShortForm f := fun u r hr h => i.short _ _ hr (fun y => h (i.x,y))
  have hz (u : H.R) (hu : u.val ∈ H.N) : f u = 0 := by
    have hl := vanishing_on_closure (fun _ => f) (fun _ => hh) (pureSet H.E H.Y H.Z)
      (by
        rintro v ⟨a,b,_,hb,hz,he⟩
        have h : H.row hc i.x v = a.val i.x • b := by
          apply Subtype.ext
          funext y
          change v.val (i.x,y) = _
          rw [he]; rfl
        simp [f,h,i.kills b ⟨hz,hb⟩])
      u (pure_dense (H.bdd H.analytic) (H.bdd H.strictly) H.strictly _ hu)
    exact tendsto_nhds_unique tendsto_const_nhds hl
  obtain ⟨g,_,hg⟩ := D.descent f hh hz
  exact ⟨g,hg⟩

theorem finite_cut (hz : ∀ n g, g ∈ H.Y → (mask n - 1)*g ∈ H.Z)
    (v : Vertex) (f : H.R) : Partition.truncate v f.val - f.val ∈ H.N := by
  let c := rect (1 : Sample → ℂ) (mask v.length - 1)
  have hb : Small c 1 := by
    intro w
    simp [c,rect,mask]
    split <;> simp
  obtain ⟨U,hu,hU⟩ := closed_pre_mul (box_closed H.E H.Z) c 1 zero_le_one hb
  have he : Partition.truncate v f.val - f.val = c*f.val := by
    funext w
    simp [c,rect,Partition.truncate,mask]
    split <;> simp
  rw [he]
  apply (hU _).mp
  suffices hh : H.R ≤ U from hh f.property
  apply box_le hu
  intro a ha b hb
  rw [hU,show c * rect a b = rect a ((mask v.length-1)*b) by
    funext w; simp [c,rect]; ring]
  exact rect_mem ha (hz _ _ hb)

def kernel (H : Axes A) (v : Vertex) : H.R :=
  ⟨A.K v,box_mono (H.strictE v) (H.inside v) (H.kernel_mem v)⟩

structure Means (H : Axes A) where
  closedY : UniformClosed H.Y
  closedE : UniformClosed H.E
  cut : ∀ n g, g ∈ H.Y → (mask n - 1)*g ∈ H.Z
  d : ℕ → H.R →ₗ[ℂ] ℂ
  short : ∀ k, ShortForm (d k)
  const : ∀ k (u : H.R), (∀ x : Sample, x.depth = k → u.val (x,x) = 1) → d k u = 1
  positive : ∀ (u : H.R) (a : H.E) (b : H.Y), b.val ∈ H.Z →
    u.val = rect a.val b.val → ∀ᶠ k in atTop, d k u = 0

namespace Means
variable (M : Means H)
theorem kill (u : H.R) (h : u.val ∈ H.N) : Tendsto (fun k => M.d k u) atTop (𝓝 0) := by
  apply vanishing_on_closure M.d M.short (pureSet H.E H.Y H.Z) _
    u (pure_dense (H.bdd H.analytic) (H.bdd H.strictly) H.strictly _ h)
  rintro v ⟨a,b,_,_,hb,hv⟩
  exact tendsto_const_nhds.congr' ((M.positive v a b hb hv).mono fun _ he => he.symm)

theorem one (v : Vertex) (k : ℕ) (h : v.length ≤ k) : M.d k (H.kernel v) = 1 :=
  M.const _ _ (fun x hx => A.diagonal _ x (by omega))

variable (D : H.Quot Q)
abbrev quotient : QuotientData H.filtration Q H.Slice where
  reps := H.R
  incl := H.emb
  proj := D.p
  ker := D.ker
  short := D.short
  diag := (D.limit_form M.d M.short M.kill).choose
  diag_short := (D.limit_form M.d M.short M.kill).choose_spec.1
  depth i := i.x.depth
  slice i := (slice_exists M.closedY D i).choose

def vertices : Vertices H.adapted.scan (M.quotient D) where
  K := H.kernel
  unit v := D.short _ _ zero_le_one (A.bound v)
  diag v := (D.limit_form M.d M.short M.kill).choose_spec.2 (H.kernel v) 1
    (tendsto_const_nhds.congr' ((eventually_ge_atTop v.length).mono fun k hk =>
      (M.one v k hk).symm))
  kill i v h := by
    have he : H.row M.closedY i.x (H.kernel v) = 0 :=
      Subtype.ext (funext fun y => A.vanish v i.x h y)
    exact ((slice_exists M.closedY D i).choose_spec _).trans (by rw [he,map_zero])
  adapted := H.adapted.adapted
  cutoff v := by
    rw [H.adapted.delta_eq]
    exact finite_cut M.cut v (H.kernel v - (1/2:ℂ) • (H.kernel (false::v)+H.kernel (true::v)))

theorem mean_one (k n : ℕ) (v : Vertex) (h : v.length + n ≤ k) :
    M.d k ((M.vertices D).mean n v) = 1 := by
  induction n generalizing v with
  | zero => exact M.one _ _ h
  | succ n ih =>
    rw [Vertices.mean,map_smul,map_add,ih _ (by simp; omega),ih _ (by simp; omega)]
    norm_num
end Means
end Axes
end Hardy
