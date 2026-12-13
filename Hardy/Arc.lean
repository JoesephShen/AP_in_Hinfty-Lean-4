import Hardy.Polygon
noncomputable section
namespace Hardy
open scoped ComplexConjugate

theorem partition_exists : ∃ A : Partition,
    ∀ v (f : Fin (width v) → ℂ), Measurable (fun z => f (A.arc v z)) := by
  have hw (v : Vertex) : 0 < width v := by rw [width_formula]; positivity
  choose c a hu he hm using fun v => regular_arcs _ (hw v)
  have h (v : Vertex) (z : ℂ) (hz : ‖z‖ = 1) :
      ‖z-c v (a v z)‖ ≤ 7 * rate v / 2 := by
    refine (he v z hz).trans ?_
    have hp : (0:ℝ) < width v := by exact_mod_cast hw v
    rw [div_le_iff₀ (by positivity)]
    nlinarith [width_rate v]
  exact ⟨⟨c,a,hu,h⟩,hm⟩

namespace Cylinder
variable {S : Set Vertex} {v : Vertex}
theorem at_coord (hv : v ∈ S) (f : ℂ → ℂ) (hm : Measurable f)
    (c : ℂ) (h : ∃ r : ℝ, ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ r) :
    (fun x : Sample => if v.length ≤ x.depth then f (x.phase v) else c) ∈ cylinder S := by
  obtain ⟨r,hr⟩ := h
  refine ⟨⟨max r ‖c‖,le_trans (norm_nonneg _) (le_max_right _ _),fun x => ?_⟩,fun k => ?_⟩
  · dsimp only
    split
    · exact (hr _ (x.unit _)).trans (le_max_left _ _)
    · exact le_max_right _ _
  · change Measurable (fun x : Cube Vertex => if v.length ≤ k then f (x v).val else c) ∧
      Depends _ (fun x : Cube Vertex => if v.length ≤ k then f (x v).val else c)
    by_cases h : v.length ≤ k
    · simp only [if_pos h]
      exact ⟨hm.comp (measurable_pi_apply v).subtype_val,fun x y e => by dsimp only; rw [e v ⟨h,hv⟩]⟩
    · simp only [if_neg h]
      exact ⟨measurable_const,fun _ _ _ => rfl⟩

theorem phase_mem (hv : v ∈ S) : Partition.phase v ∈ cylinder S :=
  at_coord hv id measurable_id 0 ⟨1,fun _ h => h.le⟩

theorem bar_mem (hv : v ∈ S) :
    (fun x => conj (Partition.phase v x)) ∈ cylinder S := by
  have h := at_coord hv (fun z => conj z) (Complex.continuous_conj.measurable)
    0 ⟨1,fun z hz => by simp [hz]⟩
  simpa [Partition.phase,apply_ite] using h

theorem arc_mem (hv : v ∈ S) (A : Partition)
    (h : ∀ f : Fin (width v) → ℂ, Measurable (fun z => f (A.arc v z))) :
    Sees (cylinder S) (arcAt A v) := by
  intro f
  obtain ⟨r,hr⟩ := Finite.bddAbove_range fun i => ‖f i‖
  have hh := at_coord hv _ (h f) (f (A.arc v 1)) ⟨r,fun z _ => hr ⟨_,rfl⟩⟩
  simpa only [arcAt,apply_ite f] using hh

theorem one_mem (S : Set Vertex) : (1 : Sample → ℂ) ∈ cylinder S :=
  depth S (fun _ => 1) ⟨1,zero_le_one,by intro; simp⟩
theorem mask_mem (S : Set Vertex) (n : ℕ) : mask n ∈ cylinder S :=
  depth S (fun k => if n < k then 1 else 0) ⟨1,zero_le_one,by intro; dsimp only; split <;> simp⟩

def earlier (t : Vertex → ℝ) (v : Vertex) := cylinder {i | t i < t v}
def through (t : Vertex → ℝ) (v : Vertex) := cylinder {i | t i ≤ t v}
def powers (t : Vertex → ℝ) (v : Vertex) : Set (Sample → ℂ) :=
  {u | ∃ f ∈ earlier t v, ∃ n : ℕ, 0 < n ∧ u = f * (Partition.phase v)^n}
abbrev positive (t : Vertex → ℝ) (v : Vertex) := Submodule.span ℂ (powers t v)

variable (t : Vertex → ℝ)
theorem phase_pos (v : Vertex) : Partition.phase v ∈ positive t v :=
  Submodule.subset_span ⟨1,one_mem _,1,one_pos,by simp⟩

theorem pos_through (v : Vertex) : positive t v ≤ through t v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,n,hn,rfl⟩
  clear hn
  apply mul {i | t i ≤ t v} f (mono (S := {i | t i < t v}) (fun {i} h => (show t i < t v from h).le) hf)
  induction n with
  | zero => rw [pow_zero]; exact one_mem _
  | succ n ih =>
    rw [pow_succ]
    exact mul _ _ ih _ (phase_mem (le_refl (t v)))

theorem scale_pos (v : Vertex) : Acts (earlier t v) (positive t v) (positive t v) := by
  intro f hf g hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b,hb,n,hn,rfl⟩ := hu
    exact Submodule.subset_span ⟨f*b,mul _ _ hf _ hb,n,hn,(mul_assoc _ _ _).symm⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul a _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

theorem mul_pos (v : Vertex) : Acts (positive t v) (positive t v) (positive t v) := by
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,n,hn,rfl⟩ := hu
    induction hg using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b,hb,m,hm,rfl⟩ := hw
      exact Submodule.subset_span ⟨a*b,mul _ _ ha _ hb,n+m,by omega,by rw [pow_add]; ring⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h j => rw [mul_add]; exact Submodule.add_mem _ h j
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h j => rw [add_mul]; exact Submodule.add_mem _ h j
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
end Cylinder
end Hardy
