import Hardy.Digits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
noncomputable section
namespace Hardy
open Filter Topology
abbrev Cube (I : Type) := I → UnitZ
def Depends {I : Type} (S : Set I) (f : Cube I → ℂ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y
def Limited {I : Type} (f : I → ℂ) := ∃ r : ℝ, 0 ≤ r ∧ Small f r
def active (k : ℕ) : Set Vertex := {v | v.length ≤ k}
theorem active_finite (k : ℕ) : (active k).Finite := by
  induction k with
  | zero => exact (Set.finite_singleton []).subset (by intro v hv; simpa [active] using hv)
  | succ k ih =>
    apply ((Set.finite_singleton []).union
      ((ih.image (List.cons false)).union (ih.image (List.cons true)))).subset
    rintro (_|⟨b,v⟩) hv
    · exact Or.inl rfl
    · have h : v ∈ active k := by simpa [active] using hv
      cases b
      · exact Or.inr (Or.inl ⟨v,h,rfl⟩)
      · exact Or.inr (Or.inr ⟨v,h,rfl⟩)

def sample (k : ℕ) (x : Cube Vertex) : Sample :=
  ⟨k,fun i => (x i).val,fun i => (x i).property⟩
def piece (k : ℕ) : (Sample → ℂ) →ₗ[ℂ] (Cube Vertex → ℂ) where
  toFun f x := f (sample k x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def cylinder (S : Set Vertex) : SF where
  carrier := {f | Limited f ∧ ∀ k, Measurable (piece k f) ∧ Depends (active k ∩ S) (piece k f)}
  zero_mem' := ⟨⟨0,le_rfl,fun _ => by simp⟩,fun _ => ⟨measurable_const,fun _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨⟨r,hr,hf⟩,F⟩ ⟨⟨s,hs,hg⟩,G⟩
    refine ⟨⟨r+s,by positivity,fun x => (norm_add_le _ _).trans (add_le_add (hf x) (hg x))⟩,?_⟩
    intro k
    rw [map_add]
    exact ⟨(F k).1.add (G k).1,fun x y e => congrArg₂ (· + ·) ((F k).2 x y e) ((G k).2 x y e)⟩
  smul_mem' := by
    rintro a f ⟨⟨r,hr,hf⟩,F⟩
    refine ⟨⟨‖a‖*r,by positivity,fun x => ?_⟩,fun k => ?_⟩
    · rw [Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    · rw [map_smul]
      exact ⟨measurable_const.mul (F k).1,fun x y e => congrArg (a • ·) ((F k).2 x y e)⟩

namespace Cylinder
variable {S T : Set Vertex}
theorem mono (h : S ⊆ T) : cylinder S ≤ cylinder T :=
  fun _ hf => ⟨hf.1,fun k => ⟨(hf.2 k).1,fun x y e =>
    (hf.2 k).2 x y fun i hi => e i ⟨hi.1,h hi.2⟩⟩⟩
theorem mul (S : Set Vertex) : Acts (cylinder S) (cylinder S) (cylinder S) := by
  rintro f ⟨⟨r,hr,hf⟩,F⟩ g ⟨⟨s,hs,hg⟩,G⟩
  refine ⟨⟨r*s,by positivity,fun x => ?_⟩,fun k => ?_⟩
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hf x) (hg x) (norm_nonneg _) hr
  · exact ⟨(F k).1.mul (G k).1,fun x y e => congrArg₂ (· * ·) ((F k).2 x y e) ((G k).2 x y e)⟩

theorem closed (S : Set Vertex) : UniformClosed (cylinder S) := by
  intro f h
  obtain ⟨g,hg,e⟩ := h 1 one_pos
  obtain ⟨r,hr,hb⟩ := hg.1
  refine ⟨⟨r+1,by positivity,fun x => ?_⟩,fun k => ?_⟩
  · linarith [norm_sub_norm_le (f x) (g x),hb x,e x]
  · choose u hu he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
    have ht (x : Cube Vertex) : Tendsto (fun n => piece k (u n) x) atTop (𝓝 (piece k f x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
      rw [dist_eq_norm,norm_sub_rev]
      exact (he n (sample k x)).trans hn
    refine ⟨measurable_of_tendsto_metrizable (f := fun n => piece k (u n))
      (fun n => ((hu n).2 k).1) (tendsto_pi_nhds.mpr ht),?_⟩
    intro x y heq
    exact tendsto_nhds_unique_of_eventuallyEq (ht x) (ht y)
      (Eventually.of_forall fun n => ((hu n).2 k).2 x y heq)

theorem by_depth {f : Sample → ℂ} (hb : Limited f)
    (h : ∀ k, ∃ g ∈ cylinder S, ∀ x : Sample, x.depth = k → f x = g x) :
    f ∈ cylinder S := by
  refine ⟨hb,fun k => ?_⟩
  obtain ⟨g,hg,e⟩ := h k
  rw [show piece k f = piece k g from funext fun x => e _ rfl]
  exact hg.2 k

theorem paste {α : Type} [Fintype α] (b : Sample → α)
    (h : ∀ n, ∃ g, Sees (cylinder S) g ∧ ∀ x : Sample, x.depth = n → b x = g x) :
    Sees (cylinder S) b := by
  intro f
  obtain ⟨r,hr⟩ := Finite.bddAbove_range fun i => ‖f i‖
  apply by_depth ⟨max r 0,le_max_right _ _,fun x => le_trans (hr ⟨b x,rfl⟩) (le_max_left _ _)⟩
  intro k
  obtain ⟨g,hg,e⟩ := h k
  exact ⟨_,hg f,fun x hx => congrArg f (e x hx)⟩

theorem depth (S : Set Vertex) (f : ℕ → ℂ) (h : Limited f) :
    (fun x : Sample => f x.depth) ∈ cylinder S := by
  obtain ⟨r,hr,hb⟩ := h
  exact ⟨⟨r,hr,fun x => hb _⟩,fun k => ⟨show Measurable (fun _ : Cube Vertex => f k) from measurable_const,fun _ _ _ => rfl⟩⟩
end Cylinder
end Hardy
