import Hardy.Kernels
noncomputable section
namespace Hardy

abbrev Functions (I : Type) := Submodule ℂ (I → ℂ)
variable {I : Type}

def rect (f g : I → ℂ) (w : I × I) := f w.1 * g w.2
def rectangles (E Y : Functions I) : Set (I × I → ℂ) :=
  {u | ∃ f ∈ E, ∃ g ∈ Y, u = rect f g}
def box (E Y : Functions I) := uclose (Submodule.span ℂ (rectangles E Y))
def Bdd (E : Functions I) := ∀ f ∈ E, ∃ r : ℝ, 0 ≤ r ∧ Small f r
def Acts (E Y Z : Functions I) := ∀ f ∈ E, ∀ g ∈ Y, f*g ∈ Z

variable {E Y Z E' Y' Z' : Functions I}
theorem rect_mem {f g : I → ℂ} (h : f ∈ E) (k : g ∈ Y) :
    rect f g ∈ box E Y := in_uclose (Submodule.subset_span ⟨f,h,g,k,rfl⟩)

theorem box_closed (E Y : Functions I) : UniformClosed (box E Y) := by
  intro f h
  apply uclose_closed
  intro ε he
  obtain ⟨g,hg,h'⟩ := h ε he
  exact ⟨g,hg,fun w => by rw [norm_sub_rev]; exact h' w⟩

theorem box_le {V : Functions (I × I)} (hc : UniformClosed V)
    (h : ∀ f ∈ E, ∀ g ∈ Y, rect f g ∈ V) : box E Y ≤ V := by
  have ha : Submodule.span ℂ (rectangles E Y) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,g,hg,rfl⟩
    exact h _ hf _ hg
  intro u hu
  apply hc
  intro ε he
  obtain ⟨g,hg,h'⟩ := hu ε he
  exact ⟨g,ha hg,fun w => by rw [norm_sub_rev]; exact h' w⟩

theorem box_mono (h : E ≤ E') (k : Y ≤ Y') : box E Y ≤ box E' Y' :=
  box_le (box_closed _ _) (fun _ hf _ hg => rect_mem (h hf) (k hg))

theorem box_bound (h : Bdd E) (k : Bdd Y) : Bdd (box E Y) := by
  intro u hu
  obtain ⟨v,hv,he⟩ := hu 1 zero_lt_one
  have hvb : ∃ r : ℝ, 0 ≤ r ∧ Small v r := by
    clear he
    induction hv using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hf
      obtain ⟨r,hr,h1⟩ := h a ha
      obtain ⟨s,hs,h2⟩ := k b hb
      refine ⟨r*s,mul_nonneg hr hs,fun w => ?_⟩
      rw [rect,norm_mul]
      exact mul_le_mul (h1 _) (h2 _) (norm_nonneg _) hr
    | zero => exact ⟨0,le_rfl,fun _ => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨r,hr,hf⟩ := hf
      obtain ⟨s,hs,hg⟩ := hg
      exact ⟨r+s,add_nonneg hr hs,fun w => (norm_add_le _ _).trans (add_le_add (hf w) (hg w))⟩
    | smul a f _ hf =>
      obtain ⟨r,hr,hf⟩ := hf
      exact ⟨‖a‖*r,by positivity,fun w => by
        rw [Pi.smul_apply,norm_smul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)⟩
  obtain ⟨r,hr,hv'⟩ := hvb
  refine ⟨r+1,by positivity,fun w => ?_⟩
  have hh := he w
  rw [norm_sub_rev] at hh
  linarith [norm_sub_norm_le (u w) (v w),hv' w]

theorem closed_pre_mul {V : Functions I} (hv : UniformClosed V)
    (f : I → ℂ) (r : ℝ) (hr : 0 ≤ r) (hf : Small f r) :
    ∃ U : Functions I, UniformClosed U ∧ ∀ g, g ∈ U ↔ f*g ∈ V := by
  let L : (I → ℂ) →ₗ[ℂ] (I → ℂ) := {
    toFun g := f*g
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  refine ⟨V.comap L,?_,fun _ => Iff.rfl⟩
  intro g h
  change f*g ∈ V
  apply hv
  intro ε he
  obtain ⟨a,ha,h'⟩ := h (ε/(r+1)) (by positivity)
  refine ⟨f*a,ha,fun i => ?_⟩
  simp only [Pi.mul_apply,← mul_sub,norm_mul]
  have hh := (lt_div_iff₀ (by positivity : 0 < r+1)).mp (h' i)
  nlinarith [mul_le_mul_of_nonneg_right (hf i) (norm_nonneg (g i-a i)),norm_nonneg (g i-a i)]

theorem box_mul (h : Acts E Y Z) (k : Acts E' Y' Z')
    (be : Bdd E) (be' : Bdd E') (by1 : Bdd Y) (by2 : Bdd Y') :
    Acts (box E E') (box Y Y') (box Z Z') := by
  intro f hf g hg
  obtain ⟨r,hr,hg'⟩ := box_bound by1 by2 g hg
  obtain ⟨U,hu,hU⟩ := closed_pre_mul (box_closed Z Z') g r hr hg'
  rw [mul_comm,← hU]
  suffices hh : box E E' ≤ U from hh hf
  apply box_le hu
  intro a ha b hb
  rw [hU,mul_comm]
  obtain ⟨s,hs,hh⟩ := box_bound be be' _ (rect_mem ha hb)
  obtain ⟨V,hv,hV⟩ := closed_pre_mul (box_closed Z Z') _ s hs hh
  rw [← hV]
  suffices hl : box Y Y' ≤ V from hl hg
  apply box_le hv
  intro c hc d hd
  rw [hV,show rect a b * rect c d = rect (a*c) (b*d) by
    funext w; simp [rect]; ring]
  exact rect_mem (h a ha c hc) (k b hb d hd)

theorem box_rows (E : Functions I) (h : UniformClosed Y)
    {u : I × I → ℂ} (hu : u ∈ box E Y) (x : I) : (fun y => u (x,y)) ∈ Y := by
  apply h
  intro ε he
  obtain ⟨v,hv,h'⟩ := hu ε he
  refine ⟨fun y => v (x,y),?_,fun y => by rw [norm_sub_rev]; exact h' (x,y)⟩
  clear h'
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,_,b,hb,rfl⟩ := hf
    exact Y.smul_mem (a x) hb
  | zero => exact Y.zero_mem
  | add _ _ _ _ h1 h2 => exact Y.add_mem h1 h2
  | smul a _ _ h1 => exact Y.smul_mem a h1
end Hardy
