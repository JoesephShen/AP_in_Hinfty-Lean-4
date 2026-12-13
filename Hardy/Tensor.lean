import Hardy.Model

noncomputable section
namespace Hardy
open Filter Topology
variable {ι B X : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

def uclose (V : Submodule ℂ (ι → B)) : Submodule ℂ (ι → B) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ g ∈ V, ∀ i, ‖g i - f i‖ < ε}
  zero_mem' := fun ε he => ⟨0,V.zero_mem,fun _ => by simpa⟩
  add_mem' := by
    intro f g hf hg ε he
    obtain ⟨a,ha,ha'⟩ := hf _ (half_pos he)
    obtain ⟨b,hb,hb'⟩ := hg _ (half_pos he)
    refine ⟨a+b,V.add_mem ha hb,fun i => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [ha' i,hb' i])
  smul_mem' := by
    intro c f hf ε he
    obtain ⟨a,ha,h⟩ := hf (ε/(‖c‖+1)) (by positivity)
    refine ⟨c • a,V.smul_mem c ha,fun i => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp (h i),norm_nonneg (a i-f i)]

theorem in_uclose {V : Submodule ℂ (ι → B)} {f : ι → B} (h : f ∈ V) :
    f ∈ uclose V := fun _ he => ⟨f,h,fun i => by simpa using he⟩

theorem uclose_closed (V : Submodule ℂ (ι → B)) {f : ι → B}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g ∈ uclose V, ∀ i, ‖g i - f i‖ < ε) :
    f ∈ uclose V := by
  intro ε he
  obtain ⟨g,hg,hgf⟩ := h _ (half_pos he)
  obtain ⟨a,ha,hag⟩ := hg _ (half_pos he)
  refine ⟨a,ha,fun i => ?_⟩
  rw [← dist_eq_norm]
  have h1 := hgf i
  have h2 := hag i
  rw [← dist_eq_norm] at h1 h2
  linarith [dist_triangle (a i) (g i) (f i)]

def elementary (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (V : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → B) :=
  Submodule.span ℂ {f | ∃ (v : B) (g : ι → ℂ), g ∈ V ∧ f = fun i => g i • v}

theorem elementary_slice (V : Submodule ℂ (ι → ℂ)) (f : ι → B)
    (hf : f ∈ elementary B V) (φ : B →L[ℂ] ℂ) : (fun i => φ (f i)) ∈ V := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v,g,hg,rfl⟩ := h
    simpa [Pi.smul_def,mul_comm] using V.smul_mem (φ v) hg
  | zero => simp only [Pi.zero_apply,map_zero]; exact V.zero_mem
  | add x y _ _ hx hy => simpa [Pi.add_def] using V.add_mem hx hy
  | smul a x _ hx => simpa [Pi.smul_def] using V.smul_mem a hx

def tensorCoeff (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (V : Submodule ℂ (ι → ℂ)) : Coeff ι B where
  Z := uclose V
  M := uclose (elementary B V)
  simple := by
    intro v f hf ε he
    obtain ⟨a,ha,h⟩ := hf (ε/(‖v‖+1)) (by positivity)
    refine ⟨fun i => a i • v,Submodule.subset_span ⟨v,a,ha,rfl⟩,fun i => ?_⟩
    rw [← sub_smul,norm_smul]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖v‖+1)).mp (h i),norm_nonneg (a i-f i)]
  closed := fun _ h => uclose_closed _ h
  slice := by
    intro f hf φ ε he
    obtain ⟨a,ha,h⟩ := hf (ε/(‖φ‖+1)) (by positivity)
    refine ⟨_,elementary_slice V a ha φ,fun i => ?_⟩
    rw [← map_sub]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖φ‖+1)).mp (h i),
      norm_nonneg (a i-f i), φ.le_opNorm (a i-f i)]

def orbitIdeal (x : ℕ → X) : Submodule ℂ (Op X) where
  carrier := {T | Tendsto (fun n => T (x n)) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro T U h k
    simpa using (show Tendsto (fun n => T (x n)) atTop (𝓝 0) from h).add
      (show Tendsto (fun n => U (x n)) atTop (𝓝 0) from k)
  smul_mem' := by
    intro c T h
    simpa using (show Tendsto (fun n => T (x n)) atTop (𝓝 0) from h).const_smul c

abbrev Tests (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  {φ : DualX (Op X) // ‖φ‖ ≤ 1}

def evaluation : Op X →ₗ[ℂ] (Tests X → ℂ) where
  toFun T φ := φ.val T
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

def boundaries (x : ℕ → X) := tensorCoeff (Op X) ((orbitIdeal x).map evaluation)
def ambientT (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  uclose (elementary (Op X) (LinearMap.range (evaluation (X := X))))

theorem boundary_inclusion (x : ℕ → X) : (boundaries x).M ≤ ambientT X := by
  have h : elementary (Op X) ((orbitIdeal x).map evaluation) ≤
      elementary (Op X) (LinearMap.range evaluation) := by
    apply Submodule.span_mono
    rintro f ⟨v,g,⟨U,_,rfl⟩,rfl⟩
    exact ⟨v,_,⟨U,rfl⟩,rfl⟩
  intro f hf ε he
  obtain ⟨a,ha,hb⟩ := hf ε he
  exact ⟨a,h ha,hb⟩
end Hardy
