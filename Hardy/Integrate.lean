import Hardy.Halfspace
noncomputable section
namespace Hardy
variable {I J : Type}

def pull (p : I → J) : (J → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun f x := f (p x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def square (m : Form I) : Form (I × I) :=
  m.comp (LinearMap.pi fun x => m.comp (pull (fun y => (x,y))))

theorem square_short {m : Form I} (hm : Contractive m) : Contractive (square m) :=
  fun f r hr h => hm _ _ hr (fun x => hm _ _ hr (fun y => h (x,y)))

theorem square_rect (m : Form I) (f g : I → ℂ) : square m (rect f g) = m f * m g := by
  have h : (fun x => m (fun y => f x * g y)) = m g • f := by
    funext x
    change m (f x • g) = m g * f x
    rw [map_smul,smul_eq_mul,mul_comm]
  change m (fun x => m (fun y => f x * g y)) = _
  rw [h,map_smul,smul_eq_mul,mul_comm]

def curvePoint (b : ℤ) (z : UnitZ) (n : ℕ) : UnitZ :=
  ⟨z.val^(b^n),by rw [norm_zpow,z.property,one_zpow]⟩

theorem on_curve (b : ℤ) (z : UnitZ) (i : Freq) :
    character (curvePoint b z) i = z.val ^ encode b i := by
  have h : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property]; simp)
  induction i with
  | nil => simp [character,encode]
  | cons i v ih =>
    rw [character,encode,ih,zpow_add₀ h,mul_comm i,zpow_mul]
    rfl

def integratePair (l : Form UnitZ) (m : UnitZ → Form I) : Form (I × I) :=
  l.comp (LinearMap.pi fun z => square (m z))

theorem pair_short {l : Form UnitZ} {m : UnitZ → Form I}
    (hl : Contractive l) (hm : ∀ z, Contractive (m z)) :
    Contractive (integratePair l m) :=
  fun f r hr h => hl _ _ hr (fun z => square_short (hm z) f r hr h)

theorem integrated_product (l : Form UnitZ)
    (hl : ∀ i j : ℤ, l (fun z => z.val^i * z.val^(-j)) = if i = j then 1 else 0)
    (G : Finset Freq) (c r : Freq → ℂ) (b : ℤ) :
    l (fun z => (∑ i ∈ G, c i * z.val^(encode b i)) *
      (∑ j ∈ G, r j * z.val^(-encode b j))) =
      ∑ i ∈ G, ∑ j ∈ G, if encode b i = encode b j then c i * r j else 0 := by
  have e : (fun z : UnitZ => (∑ i ∈ G, c i * z.val^(encode b i)) *
      (∑ j ∈ G, r j * z.val^(-encode b j))) =
      ∑ i ∈ G, ∑ j ∈ G, (c i * r j) •
        (fun z : UnitZ => z.val^(encode b i) * z.val^(-encode b j)) := by
    funext z
    rw [Finset.sum_mul]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,hl,smul_eq_mul]
  split <;> simp

namespace FejerBox
variable {S : Set I} {t : I → ℝ} (B : FejerBox S t)
theorem left_curve (a : ℕ) (b : ℤ) (z : UnitZ) (f : Cube I → ℂ) (hf : regular S f) :
    B.conv a (curvePoint b z) f = ∑ i ∈ B.grid a, B.c a i f * z.val^encode b i := by
  simp only [c,B.expansion a _ f hf,on_curve]
theorem right_curve (a : ℕ) (b : ℤ) (z : UnitZ) (f : Cube I → ℂ) (hf : regular S f) :
    B.conv a (curvePoint b z) f = ∑ i ∈ B.grid a, B.r a i f * z.val^(-encode b i) := by
  simp only [r,B.reverse a _ f hf,on_curve,zpow_neg]

theorem formula (l : Form UnitZ)
    (hl : ∀ i j : ℤ, l (fun z => z.val^i * z.val^(-j)) = if i = j then 1 else 0)
    (a : ℕ) (b : ℤ) (f g : Cube I → ℂ) (hf : regular S f) (hg : regular S g) :
    integratePair l (fun z => B.conv a (curvePoint b z)) (rect f g) =
      ∑ i ∈ B.grid a, ∑ j ∈ B.grid a,
        if encode b i = encode b j then B.c a i f * B.r a j g else 0 := by
  refine Eq.trans ?_ (integrated_product l hl (B.grid a)
    (fun i => B.c a i f) (fun j => B.r a j g) b)
  change l (fun z => square (B.conv a (curvePoint b z)) (rect f g)) = _
  congr 1
  funext z
  rw [square_rect,B.left_curve a b z f hf,B.right_curve a b z g hg]
end FejerBox
end Hardy
