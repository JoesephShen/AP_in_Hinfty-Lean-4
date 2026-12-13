import Hardy.Exactness

noncomputable section
namespace Hardy
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Expansion (T : Op E) where
  x : ℕ → E
  f : ℕ → DualX E
  total : Summable (fun i => ‖f i‖ * ‖x i‖)
  act : ∀ y, HasSum (fun i => f i y • x i) (T y)

def Nuclear (T : Op E) := Nonempty (Expansion T)
namespace Expansion
variable {T U : Op E} (a : Expansion T)

def cost := ∑' i, ‖a.f i‖ * ‖a.x i‖
def value (V : Op E) := ∑' i, a.f i (V (a.x i))

theorem interchange (b : Expansion U) : a.value U = b.value T := by
  let d := fun i j => b.f j (a.x i) * a.f i (b.x j)
  have hd : Summable (Function.uncurry d) := by
    refine Summable.of_norm_bounded
      (a.total.mul_of_nonneg b.total (fun i => by dsimp; positivity)
        (fun i => by dsimp; positivity)) ?_
    rintro ⟨i,j⟩
    simp only [Function.uncurry,d,norm_mul]
    apply le_trans (mul_le_mul ((b.f j).le_opNorm _) ((a.f i).le_opNorm _)
      (norm_nonneg _) (by positivity))
    exact le_of_eq (by ring)
  have h (i : ℕ) : ∑' j, d i j = a.f i (U (a.x i)) := by
    simpa only [d,map_smul,smul_eq_mul] using ((a.f i).hasSum (b.act (a.x i))).tsum_eq
  have k (j : ℕ) : ∑' i, d i j = b.f j (T (b.x j)) := by
    simpa only [d,map_smul,smul_eq_mul,mul_comm] using ((b.f j).hasSum (a.act (b.x j))).tsum_eq
  simpa only [h,k,value] using hd.tsum_comm.symm

def pre (V : Op E) : Expansion (T*V) where
  x := a.x
  f i := (a.f i).comp V
  total := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (a.total.mul_right ‖V‖)
    intro i
    exact (mul_le_mul_of_nonneg_right ((a.f i).opNorm_comp_le V)
      (norm_nonneg _)).trans (by exact le_of_eq (by ring))
  act y := a.act (V y)

def through (p : E →L[ℂ] F) (s : F →L[ℂ] E) :
    Expansion (p.comp (T.comp s)) where
  x i := p (a.x i)
  f i := (a.f i).comp s
  total := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
      (a.total.mul_right (‖p‖ * ‖s‖))
    intro i
    apply le_trans (mul_le_mul ((a.f i).opNorm_comp_le s) (p.le_opNorm _)
      (norm_nonneg _) (by positivity))
    exact le_of_eq (by ring)
  act y := by simpa only [map_smul,ContinuousLinearMap.comp_apply] using p.hasSum (a.act (s y))

theorem short (p : E →L[ℂ] F) (s : F →L[ℂ] E)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (hs : ∀ y, ‖s y‖ ≤ ‖y‖) :
    (a.through p s).cost ≤ a.cost := by
  apply Summable.tsum_le_tsum _ (a.through p s).total a.total
  intro i
  have h : ‖(a.f i).comp s‖ ≤ ‖a.f i‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    exact ((a.f i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs y) (norm_nonneg _))
  exact mul_le_mul h (hp _) (norm_nonneg _) (norm_nonneg _)

def rank (f : DualX E) (x : E) : Expansion (f.smulRight x) where
  x i := if i = 0 then x else 0
  f _ := f
  total := by
    simpa [apply_ite] using (hasSum_ite_eq (0 : ℕ) (‖f‖ * ‖x‖)).summable
  act y := by
    simpa [smul_ite] using hasSum_ite_eq (0 : ℕ) (f y • x)

theorem rank_value (f : DualX E) (x : E) (V : Op E) :
    (rank f x).value V = f (V x) := by
  simp [rank,value,apply_ite]
end Expansion

open Classical in
def tracePair (T U : Op E) : ℂ :=
  if h : Nuclear T then h.some.value U else 0

theorem trace_formula {T U : Op E} (a : Expansion T) (b : Expansion U) :
    tracePair T U = a.value U := by
  have h : Nuclear T := ⟨a⟩
  rw [tracePair,dif_pos h,Expansion.interchange _ b,← a.interchange b]

theorem trace_symm {T U : Op E} (h : Nuclear T) (k : Nuclear U) :
    tracePair T U = tracePair U T := by
  rw [trace_formula h.some k.some,trace_formula k.some h.some,h.some.interchange k.some]

theorem trace_balance {T U V : Op E} (h : Nuclear T) (k : Nuclear U) (l : Nuclear V) :
    tracePair (T*U) V = tracePair T (U*V) := by
  rw [trace_formula (h.some.pre U) l.some,trace_formula h.some (k.some.pre V)]
  rfl

end Hardy
