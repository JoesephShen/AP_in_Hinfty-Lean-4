import Hardy.Positive

noncomputable section
namespace Hardy
variable {Ω Q σ : Type}

def update {t : ℝ} {a b : Ω → Bool} (u : ∀ w, Node t (a w) (b w))
    (z : Kernel Ω) : Kernel Ω := fun w => multiplier t (u w).roots * z w

/-- The list may be padded by zero phases. W is local to this vertex.
No membership statement about the rational function is assumed. -/
def PositiveStep (Z : Submodule ℂ (Kernel Ω)) {t : ℝ} {a b : Ω → Bool}
    (u : ∀ w, Node t (a w) (b w)) (R : Kernel Ω) : Prop :=
  0 < t ∧ t ≤ 1/1024 ∧ ∃ (W : Submodule ℂ (Kernel Ω)) (zs : List (Kernel Ω)) (B : ℝ),
    W ≤ Z ∧ UniformClosed W ∧ (∀ w, ‖R w‖ ≤ B) ∧
    (∀ z ∈ zs, (∀ w, ‖z w‖ ≤ 1) ∧ z*R ∈ W ∧ ∀ f ∈ W, z*f ∈ W) ∧
    (∀ w, multiplier t (u w).roots = multiplier t (zs.map fun z => z w))

theorem PositiveStep.correction {Z : Submodule ℂ (Kernel Ω)} {t : ℝ} {a b : Ω → Bool}
    {u : ∀ w, Node t (a w) (b w)} {R : Kernel Ω} (h : PositiveStep Z u R) :
    update u R - R ∈ Z := by
  obtain ⟨ht,hs,W,zs,B,hw,hc,hb,hz,hm⟩ := h
  have e : update u R = factors t zs R := by
    funext w
    simp only [update,factors,hm w]
  rw [e]
  exact hw (many_factors hc R B hb ht hs zs hz).1

def term {t : ℝ} {a b : Ω → Bool} (h : Ω → Bool) (d : ∀ w, Local t (a w) (b w)) :
    Kernel Ω := fun w => if h w then (d w).term else 0

/-- Indices after t are history agreement, root agreement, incoming
representative, uncorrected sum of active leaves, outgoing representative. -/
inductive Pass (Z : Submodule ℂ (Kernel Ω)) :
    ℕ → ℝ → (Ω → Bool) → (Ω → Bool) → Kernel Ω → Kernel Ω → Kernel Ω → Prop
  | leaf {t : ℝ} {a b h : Ω → Bool} {z : Kernel Ω}
      (u : ∀ w, Node t (a w) (b w)) (d : ∀ w, Local t (a w) (b w))
      (hz : PositiveStep Z u z) :
      Pass Z 0 t h b z (term h d) (update u z + term h d)
  | fork {t : ℝ} {n : ℕ} {a b c h : Ω → Bool} {z l r k k' : Kernel Ω}
      (left : Pass Z n (t/4) h a z k l)
      (right : Pass Z n (t/4) (fun w => h w && a w) b l k' r)
      (u : ∀ w, Node t (a w && b w) (c w))
      (hz : PositiveStep Z u r) :
      Pass Z (n+1) t h c z (k+k') (update u r)

variable {Z : Submodule ℂ (Kernel Ω)} {n : ℕ} {t : ℝ} {h b : Ω → Bool} {z k r : Kernel Ω}

theorem Pass.correction (p : Pass Z n t h b z k r) : r-z-k ∈ Z := by
  induction p with
  | leaf u d hz =>
    rw [add_sub_right_comm,add_sub_cancel_right]
    exact hz.correction
  | @fork t n a b c h z l r k k' _ _ u hz ihl ihr =>
    have eq : update u r - z - (k+k') =
        (update u r - r) + (r-l-k') + (l-z-k) := by abel
    rw [eq]
    exact Z.add_mem (Z.add_mem hz.correction ihr) ihl

theorem Pass.eval (p : Pass Z n t h b z k r) (w : Ω) :
    ∃ tr : Tree n t (b w), r w = run tr (h w) (z w) := by
  induction p with
  | leaf u d hz => exact ⟨.leaf (u w) (d w), rfl⟩
  | fork _ _ u _ ihl ihr =>
    obtain ⟨l,hl⟩ := ihl
    obtain ⟨r,hr⟩ := ihr
    refine ⟨.fork l r (u w), ?_⟩
    simp only [run,update,← hl,← hr]

variable [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- An interface for the *uncorrected* level averages. norm_bound is only
required on the actual space of representatives, not on all functions. -/
structure RawLevels (Q Ω σ : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] where
  reps : Submodule ℂ (Kernel Ω)
  negligible : Submodule ℂ (Kernel Ω)
  proj : reps → Q
  congr : ∀ u v : reps, (u : Kernel Ω) - (v : Kernel Ω) ∈ negligible → proj u = proj v
  norm_bound : ∀ (u : reps) (C : ℝ), 0 ≤ C → (∀ w, ‖(u : Kernel Ω) w‖ ≤ C) → ‖proj u‖ ≤ C
  avg : ℕ → Q
  contract : ∀ n, ‖avg n‖ ≤ 1
  raw : ℕ → reps
  diff : ∀ n, avg n - avg (n+1) = ((1/2:ℝ)^n) • proj (raw n)
  out : ℕ → reps
  history : ℕ → Ω → Bool
  steps : ∀ n, Pass negligible n (1/1024) (fun _ => true) (history n)
    0 (raw n) (out n)
  diag : Q →L[ℂ] ℂ
  diag_bound : ∀ q, ‖diag q‖ ≤ ‖q‖
  diagonal : ∀ n, diag (avg n) = 1
  slice : σ → Q →L[ℂ] ℂ
  depth : σ → ℕ
  finite : ∀ x n, depth x < n → slice x (avg n) = 0

def RawLevels.levels (D : RawLevels Q Ω σ) : Levels Q (↥D.reps) Ω σ where
  avg := D.avg
  contract := D.contract
  corrected := D.out
  val := fun r => r.val
  classOf := D.proj
  quotient := D.norm_bound
  represents := by
    intro n
    have hc := (D.steps n).correction
    rw [sub_zero] at hc
    rw [D.diff, D.congr _ _ hc]
  postorder := by
    intro n w
    obtain ⟨u,hu⟩ := (D.steps n).eval w
    exact .inr ⟨_,u,hu⟩
  diag := D.diag
  diag_bound := D.diag_bound
  diagonal := D.diagonal
  slice := D.slice
  depth := D.depth
  finite := D.finite

end Hardy

