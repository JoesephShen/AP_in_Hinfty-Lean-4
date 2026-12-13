import Hardy.Scan

noncomputable section
namespace Hardy

/-- Each comparison is indexed by the equality of the two child pairs
and by equality of the returned labels, in that order. -/
structure Node (t : ℝ) (same label : Bool) where
  roots : List ℂ
  length : roots.length ≤ 4
  unit : ∀ z ∈ roots, ‖z‖ ≤ 1
  collision : same = false → label = true → ∃ z ∈ roots, ‖1-z‖ ≤ 7*t

/-- Local kernel values with the history test already applied within the
subtree. The external history is accounted for by the recursion. -/
structure Local (t : ℝ) (same label : Bool) where
  a : ℂ
  u : ℂ
  v : ℂ
  w : ℂ
  coeff : ‖a‖ ≤ 1
  parent : ‖u‖ ≤ 1
  left : ‖v‖ ≤ 1
  right : ‖w‖ ≤ 1
  common : same = true → label = true →
    ‖u-1‖ ≤ 7*t ∧ ‖v-1‖ ≤ 7*t ∧ ‖w-1‖ ≤ 7*t

variable {t : ℝ} {a b c p : Bool}

def Local.term (d : Local t c b) : ℂ := d.a * (d.u - (d.v+d.w)/2)

theorem Local.bound (d : Local t c b) : ‖d.term‖ ≤ 2 := by
  unfold term
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) d.coeff)
  apply le_trans (norm_sub_le _ _)
  rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le d.v d.w, d.left, d.right, d.parent]

theorem leaf_change (n : Node t c b) (d : Local t c b) (p : Bool) :
    Change t n.roots (if p then d.term else 0) p (p && b) := by
  cases p with
  | false => exact .apart rfl
  | true =>
    cases b with
    | false => exact .lose d.bound
    | true =>
      cases c with
      | false => exact .hit (n.collision rfl rfl) d.bound
      | true =>
        obtain ⟨hu,hv,hw⟩ := d.common rfl rfl
        exact .agree (matched _ _ _ _ _ d.coeff hu hv hw)

theorem join_change (ht : 0 < t) (n : Node t c b) (p : Bool) :
    Change t n.roots 0 (p && c) (p && b) := by
  cases p with
  | false => exact .apart rfl
  | true =>
    cases c <;> cases b
    · exact .apart rfl
    · exact .hit (n.collision rfl rfl) (by simp)
    · exact .lose (by simp)
    · exact .agree (by simp; positivity)

/-- Height, reciprocal alphabet size at the top, root comparison. -/
inductive Tree : ℕ → ℝ → Bool → Type
  | leaf {t : ℝ} {c b : Bool} (node : Node t c b) (d : Local t c b) : Tree 0 t b
  | fork {n : ℕ} {t : ℝ} {a b c : Bool}
    (l : Tree n (t/4) a) (r : Tree n (t/4) b)
    (node : Node t (a && b) c) : Tree (n+1) t c

def run : {n : ℕ} → {t : ℝ} → {b : Bool} → Tree n t b → Bool → ℂ → ℂ
  | _,t,_,.leaf node d,p,z => multiplier t node.roots * z + (if p then d.term else 0)
  | _,t,_,.fork (a := a) l r node,p,z =>
    multiplier t node.roots * run r (p && a) (run l p z)

def budget : ℕ → ℝ → ℝ
  | 0,t => t
  | n+1,t => budget n (t/4) + budget n (t/4) + t

theorem budget_le (n : ℕ) {t : ℝ} (ht : 0 < t) : budget n t ≤ 2*t := by
  induction n generalizing t with
  | zero => rw [budget]; linarith
  | succ n ih =>
    rw [budget]
    linarith [ih (show 0 < t/4 by positivity)]

theorem scan_tree {n : ℕ} (u : Tree n t b) (ht : 0 < t) (hs : t ≤ 1/1024)
    {s : ℝ} {z : ℂ} (h : Scan p s z) :
    Scan (p && b) (s+budget n t) (run u p z) := by
  induction u generalizing p s z with
  | leaf node d =>
    rw [budget,run]
    exact .step h ht hs node.length node.unit (leaf_change node d p)
  | @fork n t a b c l r node il ir =>
    have ht' : 0 < t/4 := by positivity
    have hs' : t/4 ≤ 1/1024 := by linarith
    have left := il ht' hs' h
    have right := ir ht' hs' left
    rw [Bool.and_assoc] at right
    have fin := Scan.step right ht hs node.length node.unit (join_change ht node p)
    simpa only [run, budget, add_assoc, add_zero] using fin

theorem tree_bound {n : ℕ} (u : Tree n (1/1024) b) : ‖run u true 0‖ ≤ 8 := by
  apply (scan_tree u (by norm_num) le_rfl .start).bound
  linarith [budget_le n (show (0:ℝ) < 1/1024 by norm_num)]

end Hardy
