import Hardy.Traversal
noncomputable section
namespace Hardy
open Polynomial
open scoped ComplexConjugate

def width : Vertex → ℕ
  | [] => 1024
  | _::v => 4 * width v

theorem width_formula (v : Vertex) : width v = 1024 * 4^v.length := by
  induction v with
  | nil => simp [width]
  | cons _ v h => rw [width,h,List.length_cons,pow_succ]; ring

theorem width_rate (v : Vertex) : rate v * (width v : ℝ) = 1 := by
  induction v with
  | nil => norm_num [rate,width]
  | cons _ _ ih => rw [rate,width]; push_cast; linarith

abbrev Color (v : Vertex) := Option (Fin (width v) × Fin (width v))

/-- Existence of finite fields of characteristic two. -/
axiom binary_field (n : ℕ) (hn : 0 < n) :
  ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 2^n

structure Book (q : ℕ) where
  tag : Pairs q → Fin q → Fin q
  clash : Pairs q → Pairs q → Fin 4 → Option (Fin q)
  hit : ∀ a b i, a ≠ b → tag a i = tag b i → ∃ j, clash a b j = some i

theorem books (v : Vertex) : Nonempty (Book (width v)) := by
  classical
  obtain ⟨K,f,t,h⟩ := binary_field (10+2*v.length) (by omega)
  have hc : Fintype.card K = width v := by
    rw [h,pow_add,pow_mul,width_formula]; norm_num
  have hw : 1024 ≤ width v := by
    rw [width_formula]
    have h1 : 0 < 4^v.length := by positivity
    omega
  obtain ⟨P,hi,hd⟩ := code_exists K _ hw hc
  let e := Fintype.equivFinOfCardEq hc
  choose L hl hL using collision_indices P hi hd
  refine ⟨⟨fun a i => e ((P a).eval (e.symm i)),
    fun a b j => ((L a b)[j.val]?).map e, ?_⟩⟩
  intro a b i hab he
  have hm := (hL a b (e.symm i)).mpr ⟨hab,e.injective he⟩
  obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hm
  refine ⟨⟨j,lt_of_lt_of_le hj (hl a b)⟩,?_⟩
  simp [List.getElem?_eq_getElem hj,hj']

structure Sample where
  depth : ℕ
  phase : Vertex → ℂ
  unit : ∀ v, ‖phase v‖ = 1

structure Partition where
  center : ∀ v, Fin (width v) → ℂ
  arc : ∀ v, ℂ → Fin (width v)
  unit : ∀ v j, ‖center v j‖ = 1
  near : ∀ v z, ‖z‖ = 1 → ‖z - center v (arc v z)‖ ≤ 7 * rate v / 2

namespace Partition
variable (A : Partition)
def book (v : Vertex) := (books v).some

def paint (x : Sample) : ℕ → ∀ v : Vertex, Color v
  | 0,_ => none
  | n+1,v =>
    let i := A.arc v (x.phase v)
    some (i,(book v).tag (paint x n (false::v), paint x n (true::v)) i)

def label (v : Vertex) (x : Sample) := A.paint x (x.depth + 1 - v.length) v
def children (v : Vertex) (x : Sample) : Pairs (width v) :=
  (A.label (false::v) x, A.label (true::v) x)
def same (v : Vertex) (w : Sample × Sample) : Bool :=
  decide (A.label v w.1 = A.label v w.2)
def agree (v : Vertex) (w : Sample × Sample) :=
  A.same (false::v) w && A.same (true::v) w

theorem present (v : Vertex) (x : Sample) (hx : v.length ≤ x.depth) :
    A.label v x = some (A.arc v (x.phase v),
      (book v).tag (A.children v x) (A.arc v (x.phase v))) := by
  unfold label children
  simp only [label,List.length_cons]
  rw [show x.depth + 1 - v.length = (x.depth + 1 - (v.length+1))+1 by omega,paint]

theorem missing (v : Vertex) (x : Sample) (hx : x.depth < v.length) :
    A.label v x = none := by
  rw [label,show x.depth + 1 - v.length = 0 by omega,paint]

theorem agreement (v : Vertex) (w : Sample × Sample) :
    A.agree v w = true ↔ A.children v w.1 = A.children v w.2 := by
  simp [agree,same,children]
  exact Prod.mk.injEq _ _ _ _ |>.symm |> Iff.of_eq

theorem both (v : Vertex) (w : Sample × Sample) (h : A.same v w = true)
    (hy : v.length ≤ w.2.depth) :
    v.length ≤ w.1.depth ∧ A.arc v (w.1.phase v) = A.arc v (w.2.phase v) := by
  have he := of_decide_eq_true h
  have hx : v.length ≤ w.1.depth := by
    by_contra! hh
    rw [A.missing _ _ hh,A.present _ _ hy] at he
    contradiction
  rw [A.present _ _ hx,A.present _ _ hy] at he
  exact ⟨hx,(Prod.mk.inj (Option.some.inj he)).1⟩

def phase (v : Vertex) (x : Sample) := if v.length ≤ x.depth then x.phase v else (0 : ℂ)
theorem phase_le (v : Vertex) (x : Sample) : ‖phase v x‖ ≤ 1 := by
  unfold phase; split <;> simp [x.unit]

def twist (v : Vertex) (j : Fin 4) (w : Sample × Sample) :=
  match (book v).clash (A.children v w.1) (A.children v w.2) j with
  | none => (0 : ℂ)
  | some i => (conj (A.center v i))^2

def shift (v : Vertex) (j : Fin 4) (w : Sample × Sample) :=
  A.twist v j w * phase v w.1 * phase v w.2

theorem shift_bound (v : Vertex) (j : Fin 4) (w : Sample × Sample) :
    ‖A.shift v j w‖ ≤ 1 := by
  have ht : ‖A.twist v j w‖ ≤ 1 := by
    unfold twist; split <;> simp [norm_pow,A.unit]
  rw [shift,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (phase_le v w.2)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (phase_le v w.1)).trans ht)

theorem collision (v : Vertex) (w : Sample × Sample) (h : A.agree v w = false)
    (he : A.same v w = true) : ∃ j, ‖1-A.shift v j w‖ ≤ 7*rate v := by
  have hd : A.children v w.1 ≠ A.children v w.2 := by
    intro e
    simpa [h] using (A.agreement v w).mpr e
  have hh := of_decide_eq_true he
  have hy : v.length ≤ w.2.depth := by
    by_contra! h2
    rw [A.missing _ _ h2] at hh
    have h1 : w.1.depth < v.length := by
      by_contra! h1
      rw [A.present _ _ h1] at hh
      contradiction
    apply hd
    unfold children
    rw [A.missing _ _ (by simp; omega),A.missing _ _ (by simp; omega),
        A.missing _ _ (by simp; omega),A.missing _ _ (by simp; omega)]
  obtain ⟨hx,hi⟩ := A.both _ _ he hy
  rw [A.present _ _ hx,A.present _ _ hy,← hi] at hh
  obtain ⟨j,hj⟩ := (book v).hit _ _ _ hd (Prod.mk.inj (Option.some.inj hh)).2
  refine ⟨j,?_⟩
  simp only [shift,twist,hj,phase,if_pos hx,if_pos hy]
  apply phase_error (rate_bounds v).1 (w.1.unit v).le (w.2.unit v).le (A.unit v _)
    (A.near v _ (w.1.unit v))
  rw [hi]
  exact A.near v _ (w.2.unit v)

def node (v : Vertex) (w : Sample × Sample) : Node (rate v) (A.agree v w) (A.same v w) where
  roots := (List.finRange 4).map (fun j => A.shift v j w)
  length := by simp
  unit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact A.shift_bound _ _ _
  collision := by
    intro h he
    obtain ⟨j,hj⟩ := A.collision v w h he
    exact ⟨_,List.mem_map.mpr ⟨j,by simp,rfl⟩,hj⟩
end Partition
end Hardy
