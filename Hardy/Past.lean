import Hardy.UniformProduct
noncomputable section
namespace Hardy
open scoped ComplexConjugate

abbrev SF := Functions Sample
def Sees {α : Type} (V : SF) (b : Sample → α) := ∀ f : α → ℂ, (fun x => f (b x)) ∈ V
def mask (n : ℕ) (x : Sample) : ℂ := if n < x.depth then 1 else 0
def arcAt (A : Partition) (v : Vertex) (x : Sample) :=
  if v.length ≤ x.depth then A.arc v (x.phase v) else A.arc v 1

variable {α β : Type} {V U : SF} {b : Sample → α}
theorem Sees.mono (h : Sees V b) (hu : V ≤ U) : Sees U b := fun f => hu (h f)
theorem Sees.post (h : Sees V b) (g : α → β) : Sees V (fun x => g (b x)) :=
  fun f => h (f ∘ g)

theorem Sees.pair [Fintype α] {c : Sample → β}
    (h : Sees V b) (k : Sees V c) (hm : Acts V V V) :
    Sees V (fun x => (b x,c x)) := by
  classical
  intro f
  have he : (fun x => f (b x,c x)) =
      ∑ a : α, (fun x => if b x = a then (1:ℂ) else 0) * (fun x => f (a,c x)) := by
    funext x; simp [Finset.sum_apply]
  rw [he]
  exact V.sum_mem fun a _ => hm _ (h (fun j => if j = a then 1 else 0)) _ (k (fun j => f (a,j)))

theorem Sees.matrix [Fintype α] (h : Sees V b) (M : α → α → ℂ) :
    (fun w : Pair => M (b w.1) (b w.2)) ∈ box V V := by
  classical
  have he : (fun w : Pair => M (b w.1) (b w.2)) =
      ∑ a : α, rect (fun x => if b x = a then (1:ℂ) else 0) (fun x => M a (b x)) := by
    funext x; simp [Finset.sum_apply,rect]
  rw [he]
  exact (box V V).sum_mem fun a _ =>
    rect_mem (h (fun j => if j = a then 1 else 0)) (h (M a))

/-- One-variable function spaces. Before the subtree, before its
last coordinate, after the coordinate, and positive in that coordinate. -/
structure Axes (A : Partition) where
  Y : SF
  E : SF
  Z : SF
  pre : Vertex → SF
  past : Vertex → SF
  post : Vertex → SF
  strict : Vertex → SF
  enter : ∀ v, pre v ≤ pre (false::v)
  across : ∀ v, post (false::v) ≤ pre (true::v)
  exit : ∀ v, post (true::v) ≤ past v
  start : ∀ v, pre v ≤ past v
  finish : ∀ v, past v ≤ post v
  inside : ∀ v, post v ≤ Y
  bounded : Bdd Y
  analytic : E ≤ Y
  strictly : Z ≤ Y
  strictE : ∀ v, strict v ≤ E
  strictZ : ∀ v, strict v ≤ Z
  strictPost : ∀ v, strict v ≤ post v
  pastMul : ∀ v, Acts (past v) (past v) (past v)
  postMul : ∀ v, Acts (post v) (post v) (post v)
  pastStrict : ∀ v, Acts (past v) (strict v) (strict v)
  strictMul : ∀ v, Acts (strict v) (strict v) (strict v)
  phase : ∀ v, Partition.phase v ∈ strict v
  bar : ∀ v, (fun x => conj (Partition.phase v x)) ∈ post v
  arcs : ∀ v, Sees (post v) (arcAt A v)
  constants : (1 : Sample → ℂ) ∈ pre []
  masks : ∀ v n, mask n ∈ post v
  pieces : ∀ v {α : Type} [Fintype α] (b : Sample → α),
    (∀ n, ∃ g, Sees (post v) g ∧ ∀ x : Sample, x.depth = n → b x = g x) → Sees (post v) b

namespace Axes
variable {A : Partition} (H : Axes A)
theorem before_after (v : Vertex) : H.pre v ≤ H.post v := (H.start v).trans (H.finish v)
theorem leftPast (v : Vertex) : H.post (false::v) ≤ H.past v :=
  (H.across v).trans ((H.before_after _).trans (H.exit v))

theorem observe (v : Vertex) (n : ℕ) :
    ∃ g, Sees (H.post v) g ∧ ∀ x : Sample, x.depth = n → A.label v x = g x := by
  
    suffices ∀ m : ℕ, ∀ u : Vertex, n + 1 - u.length ≤ m →
        ∃ g, Sees (H.post u) g ∧ ∀ x : Sample, x.depth = n → A.label u x = g x from
      this _ v le_rfl
    intro m
    induction m with
    | zero =>
      intro u h
      refine ⟨fun _ => none, (H.arcs u).post (fun _ => none),fun x hx => ?_⟩
      exact A.missing _ _ (by omega)
    | succ m im =>
      intro u h
      by_cases hu : n < u.length
      · exact ⟨fun _ => none,(H.arcs u).post (fun _ => none),fun x hx => A.missing _ _ (by omega)⟩
      obtain ⟨l,hl,el⟩ := im (false::u) (by simp; omega)
      obtain ⟨r,hr,er⟩ := im (true::u) (by simp; omega)
      have hp := (hl.mono (H.leftPast u)).pair (hr.mono (H.exit u)) (H.pastMul u)
      have hq := (H.arcs u).pair (hp.mono (H.finish u)) (H.postMul u)
      refine ⟨_,hq.post (fun p => some (p.1,(Partition.book u).tag p.2 p.1)),fun x hx => ?_⟩
      have hh : u.length ≤ x.depth := by omega
      rw [A.present _ _ hh]
      simp only [Partition.children,el _ hx,er _ hx,arcAt,if_pos hh]
      rfl

theorem sees_label (v : Vertex) : Sees (H.post v) (A.label v) :=
  H.pieces v _ (H.observe v)
theorem sees_children (v : Vertex) : Sees (H.past v) (A.children v) :=
  ((H.sees_label _).mono (H.leftPast v)).pair ((H.sees_label _).mono (H.exit v)) (H.pastMul v)

theorem bdd {V : SF} (h : V ≤ H.Y) : Bdd V := fun f hf => H.bounded _ (h hf)

def filtration : Filtration Pair where
  Z := box H.E H.Z
  before v := box (H.pre v) (H.pre v)
  past v := box (H.past v) (H.past v)
  after v := box (H.post v) (H.post v)
  W v := box (H.strict v) (H.strict v)
  enter v := box_mono (H.enter v) (H.enter v)
  across v := box_mono (H.across v) (H.across v)
  exit v := box_mono (H.exit v) (H.exit v)
  start v := box_mono (H.start v) (H.start v)
  finish v := box_mono (H.finish v) (H.finish v)
  bounded v f hf := by
    have h := H.bdd ((H.finish v).trans (H.inside v))
    obtain ⟨r,_,hr⟩ := box_bound h h f hf
    exact ⟨r,hr⟩
  closed _ := box_closed _ _
  inZ v := box_mono (H.strictE v) (H.strictZ v)
  later v := box_mono (H.strictPost v) (H.strictPost v)

def indicator (b : Pair → Bool) (w : Pair) : ℂ := if b w then 1 else 0

theorem hist_mem (v : Vertex) : indicator (A.hist v) ∈ H.filtration.before v := by
  induction v with
  | nil =>
    have e : indicator (A.hist []) = rect 1 1 := by funext; simp [indicator,Partition.hist,rect]
    rw [e]
    exact rect_mem H.constants H.constants
  | cons b v ih =>
    cases b
    · exact H.filtration.enter v ih
    · have h : indicator (A.same (false::v)) ∈ H.filtration.after (false::v) := by
        change (fun w : Pair => if A.same (false::v) w then (1:ℂ) else 0) ∈ box (H.post (false::v)) (H.post (false::v))
        simpa [Partition.same] using
          (H.sees_label (false::v)).matrix (fun i j => if i = j then 1 else 0)
      have e : indicator (A.hist (true::v)) = indicator (A.hist v) * indicator (A.same (false::v)) := by
        funext w
        cases he : A.hist v w <;> simp [indicator,Partition.hist,he]
      rw [e]
      have hb := H.bdd (H.inside (false::v))
      exact H.filtration.across v (box_mul (H.postMul _) (H.postMul _) hb hb hb hb _
        (box_mono (H.before_after _) (H.before_after _) (H.filtration.enter v ih)) _ h)

theorem twisted (v : Vertex) (j : Fin 4) : A.shift v j ∈ H.filtration.W v := by
  let c := fun p q => match (Partition.book v).clash p q j with
    | none => (0:ℂ)
    | some i => (conj (A.center v i))^2
  have ht := (H.sees_children v).matrix c
  have h1 := H.bdd ((H.finish v).trans (H.inside v))
  have h2 := H.bdd ((H.strictPost v).trans (H.inside v))
  have he : A.shift v j = A.twist v j * rect (Partition.phase v) (Partition.phase v) := by
    funext w; simp [Partition.shift,rect,mul_assoc]
  rw [he]
  exact box_mul (H.pastStrict v) (H.pastStrict v) h1 h1 h2 h2 _ ht _
    (rect_mem (H.phase v) (H.phase v))

theorem kernel_mem (v : Vertex) : A.K v ∈ box (H.strict v) (H.post v) := by
  have he : A.K v = indicator (A.hist v) * rect (Partition.phase v)
      (fun x => conj (Partition.phase v x)) := by
    funext w; simp [Partition.K,Partition.cross,indicator,rect]
  rw [he]
  have h1 := H.bdd ((H.finish v).trans (H.inside v))
  have h2 := H.bdd (H.inside v)
  have h3 := H.bdd ((H.strictPost v).trans (H.inside v))
  have hm : Acts (H.past v) (H.post v) (H.post v) :=
    fun f hf => H.postMul v f (H.finish v hf)
  exact box_mul (H.pastStrict v) hm h1 h1 h3 h2 _ (H.filtration.start v (H.hist_mem v))
    _ (rect_mem (H.phase v) (H.bar v))

theorem adapted : Adapted A H.filtration := by
  constructor
  · intro v j f hf
    rw [mul_comm]
    have h1 := H.bdd ((H.finish v).trans (H.inside v))
    have h2 := H.bdd ((H.strictPost v).trans (H.inside v))
    exact box_mul (H.pastStrict v) (H.pastStrict v) h1 h1 h2 h2 f hf _ (H.twisted v j)
  · intro v j
    have h := H.bdd ((H.strictPost v).trans (H.inside v))
    exact box_mul (H.strictMul v) (H.strictMul v) h h h h _ (H.twisted v j)
  · intro v
    exact box_mono (H.strictPost v) le_rfl (H.kernel_mem v)
  · intro v f hf
    have h := H.bdd (H.inside v)
    have he : Partition.truncate v f = rect 1 (mask v.length) * f := by
      funext w; simp [Partition.truncate,rect,mask]
    rw [he]
    have ho : (1 : Sample → ℂ) ∈ H.post v := (H.arcs v) (fun _ => 1)
    exact box_mul (H.postMul v) (H.postMul v) h h h h _ (rect_mem ho (H.masks _ _)) f hf
end Axes
end Hardy
