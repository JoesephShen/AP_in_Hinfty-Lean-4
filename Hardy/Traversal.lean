import Hardy.Polynomials
noncomputable section
namespace Hardy

abbrev Vertex := List Bool

def rate : Vertex → ℝ
  | [] => 1/1024
  | _::v => rate v / 4

theorem rate_bounds (v : Vertex) : 0 < rate v ∧ rate v ≤ 1/1024 := by
  induction v with
  | nil => norm_num [rate]
  | cons _ _ ih => rw [rate]; constructor <;> linarith

def layer {E : Type} [Add E] (f : Vertex → E) : ℕ → Vertex → E
  | 0,v => f v
  | n+1,v => layer f n (false::v) + layer f n (true::v)

variable {Ω Q σ : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- At each vertex only single shifts of functions from the preceding
coordinates are needed. The admissible past before an entire subtree
and before its final vertex are distinguished. -/
structure Filtration (Ω : Type) where
  Z : Submodule ℂ (Kernel Ω)
  before : Vertex → Submodule ℂ (Kernel Ω)
  past : Vertex → Submodule ℂ (Kernel Ω)
  after : Vertex → Submodule ℂ (Kernel Ω)
  enter : ∀ v, before v ≤ before (false::v)
  across : ∀ v, after (false::v) ≤ before (true::v)
  exit : ∀ v, after (true::v) ≤ past v
  start : ∀ v, before v ≤ past v
  finish : ∀ v, past v ≤ after v
  bounded : ∀ v, ∀ f ∈ past v, ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C
  W : Vertex → Submodule ℂ (Kernel Ω)
  closed : ∀ v, UniformClosed (W v)
  inZ : ∀ v, W v ≤ Z
  later : ∀ v, W v ≤ after v

structure ScanData (F : Filtration Ω) where
  eq : Vertex → Ω → Bool
  node : ∀ v w, Node (rate v) (eq (false::v) w && eq (true::v) w) (eq v w)
  phases : Vertex → List (Kernel Ω)
  masked : ∀ v z, z ∈ phases v →
    (∀ w, ‖z w‖ ≤ 1) ∧ (∀ f ∈ F.past v, z*f ∈ F.W v) ∧ ∀ f ∈ F.W v, z*f ∈ F.W v
  factors_eq : ∀ v w, multiplier (rate v) (node v w).roots =
    multiplier (rate v) ((phases v).map fun z => z w)
  leaf : ∀ v w, Local (rate v) (eq (false::v) w && eq (true::v) w) (eq v w)

namespace ScanData
variable {F : Filtration Ω} (B : ScanData F)

def history : Vertex → Ω → Bool
  | [],_ => true
  | false::v,w => history v w
  | true::v,w => history v w && B.eq (false::v) w

def delta (v : Vertex) := term (B.history v) (B.leaf v)

theorem one_visit (v : Vertex) (f : Kernel Ω) (h : f ∈ F.past v) :
    PositiveStep F.Z (B.node v) f ∧ update (B.node v) f ∈ F.after v := by
  obtain ⟨C,hC⟩ := F.bounded v f h
  obtain ⟨ht,hs⟩ := rate_bounds v
  have hh : ∀ z ∈ B.phases v, (∀ w, ‖z w‖ ≤ 1) ∧ z*f ∈ F.W v ∧
      ∀ g ∈ F.W v, z*g ∈ F.W v := by
    intro z hz
    obtain ⟨ha,hb,hc⟩ := B.masked v z hz
    exact ⟨ha,hb f h,hc⟩
  have hp : PositiveStep (F.W v) (B.node v) f :=
    ⟨ht,hs,_,_,C,le_rfl,F.closed v,hC,hh,B.factors_eq v⟩
  refine ⟨⟨ht,hs,_,_,C,F.inZ v,F.closed v,hC,hh,B.factors_eq v⟩,?_⟩
  simpa only [sub_add_cancel] using (F.after v).add_mem
    (F.later v hp.correction) (F.finish v h)

theorem traverse (hd : ∀ v, B.delta v ∈ F.after v) (n : ℕ)
    (v : Vertex) (f : Kernel Ω) (hf : f ∈ F.before v) :
    ∃ r ∈ F.after v, Pass F.Z n (rate v) (B.history v) (B.eq v)
      f (layer B.delta n v) r := by
  induction n generalizing v f with
  | zero =>
    obtain ⟨h,h'⟩ := B.one_visit v f (F.start v hf)
    exact ⟨_,(F.after v).add_mem h' (hd v),Pass.leaf (B.node v) (B.leaf v) h⟩
  | succ n ih =>
    obtain ⟨l,hl,pl⟩ := ih (false::v) f (F.enter v hf)
    obtain ⟨r,hr,pr⟩ := ih (true::v) l (F.across v hl)
    obtain ⟨h,h'⟩ := B.one_visit v r (F.exit v hr)
    exact ⟨_,h',Pass.fork (a := B.eq (false::v)) (b := B.eq (true::v)) pl pr (B.node v) h⟩
end ScanData

structure QuotientData (F : Filtration Ω) (Q σ : Type)
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] where
  reps : Submodule ℂ (Kernel Ω)
  incl : F.Z ≤ reps
  proj : reps →ₗ[ℂ] Q
  ker : ∀ u, proj u = 0 ↔ u.val ∈ F.Z
  short : ∀ (u : reps) (r : ℝ), 0 ≤ r → Small u.val r → ‖proj u‖ ≤ r
  diag : Q →L[ℂ] ℂ
  diag_short : ∀ q, ‖diag q‖ ≤ ‖q‖
  depth : σ → ℕ
  slice : σ → Q →L[ℂ] ℂ

structure Vertices {F : Filtration Ω} (B : ScanData F) (Qd : QuotientData F Q σ) where
  K : Vertex → Qd.reps
  unit : ∀ v, ‖Qd.proj (K v)‖ ≤ 1
  diag : ∀ v, Qd.diag (Qd.proj (K v)) = 1
  kill : ∀ i v, Qd.depth i < v.length → Qd.slice i (Qd.proj (K v)) = 0
  adapted : ∀ v, B.delta v ∈ F.after v
  cutoff : ∀ v, B.delta v -
    ((K v).val - (1/2 : ℂ) • ((K (false::v)).val + (K (true::v)).val)) ∈ F.Z

namespace Vertices
variable {F : Filtration Ω} {B : ScanData F} {Qd : QuotientData F Q σ}
    (V : Vertices B Qd)

def mean : ℕ → Vertex → ↥Qd.reps
  | 0,v => V.K v
  | n+1,v => (1/2:ℂ) • (mean n (false::v) + mean n (true::v))

theorem mean_bound (n : ℕ) (v : Vertex) : ‖Qd.proj (V.mean n v)‖ ≤ 1 := by
  induction n generalizing v with
  | zero => exact V.unit v
  | succ n ih =>
    rw [mean,map_smul,map_add,norm_smul,norm_div]
    norm_num
    have hh := norm_add_le (Qd.proj (V.mean n (false::v))) (Qd.proj (V.mean n (true::v)))
    linarith [ih (false::v),ih (true::v)]

theorem mean_diag (n : ℕ) (v : Vertex) : Qd.diag (Qd.proj (V.mean n v)) = 1 := by
  induction n generalizing v with
  | zero => exact V.diag v
  | succ n ih => simp only [mean,map_smul,map_add,ih,smul_eq_mul]; norm_num

theorem mean_kill (i : σ) (n : ℕ) (v : Vertex) (h : Qd.depth i < v.length + n) :
    Qd.slice i (Qd.proj (V.mean n v)) = 0 := by
  induction n generalizing v with
  | zero => exact V.kill _ _ h
  | succ n ih =>
    rw [mean,map_smul,map_add,map_smul,map_add,ih _ (by simp; omega),ih _ (by simp; omega)]
    simp

include V
theorem diff_mem (v : Vertex) : B.delta v ∈ Qd.reps := by
  have h := Qd.incl (V.cutoff v)
  have he := Qd.reps.sub_mem (V.K v).property
    (Qd.reps.smul_mem (1/2:ℂ) (Qd.reps.add_mem (V.K (false::v)).property (V.K (true::v)).property))
  simpa only [sub_add_cancel] using Qd.reps.add_mem h he

theorem layer_mem (n : ℕ) (v : Vertex) : layer B.delta n v ∈ Qd.reps := by
  induction n generalizing v with
  | zero => exact V.diff_mem v
  | succ n ih => exact Qd.reps.add_mem (ih _) (ih _)

def raw (n : ℕ) (v : Vertex) : Qd.reps := ⟨_,V.layer_mem n v⟩

theorem mean_step (n : ℕ) (v : Vertex) :
    Qd.proj (V.mean n v) - Qd.proj (V.mean (n+1) v) =
      (1/2 : ℂ)^n • Qd.proj (V.raw n v) := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero,one_smul,← map_sub,← sub_eq_zero,← map_sub,Qd.ker]
    have h := F.Z.neg_mem (V.cutoff v)
    rw [neg_sub] at h
    exact h
  | succ n ih =>
    have he : V.raw (n+1) v = V.raw n (false::v) + V.raw n (true::v) := rfl
    rw [mean,mean,map_smul,map_smul,map_add,map_add,he,map_add,pow_succ',mul_smul,
      ← smul_sub,add_sub_add_comm,ih,ih,← smul_add]

theorem output (n : ℕ) :
    ∃ r : Qd.reps, Pass F.Z n (1/1024) (fun _ => true) (B.eq [])
      0 (V.raw n []) r := by
  obtain ⟨r,_,h⟩ := B.traverse V.adapted n [] 0 (F.before []).zero_mem
  have hm := h.correction
  rw [sub_zero] at hm
  have hr : r ∈ Qd.reps := by
    simpa only [sub_add_cancel] using Qd.reps.add_mem (Qd.incl hm) (V.layer_mem n [])
  exact ⟨⟨r,hr⟩,h⟩

def levels : RawLevels Q Ω σ where
  reps := Qd.reps
  negligible := F.Z
  proj := Qd.proj
  congr u v h := sub_eq_zero.mp (by rw [← map_sub,Qd.ker]; exact h)
  norm_bound := Qd.short
  avg n := Qd.proj (V.mean n [])
  contract n := V.mean_bound n []
  raw n := V.raw n []
  diff n := by
    rw [V.mean_step]
    simpa using (Complex.coe_smul ((1/2:ℝ)^n) (Qd.proj (V.raw n [])))
  out n := (V.output n).choose
  history _ := B.eq []
  steps n := (V.output n).choose_spec
  diag := Qd.diag
  diag_bound := Qd.diag_short
  diagonal n := V.mean_diag n []
  slice := Qd.slice
  depth := Qd.depth
  finite i n h := V.mean_kill i n [] (by simpa using h)
end Vertices
end Hardy
