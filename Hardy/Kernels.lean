import Hardy.Labels
noncomputable section
namespace Hardy
open scoped ComplexConjugate
abbrev Pair := Sample × Sample

namespace Partition
variable (A : Partition)
def cross (v : Vertex) (w : Pair) := phase v w.1 * conj (phase v w.2)
theorem cross_bound (v : Vertex) (w : Pair) : ‖cross v w‖ ≤ 1 := by
  rw [cross,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (phase_le _ _)).trans (phase_le _ _)

theorem cross_near (v : Vertex) (w : Pair) (h : A.same v w = true)
    (hy : v.length ≤ w.2.depth) : ‖cross v w-1‖ ≤ 7 * rate v := by
  obtain ⟨hx,he⟩ := A.both v w h hy
  have hh := A.near v _ (w.1.unit v)
  rw [he] at hh
  have h2 := A.near v _ (w.2.unit v)
  have hc : w.2.phase v * conj (w.2.phase v) = 1 := by
    rw [mul_comm,Complex.conj_mul',w.2.unit]; norm_num
  have eq : cross v w - 1 = (w.1.phase v - w.2.phase v) * conj (w.2.phase v) := by
    rw [sub_mul,hc,cross,phase,phase,if_pos hx,if_pos hy]
  rw [eq,norm_mul,RCLike.norm_conj,w.2.unit,mul_one]
  rw [← dist_eq_norm] at hh h2 ⊢
  linarith [dist_triangle_right (w.1.phase v) (w.2.phase v) (A.center v (A.arc v (w.2.phase v)))]

def localData (v : Vertex) (w : Pair) : Local (rate v) (A.agree v w) (A.same v w) := by
  by_cases hy : v.length < w.2.depth
  · refine ⟨1,cross v w,cross (false::v) w,
      if A.same (false::v) w then cross (true::v) w else 0,
      by simp,cross_bound _ _,cross_bound _ _,?_,?_⟩
    · split
      · exact cross_bound _ _
      · simp
    · intro h k
      obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [if_pos hl]
      have h1 := A.cross_near (false::v) w hl hy
      have h2 := A.cross_near (true::v) w hr hy
      rw [rate] at h1 h2
      exact ⟨A.cross_near _ _ k hy.le,by linarith [norm_nonneg (cross (false::v) w-1)],
        by linarith [norm_nonneg (cross (true::v) w-1)]⟩
  · exact ⟨0,1,1,1,by simp,by simp,by simp,by simp,by
      intro _ _
      have h := (rate_bounds v).1
      simp only [sub_self,norm_zero]
      exact ⟨by positivity,by positivity,by positivity⟩⟩

def hist : Vertex → Pair → Bool
  | [],_ => true
  | false::v,w => hist v w
  | true::v,w => hist v w && A.same (false::v) w

def K (v : Vertex) (w : Pair) := if A.hist v w then cross v w else 0

theorem hist_self (v : Vertex) (x : Sample) : A.hist v (x,x) = true := by
  induction v with
  | nil => rfl
  | cons b v h => cases b <;> simp [hist,h,same]

theorem diagonal (v : Vertex) (x : Sample) (h : v.length ≤ x.depth) :
    A.K v (x,x) = 1 := by
  simp only [K,A.hist_self,if_true,cross,phase,if_pos h]
  rw [mul_comm,Complex.conj_mul',x.unit]; norm_num

theorem vanish (v : Vertex) (x : Sample) (h : x.depth < v.length) (y : Sample) :
    A.K v (x,y) = 0 := by simp [K,cross,phase,not_le.mpr h]

theorem bound (v : Vertex) (w : Pair) : ‖A.K v w‖ ≤ 1 := by
  unfold K; split
  · exact cross_bound _ _
  · simp

def difference (v : Vertex) : Kernel Pair :=
  A.K v - (1/2:ℂ) • (A.K (false::v)+A.K (true::v))

def truncate (v : Vertex) (f : Kernel Pair) (w : Pair) :=
  if v.length < w.2.depth then f w else 0

theorem leaf_eq (v : Vertex) : term (A.hist v) (A.localData v) =
    truncate v (A.difference v) := by
  funext w
  by_cases hy : v.length < w.2.depth
  · by_cases hh : A.hist v w = true
    · simp [term,localData,hy,Local.term,truncate,difference,K,hist,hh]
      <;> split <;> ring
    · simp [term,localData,hy,Local.term,truncate,difference,K,hist,hh]
  · simp [term,localData,hy,Local.term,truncate]
end Partition

structure Adapted (A : Partition) (F : Filtration Pair) : Prop where
  shift : ∀ v j, ∀ f ∈ F.past v, A.shift v j * f ∈ F.W v
  repeatShift : ∀ v j, ∀ f ∈ F.W v, A.shift v j * f ∈ F.W v
  K : ∀ v, A.K v ∈ F.after v
  truncate : ∀ v, ∀ f ∈ F.after v, Partition.truncate v f ∈ F.after v

namespace Adapted
variable {A : Partition} {F : Filtration Pair} (H : Adapted A F)
def scan (H : Adapted A F) : ScanData F where
  eq := A.same
  node := A.node
  leaf := A.localData
  phases v := (List.finRange 4).map (A.shift v)
  masked := by
    intro v z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨A.shift_bound _ _,H.shift v j,H.repeatShift v j⟩
  factors_eq := by
    intro v w
    simp [Partition.node,List.map_map,Function.comp_def]

theorem hist_eq (v : Vertex) : H.scan.history v = A.hist v := by
  funext w
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact ih
    · exact congrArg (fun x => x && A.same (false::v) w) ih

theorem delta_eq (v : Vertex) : H.scan.delta v = Partition.truncate v (A.difference v) := by
  rw [ScanData.delta,H.hist_eq]
  exact A.leaf_eq v

theorem adapted (v : Vertex) : H.scan.delta v ∈ F.after v := by
  rw [H.delta_eq]
  apply H.truncate
  apply (F.after v).sub_mem (H.K v)
  apply (F.after v).smul_mem
  apply (F.after v).add_mem
  · exact F.finish v (F.exit v (F.finish _ (F.start _ (F.across v (H.K _)))))
  · exact F.finish v (F.exit v (H.K _))
end Adapted
end Hardy
