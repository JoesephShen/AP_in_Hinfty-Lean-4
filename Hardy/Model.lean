import Hardy.Compact
import Hardy.Main

noncomputable section
namespace Hardy
open Filter Topology
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def compactBall (U : Op X) :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ‖x‖ ≤ 1 → U x ∈ K

abbrev DualX (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] ℂ

def adj (U : Op X) : Op (DualX X) :=
  (ContinuousLinearMap.compL ℂ X X ℂ).flip U

/-- Textbook Schauder theorem and Hahn–Banach norm identity. -/
axiom compact_adjoint [CompleteSpace X] (U : Op X) :
    (compactBall U → compactBall (adj U)) ∧ ‖adj U‖ = ‖U‖

theorem compact_left (P : ℕ → Op X) (C : ℝ) (hb : ∀ n, ‖P n‖ ≤ C)
    (strong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (U : Op X) (hU : compactBall U) :
    Tendsto (fun n => P n * U) atTop (𝓝 U) := by
  obtain ⟨K,hK,h⟩ := hU
  have hc := (norm_nonneg _).trans (hb 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_compact P C hc (fun n x => ((P n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))) strong K hK _ (half_pos he)] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos he).le
  intro x hx
  exact (hn _ (h x hx.le)).le

theorem compact_both [CompleteSpace X] (P : ℕ → Op X) (C : ℝ) (hb : ∀ n, ‖P n‖ ≤ C)
    (strong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (shrinking : ∀ f, Tendsto (fun n => adj (P n) f) atTop (𝓝 f))
    (U : Op X) (hU : compactBall U) :
    Tendsto (fun n => P n * U * P n) atTop (𝓝 U) := by
  have left := compact_left P C hb strong U hU
  have right := compact_left (fun n => adj (P n)) C
    (fun n => (compact_adjoint (P n)).2.trans_le (hb n))
    shrinking (adj U) ((compact_adjoint U).1 hU)
  have lim : Tendsto (fun n => ‖P n * U - U‖ * C + ‖adj (P n) * adj U - adj U‖)
      atTop (𝓝 0) := by
    simpa using (((left.sub_const U).norm.mul_const C).add ((right.sub_const (adj U)).norm))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  rw [dist_eq_norm,show P n * U * P n - U = (P n * U - U) * P n + (U * P n - U)
    by rw [sub_mul]; abel]
  apply lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt _ hn)
  apply add_le_add
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · rw [← (compact_adjoint (U * P n - U)).2]
    have eq : adj (U * P n - U) = adj (P n) * adj U - adj U := by
      apply ContinuousLinearMap.ext
      intro f
      apply ContinuousLinearMap.ext
      intro x
      exact map_sub f _ _
    rw [eq]

/-- Liu–Shen, Thm 1.1, Cor. 10.30(i), Lemma 7.9. Only the shrinking
partial sums and the split contractive symbol maps are requested. -/
structure TaylorModel (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  R : Representation X
  kernel : ∀ U, R.p U = 0 ↔ compactBall U
  P : ℕ → Op X
  bound : ℝ
  bounded : ∀ n, ‖P n‖ ≤ bound
  finite : ∀ n, ∃ r, RankLE X r (P n)
  strong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)
  shrinking : ∀ f, Tendsto (fun n => adj (P n) f) atTop (𝓝 f)

axiom liu_shen : ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
  CompleteSpace Y ∧ Nontrivial Y ∧ Nonempty (TaylorModel Y)

/-- Textbook norming pair. -/
axiom norming_pair [Nontrivial X] :
  ∃ (x : X) (f : DualX X), ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1

theorem TaylorModel.ap_kernel [CompleteSpace X] (M : TaylorModel X) :
    AP ↥M.R.p.ker :=
  M.R.kernel_ap M.P M.bound M.bounded M.finite fun U =>
    compact_both M.P M.bound M.bounded M.strong M.shrinking U.val
      ((M.kernel U.val).mp U.property)

theorem TaylorModel.has_split [CompleteSpace X] [Nontrivial X] (M : TaylorModel X) :
    ∃ S : Split X ↥M.R.p.ker, S.s = M.R.s ∧ S.p = M.R.p := by
  obtain ⟨x,f,hx,hf,h⟩ := norming_pair (X := X)
  exact ⟨M.R.split M.ap_kernel x f hx hf h,rfl,rfl⟩

theorem calkin_split :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (R : Representation Y) (S : Split Y ↥R.p.ker),
      S.s = R.s ∧ S.p = R.p ∧ ∀ U, S.p U = 0 ↔ compactBall U := by
  obtain ⟨Y,g,v,c,n,⟨M⟩⟩ := liu_shen
  obtain ⟨S,hs,hp⟩ := M.has_split
  exact ⟨Y,g,v,M.R,S,hs,hp,by rw [hp]; exact M.kernel⟩
end Hardy
