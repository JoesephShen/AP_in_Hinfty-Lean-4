import Hardy.Curve
noncomputable section
namespace Hardy
open Filter Topology
variable {A : Partition} {C : Coordinates A stamp}

def restriction (F : ∀ k, ProductFejer C k) : Restriction (ProductFejer.means F) where
  q k a := ((F k).avg a (4*a+1)).comp (ProductFejer.incl C)
  short k a u := (F k).bound a (4*a+1) (ProductFejer.incl C u)
  converge u f g h k := (F k).diagonal u f g h
  D k := (F k).shift
  left k := (F k).left
  right k := (F k).right
  shortL k := (F k).left_bound
  shortR k := (F k).right_bound
  pos g hg := hg.2.mono fun k hk => (F k).gap g hk
  scalar u f g h k := (F k).coefficient u f g h

/-- Hahn–Banach separation in the actual supremum norm. -/
axiom uniform_separation {I : Type} {V W : Functions I} (hb : Bdd V) (hw : W ≤ V) (u : V)
    (hu : u.val ∉ uclose W) : ∃ ψ : V →ₗ[ℂ] ℂ, ShortForm ψ ∧
      (∀ g : V, g.val ∈ W → ψ g = 0) ∧ ψ u ≠ 0

theorem tree_class (F : ∀ k, ProductFejer C k) {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q] (D : C.axes.Quot Q) :
    ∃ u : C.axes.R, ‖D.p u‖ = 1 ∧ Tendsto (fun k => (F k).haar (ProductFejer.incl C u)) atTop (𝓝 1) ∧
    ∀ x : Sample, (fun y => u.val (x,y)) ∈ uclose C.Z := by
  let M := ProductFejer.means F
  obtain ⟨G,hlim,hn,_,hs⟩ := (M.vertices D).levels.levels.limit
  obtain ⟨u,hu,_⟩ := D.repr G 1 one_pos
  subst G
  refine ⟨u,hn,diagonal_limit (M.vertices D).levels ((restriction F).pairings D).data u hlim,?_⟩
  intro x
  by_contra h
  obtain ⟨ψ,hb,hz,hne⟩ := uniform_separation C.bounded C.axes.strictly
    (C.axes.row C.closedY x u) h
  let i : C.axes.Slice := ⟨x,ψ,hb,fun g hg => hz g hg.1⟩
  exact hne (((Axes.slice_exists C.closedY D i).choose_spec u).symm.trans (hs i))

/-- The cocycle before either approximation property or the trace is invoked. -/
def Witness : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
     (_ : CompleteSpace Y) (_ : Nontrivial Y)
     (T : TaylorModel Y) (B : Localizer) (d : ℕ → ℕ)
     (O : B.Orbit T.R d) (F : Tests Y → Op Y),
     F ∈ ambientT Y ∧ Cycle (boundaries O.W.x) F ∧ UnitDistance (boundaries O.W.x) F

theorem build_witness {Q I σ : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [CompleteSpace Q] {L : RawLevels Q (I × I) σ} {P : Pairings L}
    (S : SourceTensor L P) (T : ∀ a, Spectrum S a) : Witness := by
  obtain ⟨Y,g,v,c,n,M,⟨B⟩⟩ := liu_shen_core
  obtain ⟨A⟩ := localizer_exists
  obtain ⟨s,hs,_⟩ := M.has_split
  obtain ⟨q,hq,h1,_,hz⟩ := L.levels.limit
  obtain ⟨u,hu,_⟩ := P.repr q 1 one_pos
  have hd := diagonal_limit L P.data u (by rw [hu]; exact hq)
  obtain ⟨a,ha⟩ := choose_degrees (P.data.restricted u) (P.data.diagonal u) (P.data.fejer u) hd
  obtain ⟨O⟩ := A.orbit_exists B (T a).D
  let D := (((T a).fourier A).atoms B O).transport.toLift M.kernel s hs
  have hc : Cycle D.C (D.lift u) := by
    intro φ
    apply D.slice_test
    intro i hi
    rw [D.read i hi u (by rw [hu]; exact hz),map_zero]
  exact ⟨Y,g,v,c,n,M,A,_,O,_,D.belongs u,hc.map s.s,norm_one D u (hu ▸ h1) ha⟩

theorem unit_cycle : Witness := by
  obtain ⟨A,C,⟨F⟩⟩ := product_tori stamp
  obtain ⟨Q,g,v,c,⟨D⟩⟩ := C.axes.quotient_exists
  exact build_witness ((restriction F).source D) ((restriction F).spectrum D)

theorem no_ap : ¬ AP Hinf := by
  obtain ⟨Y,g,v,c,n,T,B,d,O,F,hF,hc,hn⟩ := unit_cycle
  intro h
  have hb := (lemma_one T O.W.x F hF hc).1 (.inr h)
  exact (by norm_num : ¬ (1:ℝ) ≤ 0) (hn.1 F hb 0 le_rfl (by simp))

theorem calkin_obstruction : Obstruction := by
  obtain ⟨Y,g,v,c,n,T,B,d,O,F,hF,hc,hn⟩ := unit_cycle
  obtain ⟨_,_,hd,ht⟩ := lemma_one T O.W.x F hF hc
  have ho : Outer (boundaries O.W.x) F := by
    refine ⟨hd,?_⟩
    rintro ⟨G,hg,he⟩
    obtain ⟨H,hh,h0⟩ := ht G hg 0 le_rfl (by intro V i; rw [he V,sub_self,norm_zero,zero_mul])
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) (hn.1 H hh 0 le_rfl h0)
  exact ⟨Y,g,v,T,B,d,O,F,hc,hn,kernel_of_outer ho (tensor_range F hF) _ hF,
    fun h => no_ap (T.equiv_ap.mp h),fun h => no_ap (trace_reverse T.R h)⟩

theorem no_uap : ¬ UAP DiscAlgebra := disc_corollary no_ap

theorem hardy_announcement : Obstruction ∧ ¬ AP Hinf ∧ ¬ UAP DiscAlgebra :=
  ⟨calkin_obstruction,no_ap,no_uap⟩
end Hardy
