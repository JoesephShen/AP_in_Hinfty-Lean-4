import Hardy.Nuclear
noncomputable section
namespace Hardy

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A functional on a nuclear subspace. Values away from J are immaterial.
The bound is requested for every decomposition, hence for the infimum. -/
structure NuclearDual (J : Op E → Prop) (h : Op E → ℂ) : Prop where
  add : ∀ T U, J T → J U → h (T+U) = h T + h U
  smul : ∀ (c : ℂ) T, J T → h (c • T) = c * h T
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, J T → ∀ a : Expansion T, ‖h T‖ ≤ C * a.cost

def corner (p : E →L[ℂ] F) (s : F →L[ℂ] E) (T : Op E) := p.comp (T.comp s)

theorem NuclearDual.pull {J : Op E → Prop} {K : Op F → Prop} {h : Op F → ℂ}
    (hh : NuclearDual K h) (p : E →L[ℂ] F) (s : F →L[ℂ] E)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (hs : ∀ x, ‖s x‖ ≤ ‖x‖)
    (incl : ∀ T, J T → K (corner p s T)) :
    NuclearDual J (fun T => h (corner p s T)) := by
  constructor
  · intro T U hT hU
    rw [← hh.add _ _ (incl _ hT) (incl _ hU)]
    congr 1
    ext x
    simp [corner]
  · intro c T hT
    rw [← hh.smul c _ (incl _ hT)]
    congr 1
    ext x
    simp [corner]
  · obtain ⟨C,hC,hb⟩ := hh.bound
    exact ⟨C,hC,fun T ht a => (hb _ (incl T ht) (a.through p s)).trans
      (mul_le_mul_of_nonneg_left (a.short p s hp hs) hC)⟩

/-- Grothendieck's trace criterion, in its two usual directions.
The forward trace evaluates any nuclear series. For the converse
it suffices that a bounded functional agree with trace on rank one. -/
axiom grothendieck_trace :
  (AP Hinf → ∃ h : Op Hinf → ℂ, NuclearDual Nuclear h ∧
    ∀ T : Op Hinf, ∀ a : Expansion T, h T = ∑' i, a.f i (a.x i)) ∧
  ((∃ h : Op Hinf → ℂ, NuclearDual Nuclear h ∧
    ∀ (f : DualX Hinf) (x : Hinf), h (f.smulRight x) = f x) → AP Hinf)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : Representation X)
def vanishing (T : Op (Op X)) := Nuclear T ∧ ∀ V, R.p V = 0 → T V = 0

def traceExact := ∃ h : Op (Op X) → ℂ, NuclearDual (vanishing R) h ∧
    ∀ T U, vanishing R T → vanishing R U → tracePair T U = h (T*U)

theorem vanishing_product {T U : Op (Op X)} (h : vanishing R T) (k : vanishing R U) :
    vanishing R (T*U) := by
  refine ⟨⟨h.1.some.pre U⟩,fun V hv => ?_⟩
  change T (U V) = 0
  rw [k.2 _ hv,map_zero]

theorem trace_forward (ha : AP Hinf) : traceExact R := by
  obtain ⟨h,hh,ht⟩ := grothendieck_trace.1 ha
  refine ⟨_,hh.pull R.p R.s R.shortP R.shortS
    (fun T hT => ⟨hT.1.some.through R.p R.s⟩),?_⟩
  intro T U hT hU
  let a := hT.1.some
  rw [trace_formula a hU.1.some,corner,ht _ ((a.pre U).through R.p R.s)]
  apply tsum_congr
  intro i
  change a.f i (U (a.x i)) = a.f i (U (R.s (R.p (a.x i))))
  have hz := hU.2 _ (R.remainder (a.x i))
  rw [map_sub] at hz
  rw [sub_eq_zero.mp hz]

theorem trace_reverse (he : traceExact R) : AP Hinf := by
  obtain ⟨h,hh,ht⟩ := he
  apply grothendieck_trace.2
  have incl (T : Op Hinf) (hn : Nuclear T) : vanishing R (corner R.s R.p T) := by
    refine ⟨⟨hn.some.through R.s R.p⟩,fun V hv => ?_⟩
    simp [corner,hv]
  refine ⟨_,hh.pull R.s R.p R.shortS R.shortP incl,?_⟩
  intro f x
  by_cases hx : x = 0
  · have hh0 : h 0 = 0 := by
      have hz : vanishing R 0 := by
        have h0 := incl (f.smulRight 0) ⟨Expansion.rank f 0⟩
        have eq : corner R.s R.p (f.smulRight 0) = 0 := by ext; simp [corner]
        rwa [eq] at h0
      simpa using hh.smul 0 0 hz
    rw [hx,map_zero,← hh0]
    congr 1
    ext
    simp [corner]
  letI : Nontrivial Hinf := ⟨x,0,hx⟩
  obtain ⟨y,g,_,_,hy⟩ := norming_pair (X := Hinf)
  let A := (g.comp R.p).smulRight (R.s x)
  let B := (f.comp R.p).smulRight (R.s y)
  have ha : vanishing R A := ⟨⟨Expansion.rank _ _⟩,by intro V hv; simp [A,hv]⟩
  have hb : vanishing R B := ⟨⟨Expansion.rank _ _⟩,by intro V hv; simp [B,hv]⟩
  have eq : corner R.s R.p (f.smulRight x) = A*B := by
    apply ContinuousLinearMap.ext
    intro V
    change R.s (f (R.p V) • x) = A (B V)
    simp [A,B,R.left,hy]
  rw [eq,← ht _ _ ha hb,trace_formula (Expansion.rank _ _) hb.1.some,
      Expansion.rank_value]
  simp [B,R.left,hy]

theorem concrete_trace_criterion : AP Hinf ↔ traceExact R :=
  ⟨trace_forward R,trace_reverse R⟩

theorem concrete_cocycle {T U V : Op (Op X)} (ha : vanishing R T)
    (hb : vanishing R U) (hc : vanishing R V) :
    tracePair (T*U) V = tracePair T (U*V) := trace_balance ha.1 hb.1 hc.1
end Hardy
