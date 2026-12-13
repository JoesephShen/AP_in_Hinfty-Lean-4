import Hardy.Arc
import Hardy.FourierInput
noncomputable section
namespace Hardy
open scoped ComplexConjugate
variable {t : Vertex → ℝ} {k : ℕ}

theorem piece_regular {f : Sample → ℂ} (h : f ∈ cylinder Set.univ) (k : ℕ) :
    regular (active k) (piece k f) := by
  obtain ⟨r,hr,hb⟩ := h.1
  exact ⟨⟨r,hr,fun x => hb _⟩,(h.2 k).1,fun x y e => (h.2 k).2 x y fun w hw => e w hw.1⟩

namespace FejerBox
variable (B : FejerBox (active k) t)

def cone (strict : Bool) : SF where
  carrier := {f | ∀ a i, i ∈ B.grid a →
    (leading i < 0 → B.c a i (piece k f) = 0) ∧
    (strict = true → 0 ≤ leading i → B.r a i (piece k f) = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro f g h j a i hi
    constructor
    · intro l
      rw [map_add,map_add,(h a i hi).1 l,(j a i hi).1 l,add_zero]
    · intro e l
      rw [map_add,map_add,(h a i hi).2 e l,(j a i hi).2 e l,add_zero]
  smul_mem' := by
    intro b f h a i hi
    constructor
    · intro l
      rw [map_smul,map_smul,(h a i hi).1 l,smul_zero]
    · intro e l
      rw [map_smul,map_smul,(h a i hi).2 e l,smul_zero]

theorem closed : UniformClosed (B.cone false) := by
  intro f h a i hi
  refine ⟨fun hl => ?_,by simp⟩
  apply norm_le_zero_iff.mp
  by_contra! hp
  obtain ⟨g,hg,e⟩ := h _ (half_pos hp)
  have he := B.short a i hi (piece k (f-g)) _ (half_pos hp).le (fun x => (e (sample k x)).le)
  rw [map_sub,map_sub,(hg a i hi).1 hl,sub_zero] at he
  linarith

theorem absent {f : Sample → ℂ} (h : ∀ x : Sample, x.depth = k → f x = 0) :
    f ∈ B.cone true := by
  intro a i hi
  rw [show piece k f = 0 from funext fun _ => h _ rfl]
  simp

theorem support (v : Vertex) : Cylinder.positive t v ≤ B.cone true := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,n,hn,rfl⟩
  by_cases hv : v ∈ active k
  · have hb := piece_regular (Cylinder.mono (Set.subset_univ _) hf) k
    have e : piece k (f * Partition.phase v ^ n) =
        fun x => piece k f x * (x v).val^n := by
      funext x
      change f (sample k x) * Partition.phase v (sample k x)^n = _
      simp [Partition.phase,sample,show v.length ≤ k from hv,piece]
    intro a i hi
    rw [e]
    have hs := B.shift_sign a i hi v hv n hn _ hb
      (fun x y eq => (hf.2 k).2 x y fun w hw => eq w hw.2)
    exact ⟨fun l => by_contra fun h => (not_lt.mpr l.le) (hs.1 h),
      fun _ l => by_contra fun h => (not_lt.mpr l) (hs.2 h)⟩
  · apply B.absent
    intro x hx
    simp [Partition.phase,hx,show ¬ v.length ≤ k from hv,zero_pow hn.ne']

end FejerBox

abbrev Boxes (t : Vertex → ℝ) := ∀ k, FejerBox (active k) t

def coordinates (F : Boxes t) (A : Partition)
    (ha : ∀ v (f : Fin (width v) → ℂ), Measurable (fun z => f (A.arc v z))) :
    Coordinates A t where
  Y := cylinder Set.univ
  bounded _ h := h.1
  closedY := Cylinder.closed _
  prior r := cylinder {i | t i < r}
  thru r := cylinder {i | t i ≤ r}
  pos := Cylinder.positive t
  cone k := (F k).cone
  closed k := (F k).closed
  weak k _ h a i hi := ⟨(h a i hi).1,by simp⟩
  zero k _ _ h := (F k).absent h
  nest r s h := Cylinder.mono (fun {i} hi => lt_of_le_of_lt (show t i ≤ r from hi) h)
  inc r := Cylinder.mono (fun {i} hi => (show t i < r from hi).le)
  inside _ := Cylinder.mono (Set.subset_univ _)
  sub := Cylinder.pos_through t
  support v k := (F k).support v
  mul₁ _ := Cylinder.mul _
  mul₂ _ := Cylinder.mul _
  mul₃ := Cylinder.scale_pos t
  mul₄ := Cylinder.mul_pos t
  mulY := Cylinder.mul _
  phase := Cylinder.phase_pos t
  bar v := Cylinder.bar_mem (le_refl (t v))
  arcs v := Cylinder.arc_mem (le_refl (t v)) A (ha v)
  one _ := Cylinder.one_mem _
  masks _ := Cylinder.mask_mem _
  paste _ := Cylinder.paste
end Hardy
