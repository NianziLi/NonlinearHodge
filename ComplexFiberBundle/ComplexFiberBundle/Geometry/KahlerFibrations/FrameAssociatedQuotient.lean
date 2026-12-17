import ComplexFiberBundle.Geometry.KahlerFibrations.FrameBundleTopology

noncomputable section
open Set Topology

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FrameAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X Y G : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] {ρ : G →* (Y ≃ₜ Y)} {f : X → S} (A : FrameAtlas ρ f)

/-- The diagonal right action on frames and model points. -/
def diagonal (w : A.Frame × Y) (g : G) : A.Frame × Y :=
  (A.act w.1 g,ρ g⁻¹ w.2)

theorem diagonal_one (w : A.Frame × Y) : A.diagonal w 1 = w := by
  rw [diagonal,A.act_one,inv_one,map_one,Homeomorph.one_apply]

theorem diagonal_mul (w : A.Frame × Y) (g k : G) :
    A.diagonal w (g*k) = A.diagonal (A.diagonal w g) k := by
  simp only [diagonal,A.act_mul,mul_inv_rev,map_mul,Homeomorph.mul_apply]

def Orbit (w u : A.Frame × Y) : Prop := ∃ g, A.diagonal w g = u

/-- The only ambiguity in evaluating a frame is the diagonal action. -/
theorem orbit_iff (w u : A.Frame × Y) : A.Orbit w u ↔ A.ev w = A.ev u := by
  constructor
  · rintro ⟨g,rfl⟩
    change w.1.val.2 w.2 = (A.act w.1 g).val.2 (ρ g⁻¹ w.2)
    rw [A.act_apply,← Homeomorph.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Homeomorph.one_apply]
  · intro he
    have hp : A.proj w.1 = A.proj u.1 :=
      (A.ev_over w.1 w.2).symm.trans ((congrArg f he).trans (A.ev_over u.1 u.2))
    obtain ⟨g,hg⟩ := A.transitive w.1 u.1 hp
    refine ⟨g,Prod.ext hg ?_⟩
    apply A.inj u.1
    change u.1.val.2 (ρ g⁻¹ w.2) = u.1.val.2 u.2
    conv_lhs => rw [← hg,A.act_apply,← Homeomorph.mul_apply,← map_mul,
      mul_inv_cancel,map_one,Homeomorph.one_apply]
    exact he

theorem orbit_equivalence : Equivalence A.Orbit := by
  exact ⟨fun w => (A.orbit_iff w w).mpr rfl,
    fun h => (A.orbit_iff _ _).mpr ((A.orbit_iff _ _).mp h).symm,
    fun h k => (A.orbit_iff _ _).mpr
      (((A.orbit_iff _ _).mp h).trans ((A.orbit_iff _ _).mp k))⟩

/-- Orbit space with the quotient topology of the actual product. -/
abbrev Associated := Quot A.Orbit

def classOf : A.Frame × Y → A.Associated := Quot.mk A.Orbit

theorem quotient_map : IsQuotientMap A.classOf := isQuotientMap_quot_mk

theorem classOf_diagonal (w : A.Frame × Y) (g : G) :
    A.classOf (A.diagonal w g) = A.classOf w :=
  (Quot.sound (r := A.Orbit) ⟨g,rfl⟩).symm

def associatedProj : A.Associated → S :=
  Quot.lift (fun w : A.Frame × Y => A.proj w.1) (by
    rintro w _ ⟨g,rfl⟩
    rfl)

theorem associatedProj_apply (w : A.Frame × Y) :
    A.associatedProj (A.classOf w) = A.proj w.1 := rfl

theorem continuous_associatedProj : Continuous A.associatedProj := by
  apply A.quotient_map.continuous_iff.mpr
  exact (continuous_subtype_val.comp continuous_fst).fst

def evalQuotient : A.Associated → X :=
  Quot.lift A.ev (fun w u h => (A.orbit_iff w u).mp h)

theorem classOf_iff (w u : A.Frame × Y) :
    A.classOf w = A.classOf u ↔ A.Orbit w u :=
  ⟨fun h => (A.orbit_iff w u).mpr (congrArg A.evalQuotient h),fun h => Quot.sound h⟩

theorem eval_section (i : S) (s : A.U i) (y : Y) :
    A.evalQuotient (A.classOf (A.sec i s,y)) = A.j i s.val y := A.sec_apply i s y

theorem eval_bijective : Function.Bijective A.evalQuotient := by
  constructor
  · intro u v
    refine Quot.inductionOn u fun w => Quot.inductionOn v fun z => ?_
    intro h
    exact Quot.sound ((A.orbit_iff w z).mpr h)
  · intro x
    let s : A.U (f x) := ⟨f x,A.hcover (f x)⟩
    exact ⟨A.classOf (A.sec (f x) s,A.r (f x) x),
      (A.eval_section (f x) s _).trans (A.hi _ x (A.hcover _))⟩

def evalEquiv : A.Associated ≃ X := Equiv.ofBijective A.evalQuotient A.eval_bijective

theorem evalEquiv_inverse_on (i : S) (x : X) (hx : f x ∈ A.U i) :
    A.evalEquiv.symm x = A.classOf (A.sec i ⟨f x,hx⟩,A.r i x) := by
  apply A.evalEquiv.injective
  rw [A.evalEquiv.apply_symm_apply]
  exact ((A.eval_section i ⟨f x,hx⟩ _).trans (A.hi i x hx)).symm

theorem continuous_eval_inverse : Continuous A.evalEquiv.symm := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := f x
  let W := f ⁻¹' A.U i
  let t : W := ⟨x,A.hcover i⟩
  have hW : IsOpen W := (A.hU i).preimage A.hf
  let b : W → A.U i := fun z => ⟨f z.val,z.property⟩
  have hb : Continuous b :=
    (A.hf.comp continuous_subtype_val).subtype_mk (fun z => z.property)
  have hj : Continuous (fun z : W => A.sec i (b z)) := (A.continuous_sec i).comp hb
  have hr : Continuous (fun z : W => A.r i z.val) := (A.hr i).domRestrict
  have he : Continuous (A.evalEquiv.symm ∘ (Subtype.val : W → X)) := by
    apply (A.quotient_map.continuous.comp (hj.prodMk hr)).congr
    intro z
    exact (A.evalEquiv_inverse_on i z.val z.property).symm
  exact (hW.isOpenEmbedding_subtypeVal.continuousAt_iff (x := t)).mp he.continuousAt

variable [LocallyCompactSpace Y]

/-- Evaluation identifies the associated quotient with X over S. On
each chart the inverse is represented by the local frame and the
given fiber coordinate. -/
def evalHomeo : A.Associated ≃ₜ X where
  toEquiv := A.evalEquiv
  continuous_toFun := continuous_quot_lift _ A.continuous_ev
  continuous_invFun := A.continuous_eval_inverse

theorem evalHomeo_apply (w : A.Frame × Y) :
    A.evalHomeo (A.classOf w) = A.ev w := rfl

theorem evalHomeo_over (u : A.Associated) : f (A.evalHomeo u) = A.associatedProj u := by
  exact Quot.inductionOn u fun w => A.ev_over w.1 w.2

theorem evalHomeo_symm_on (i : S) (x : X) (hx : f x ∈ A.U i) :
    A.evalHomeo.symm x = A.classOf (A.sec i ⟨f x,hx⟩,A.r i x) :=
  A.evalEquiv_inverse_on i x hx

/-- In the frame given by the local section, the spatial chart
recovers exactly the original fiber coordinate. -/
def productChart (i : S) :
    {u : A.Associated // A.associatedProj u ∈ A.U i} ≃ₜ (↥(A.U i) × Y) where
  toFun u := (⟨A.associatedProj u.val,u.property⟩,A.r i (A.evalHomeo u.val))
  invFun w := ⟨A.classOf (A.sec i w.1,w.2),w.1.property⟩
  left_inv u := by
    apply Subtype.ext
    apply A.evalHomeo.injective
    have hm : f (A.evalHomeo u.val) ∈ A.U i := by rw [A.evalHomeo_over]; exact u.property
    change A.evalQuotient (A.classOf (A.sec i ⟨A.associatedProj u.val,u.property⟩,
      A.r i (A.evalHomeo u.val))) = A.evalHomeo u.val
    rw [A.eval_section]
    change A.j i (A.associatedProj u.val) _ = _
    rw [← A.evalHomeo_over u.val]
    exact A.hi i (A.evalHomeo u.val) hm
  right_inv w := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · change A.r i (A.evalQuotient (A.classOf (A.sec i w.1,w.2))) = w.2
      rw [A.eval_section,A.hl i _ w.1.property]
  continuous_toFun := by
    have hc := A.continuous_associatedProj.comp
      (continuous_subtype_val (p := fun u => A.associatedProj u ∈ A.U i))
    have hr := (A.hr i).comp_continuous
      (A.evalHomeo.continuous.comp
        (continuous_subtype_val (p := fun u => A.associatedProj u ∈ A.U i))) (by
          intro u
          change f (A.evalHomeo u.val) ∈ A.U i
          rw [A.evalHomeo_over]
          exact u.property)
    exact (hc.subtype_mk (fun u => u.property)).prodMk hr
  continuous_invFun := by
    exact (A.quotient_map.continuous.comp
      (((A.continuous_sec i).comp continuous_fst).prodMk continuous_snd)).subtype_mk
      (fun w => w.1.property)

theorem productChart_fst (i : S)
    (u : {u : A.Associated // A.associatedProj u ∈ A.U i}) :
    (A.productChart i u).1.val = A.associatedProj u.val := rfl

theorem productChart_snd (i : S)
    (u : {u : A.Associated // A.associatedProj u ∈ A.U i}) :
    (A.productChart i u).2 = A.r i (A.evalHomeo u.val) := rfl

theorem productChart_symm (i : S) (w : ↥(A.U i) × Y) :
    ((A.productChart i).symm w).val = A.classOf (A.sec i w.1,w.2) := rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FrameAtlas
end
