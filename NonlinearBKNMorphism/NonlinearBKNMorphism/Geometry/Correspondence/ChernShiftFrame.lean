import NonlinearBKNMorphism.Geometry.Correspondence.ChernShiftCoefficient

/-!
# Reconstruction in the unitary frames of the first paper

The data for the unshifted Dolbeault operator record the two components
of the total connection separately. Uniqueness of the conjugate gives
the Chern identity. The isometry on vertical tangent spaces then gives
the identity of lifts on the total space.
-/


noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson
open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift

universe u

variable {X S Y : ComplexManifold.{u}} {f : X.carrier → S.carrier}
  {H C : ComplexFamily X S} {J : Family X X} {θ : Family X S}
  {g : Tensor2 X} {A : OrdinaryContext X S f} {P Q : BundleOneForm A}

/-- The Chern partial of the original Dolbeault operator is represented by c.
The shifted partial is constrained only by the real form of the same atlas. -/
def ChernFrame (A : OrdinaryContext X S f)
    (H C : ComplexFamily X S) (J : Family X X) (θ : Family X S)
    (P Q : BundleOneForm A) (a : FiberChart X S A.Y f) : Prop :=
  ∃ (b c t tc : FieldForm S A.Y) (r j : ModelForm S A.K.model),
    AdaptedOn S A.Y A.K a.base (-Complex.I) b c r j ∧
    AdaptedOn S A.Y A.K a.base Complex.I t tc (P.coeff a) (Q.coeff a) ∧
    ∀ s ∈ a.base, ∀ v,
      frame01 a (linearLiftB X S H J) s v = b s v ∧
      frameValue a θ s v = t s v ∧
      frame10 a (asFamily X S H) s v = c s v + t s v ∧
      frame01 a (asFamily X S H) s v = b s v - tc s v ∧
      frame01 a (asFamily X S C) s v = b s v - tc s v ∧
      Conjugates A.K (b s v - tc s v) (frame10 a (asFamily X S C) s v)

theorem value_split (a : FiberChart X S Y f) (R : Family X S) (s : S.carrier)
    (v : S.model) :
    frameValue a R s v = frame10 a R s v + frame01 a R s v := by
  funext y
  simp only [Pi.add_apply,frame10,frame01,part10,part01,← smul_add]
  rw [show ∀ x y : Y.model, (x - y) + (x + y) = x + x from by intros; abel,
    ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul]

private theorem lift_value (a : FiberChart X S Y f) (s : S.carrier)
    (v : S.model) (eq : ∀ y, H (a.assemble s y) v =
      C (a.assemble s y) v + (2 : ℂ) • θ (a.assemble s y) v) :
    frameValue a (asFamily X S H) s v =
      frameValue a (asFamily X S C) s v + (frameValue a θ s v + frameValue a θ s v) := by
  funext y
  simp only [frameValue,Pi.add_apply,asFamily,eq,two_smul,dSmooth,realDerivative,map_add]

private theorem lift_eq (hH : FlatHolomorphic X S f H)
    (hθ : HolomorphicHiggs X S f J θ) (hg : FiberMetric X S f H g)
    (hC : SymplecticLift X S f g C) {a : FiberChart X S Y f} {h : Tensor2 Y}
    (hh : ModelKahler Y h) (ha : UnitaryChart X S Y f g h a)
    (s : S.carrier) (hs : s ∈ a.base) (v : S.model)
    (eq : frameValue a (asFamily X S H) s v =
      frameValue a (asFamily X S C) s v + (frameValue a θ s v + frameValue a θ s v))
    (y : Y.carrier) :
    H (a.assemble s y) v = C (a.assemble s y) v + (2 : ℂ) • θ (a.assemble s y) v := by
  let x := a.assemble s y
  let R := H x v - (C x v + (θ x v + θ x v))
  have hr : Vertical X S f x R := by
    have hl : dHol X S f x (H x v) = v := hH.lift.2.2 x v
    have hc : dHol X S f x (C x v) = v := hC.1.2.2 x v
    have ht : dHol X S f x (θ x v) = 0 := hθ.vertical x v
    simp only [Vertical,R,map_sub,map_add,hl,hc,ht,add_zero,sub_self]
  have he : dSmooth X Y a.fiberCoord x R = 0 := by
    simp only [dSmooth,realDerivative,R,map_sub,map_add]
    exact sub_eq_zero.mpr (congrFun eq y)
  have hu := (ha x (by rw [show f x = s from (a.rightInv s hs y).1]; exact hs)).2 R R hr hr
  rw [he] at hu
  have hz : h (a.fiberCoord x) 0 0 = 0 := by
    have he := hh.1.2.2.1 (a.fiberCoord x) 0 0 0
    simpa only [add_zero,left_eq_add] using he
  have heq : R = 0 := by
    by_contra hne
    exact (hg.2.2 x R hr hne).ne (hz.symm.trans hu)
  rw [two_smul]
  exact sub_eq_zero.mp heq


theorem frame_equations_iff (hH : FlatHolomorphic X S f H)
    (hθ : HolomorphicHiggs X S f J θ) (hg : FiberMetric X S f H g)
    (hC : SymplecticLift X S f g C) {a : FiberChart X S A.Y f} {h : Tensor2 A.Y}
    (hh : ModelKahler A.Y h) (ha : UnitaryChart X S A.Y f g h a) :
    OrdinaryFrameEquations X S f A H C J θ P Q a ↔ ChernFrame A H C J θ P Q a := by
  constructor
  · rintro ⟨b,c,t,tc,r,j,hb,ht,he⟩
    refine ⟨b+tc,c+t,t,tc,r+_,j-_,adapted_unshift hb ht,ht,?_⟩
    intro s hs v
    obtain ⟨hl,hc,hu,hv,hr⟩ := he s hs v
    simp only [Pi.add_apply,add_sub_cancel_right]
    refine ⟨?_,hv,?_,hl,hc,?_⟩
    · funext y
      exact ((ordinaryReconstruction_iff _ _ _ _ _ _).mp (hr y)).1
    · have heq := lift_value (H := H) (C := C) (θ := θ) a s v fun y => (hr y).2.2
      rw [value_split a (asFamily X S H),value_split a (asFamily X S C),hl,hc,hu,hv] at heq
      exact add_right_cancel (heq.trans (by abel))
    · rw [hu]
      exact hb.conjugates s hs v
  · rintro ⟨b,c,t,tc,r,j,hb,ht,he⟩
    refine ⟨b-tc,c-t,t,tc,r-_,j+_,adapted_shift hb ht,ht,?_⟩
    intro s hs v
    obtain ⟨hb',ht',hh',hl,hc,hu⟩ := he s hs v
    have hcs := chern_shift (hb.conjugates s hs v) (ht.conjugates s hs v) hu
    refine ⟨hl,hc,hcs,ht',?_⟩
    have heq : frameValue a (asFamily X S H) s v =
        frameValue a (asFamily X S C) s v + (frameValue a θ s v + frameValue a θ s v) := by
      rw [value_split a (asFamily X S H),value_split a (asFamily X S C),hh',hl,hcs,hc,ht']
      abel
    intro y
    have hrev := lift_eq hH hθ hg hC hh ha s hs v heq y
    have hbar : (b - tc) s v y =
        frame01 a (linearLiftB X S H J) s v y + -tc s v y := by
      rw [hb']
      exact sub_eq_add_neg _ _
    exact ⟨(ordinaryEquations_iff _ _ _ _ _ _).mpr ⟨hbar,hrev⟩,hbar,hrev⟩


end NonlinearBKNMorphism.HarmonicMetric.ChernShift
