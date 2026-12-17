import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability

noncomputable section
open Set LieAlgebra
open scoped ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] (α : X ≃ₜ Y)

/-- Transport the curve atlas by the marking, keeping all coordinate domains. -/
def pullCurve (j : CurveAtlas Y κ) : CurveAtlas X κ where
  e k := α.transOpenPartialHomeomorph (j.e k)
  cover x := j.cover (α x)
  compatible i k x hi hk := by
    change DifferentiableAt ℂ (fun z => j.e k (α (α.symm ((j.e i).symm z)))) (j.e i (α x))
    simp only [α.apply_symm_apply]
    exact j.compatible i k (α x) hi hk

theorem pullCurve_marked (j : CurveAtlas Y κ) :
    (pullCurve α j).e = OrbitDefect.markedCurveCharts α j.e :=
  funext fun k => α.transOpenPartialHomeomorph_eq_trans (j.e k)

theorem pullCurve_source (j : CurveAtlas Y κ) (i : κ) :
    ((pullCurve α j).e i).source = α ⁻¹' (j.e i).source := rfl

theorem pullCurve_target (j : CurveAtlas Y κ) (i : κ) :
    ((pullCurve α j).e i).target = (j.e i).target := rfl

theorem pullCurve_apply (j : CurveAtlas Y κ) (i : κ) (x : X) :
    (pullCurve α j).e i x = j.e i (α x) := rfl

theorem pullCurve_symm (j : CurveAtlas Y κ) (i : κ) (z : ℂ) :
    ((pullCurve α j).e i).symm z = α.symm ((j.e i).symm z) := rfl

theorem pullCurve_jac (j : CurveAtlas Y κ) (i k : κ) (x : X) :
    (pullCurve α j).jac i k x = j.jac i k (α x) := by
  simp only [CurveAtlas.jac,pullCurve_apply,pullCurve_symm,α.apply_symm_apply]

variable {j : CurveAtlas Y κ} {L : Type*} [LieRing L] [LieAlgebra ℂ L]

def pullAdjoint (J : AdjointFrames j L) : AdjointFrames (pullCurve α j) L where
  g i k x := J.g i k (α x)
  unitLaw i x := J.unitLaw i (α x)
  cocycle i k m x := J.cocycle i k m (α x)
  bracket i k x := J.bracket i k (α x)
  hol i k x hi hk v := by
    simp only [pullCurve_symm,α.apply_symm_apply,pullCurve_apply]
    exact J.hol i k (α x) hi hk v

variable {J : AdjointFrames j L}

def pullField (Φ : HiggsField J) : HiggsField (pullAdjoint α J) where
  a := Φ.a
  off := Φ.off
  hol := Φ.hol
  glue i k x hi hk := by
    rw [pullCurve_jac]
    exact Φ.glue i k (α x) hi hk

def pullReduction (R : CompactReduction J) : CompactReduction (pullAdjoint α J) where
  pair := R.pair
  symmetric := R.symmetric
  adInvariant := R.adInvariant
  cartan := R.cartan
  square := R.square
  cartanLie := R.cartanLie
  cartanReal := R.cartanReal
  positive := R.positive
  frame := R.frame
  frameSmooth := R.frameSmooth
  inverseSmooth := R.inverseSmooth
  frameLie := R.frameLie
  framePair := R.framePair
  transitionPair i k x := R.transitionPair i k (α x)
  compactTransition i k x := R.compactTransition i k (α x)

def pullHiggs (P : HiggsData J) : HiggsData (pullAdjoint α J) where
  H := pullField α P.H
  reduction := pullReduction α P.reduction

def pullJet (D : PrincipalJet J) : PrincipalJet (pullAdjoint α J) where
  delta i k x := D.delta i k (α x)
  derivative i k x hi hk v l := by
    simp only [pullAdjoint,pullCurve_symm,α.apply_symm_apply,pullCurve_apply]
    exact D.derivative i k (α x) hi hk v l

variable [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

/-- The marked Chern connection has the same local coefficients. -/
def pullConnection (C : HitchinConnection P D) :
    HitchinConnection (pullHiggs α P) (pullJet α D) where
  killing := C.killing
  A := C.A
  off := C.off
  smooth := C.smooth
  glue i k x hi hk := by
    rw [pullCurve_jac]
    exact C.glue i k (α x) hi hk
  metric := C.metric
  holomorphic := C.holomorphic
  curvature := C.curvature

theorem pullConnection_coordinates (C : HitchinConnection P D) :
    (pullConnection α C).A = C.A ∧ (pullHiggs α P).H.a = P.H.a ∧
    (pullHiggs α P).dag = P.dag ∧
    (∀ i k x, (pullAdjoint α J).g i k x = J.g i k (α x)) ∧
    (∀ i k x, (pullJet α D).delta i k x = D.delta i k (α x)) :=
  ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
