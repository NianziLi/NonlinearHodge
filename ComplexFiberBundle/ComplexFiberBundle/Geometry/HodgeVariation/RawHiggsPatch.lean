import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A submersion coordinate patch with a holomorphic relative form,
before choosing any real tensor or differentiating the parameter. -/
structure Patch (B F E Z : Type*)
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  c : OpenPartialHomeomorph (B × E) (B × F)
  first : ∀ q ∈ c.source, (c q).1 = q.1
  smooth : ContDiffOn ℝ ∞ c c.source
  inverseSmooth : ContDiffOn ℝ ∞ c.symm c.target
  a : B × F → F →L[ℂ] Z
  hol : DifferentiableOn ℂ a c.target

namespace Patch

variable (C : Patch B F E Z)

/-- Pull multiplication by i through the local real diffeomorphism. -/
def I (p : B × E) : B × E →L[ℝ] B × E :=
  (fderiv ℝ C.c.symm (C.c p)).comp
    ((Complex.I • ContinuousLinearMap.id ℝ (B × F)).comp (fderiv ℝ C.c p))

def K (p : B × E) : B →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ B E).comp ((C.I p).comp (ContinuousLinearMap.inl ℝ B E))

def J (p : B × E) : E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ B E).comp ((C.I p).comp (ContinuousLinearMap.inr ℝ B E))

def Φ (p : B × E) : E →L[ℝ] Z :=
  ((C.a (C.c p)).restrictScalars ℝ).comp
    ((ContinuousLinearMap.snd ℝ B F).comp ((fderiv ℝ C.c p).comp
      (ContinuousLinearMap.inr ℝ B E)))

theorem I_apply (p w : B × E) :
    C.I p w = fderiv ℝ C.c.symm (C.c p) (Complex.I • fderiv ℝ C.c p w) := rfl

theorem Φ_apply (p : B × E) (w : E) :
    C.Φ p w = C.a (C.c p) ((fderiv ℝ C.c p (0,w)).2) := rfl

end Patch
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
