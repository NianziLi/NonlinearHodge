import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real
abbrev SpaceTime (n : ℕ) := ℝ × Coord n

abbrev StripTangent (n : ℕ) := SpaceTime n × ℝ

/-- Multiplication by a complex scalar in the shift variables, with
the angle coordinate dropped for the time increment. -/
def shiftBy (d : SpaceTime n) (a : ℂ) : SpaceTime n :=
  (a.re*d.1, a • d.2)

def shiftLinear (d : SpaceTime n) : ℂ →L[ℝ] SpaceTime n :=
  (Complex.reCLM.smulRight d.1).prod
    (((ContinuousLinearMap.id ℂ ℂ).smulRight d.2).restrictScalars ℝ)

@[simp] theorem shiftLinear_apply (d : SpaceTime n) (a : ℂ) :
    shiftLinear d a = shiftBy d a := by
  simp [shiftLinear,shiftBy]

@[simp] theorem shiftBy_one (d : SpaceTime n) : shiftBy d 1 = d := by simp [shiftBy]

def axisLinear (D : SpaceTime n →L[ℝ] ℝ) : StripTangent n →L[ℝ] ℂ :=
  let J : StripTangent n →L[ℝ] SpaceTime n :=
    (-(ContinuousLinearMap.snd ℝ _ _)).prod
      (Complex.I • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  (Complex.ofRealCLM.comp (D.comp (ContinuousLinearMap.fst ℝ _ _))) -
    Complex.I • (Complex.ofRealCLM.comp (D.comp J))

@[simp] theorem axisLinear_apply (D : SpaceTime n →L[ℝ] ℝ) (q : StripTangent n) :
    axisLinear D q = (D q.1 : ℂ) - Complex.I * D (-q.2,Complex.I • q.1.2) := by
  simp [axisLinear]

@[simp] theorem axisLinear_re (D : SpaceTime n →L[ℝ] ℝ) (q : StripTangent n) :
    (axisLinear D q).re = D q.1 := by
  simp

theorem axisLinear_complex (D : SpaceTime n →L[ℝ] ℝ) (r s : ℝ) (w : Coord n) :
    axisLinear D ((s,Complex.I • w),r) =
      Complex.I * axisLinear D ((r,w),-s) := by
  rw [axisLinear_apply,axisLinear_apply, neg_neg,smul_smul,Complex.I_mul_I,neg_one_smul]
  change (_ : ℂ) - Complex.I * D (-(r,w)) = _
  rw [map_neg,Complex.ofReal_neg,mul_sub,← mul_assoc,Complex.I_mul_I]
  ring

/-- Two shifted competitors. The single-sided test sets the second
coefficient to zero. -/
def pairedValue (a b : ℝ) (f g : SpaceTime n → ℝ) (x d : SpaceTime n) :=
  a * f (x+d) + b * g (x-d)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
