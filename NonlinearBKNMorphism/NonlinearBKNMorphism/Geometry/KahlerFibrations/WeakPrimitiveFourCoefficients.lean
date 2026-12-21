import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveAtlasApproximation

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

/-- The inverse of the matrix with entries ω(Eⱼ,Eᵢ). The first
index labels the vector component, the second the covector component. -/
def poisson (A : Bilinear n) (i j : Idx n) : ℝ :=
  delta i (ContinuousLinearMap.inverse A (delta j))

def fourCoeff (A : Bilinear n) (i j k l : Idx n) : ℝ :=
  poisson A i j * poisson A k l - poisson A i k * poisson A j l +
    poisson A i l * poisson A j k

def weightedFour (A : Bilinear n) (i j k l : Idx n) : ℝ :=
  symplecticDensity A * fourCoeff A i j k l

def pairFour (A S T : Bilinear n) : ℝ :=
  (4 : ℝ)⁻¹ * ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n, ∑ l : Idx n,
    fourCoeff A i j k l * S (realFrame n i) (realFrame n j) * T (realFrame n k) (realFrame n l)

def frameNormSq (e : Fin n → Coord n) (T : Bilinear n) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : Idx n, ∑ j : Idx n, (T (basisVector e i) (basisVector e j)) ^ 2

def frameMinusSq (e : Fin n → Coord n) (T : Bilinear n) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : Idx n, ∑ j : Idx n,
    ((2 : ℝ)⁻¹ * (T (basisVector e i) (basisVector e j) -
      T (Complex.I • basisVector e i) (Complex.I • basisVector e j))) ^ 2

theorem poisson_contraction (A : Bilinear n) (i j : Idx n) :
    poisson A i j = 2 * contractionCoeff A (j,i) := by
  unfold poisson contractionCoeff
  ring

theorem poisson_smooth {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) (i j : Idx n) {x : Coord n} (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun z => poisson (om c z) i j) x := by
  simp_rw [poisson_contraction]
  exact contDiffAt_const.mul (contractionCoeff_smooth ho c (j,i) hx)

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
