import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedPeriodMetric

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


variable (M : MarkedPeriodMatrix k) (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ)

def realProj (x : H) : Fin k → ℂ :=
  Matrix.mulVec (M : Matrix (Fin k) (Fin k) ℂ) (fun i => ↑(x.1 i)) + (fun i => (x.2 i : ℂ))

theorem realProj_eq (hX : X = (periodMatrixParts M).1) (hY : Y.val = (periodMatrixParts M).2)
    (x : H) : realProj M x = complexCoordinate (project X Y x) := by
  funext i
  apply Complex.ext
  · simp [realProj,Matrix.mulVec,dotProduct,complexCoordinate,project,hX,
      periodMatrixParts,matrixCoefficientPart,Complex.re_sum,add_comm]
  · simp [realProj,Matrix.mulVec,dotProduct,complexCoordinate,project,hY,
      periodMatrixParts,matrixCoefficientPart,Complex.im_sum]

theorem realProj_J (hX : X = (periodMatrixParts M).1) (hY : Y.val = (periodMatrixParts M).2)
    (x : H) : realProj M (J X Y x) = Complex.I • realProj M x := by
  rw [realProj_eq M X Y hX hY,realProj_eq M X Y hX hY,project_J]
  funext i
  apply Complex.ext <;> simp [complexCoordinate]


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
