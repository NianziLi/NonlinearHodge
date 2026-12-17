import ComplexFiberBundle.Geometry.HodgeVariation.GraphDolbeaultCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.GraphPeriodHorizontal
import ComplexFiberBundle.Geometry.HodgeVariation.FrameTwist

noncomputable section
open Filter Topology
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts

namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k

variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ) (X' : FamilyEnd k) (Y' : (FamilyEnd k)ˣ)
    (T : ((Fin k → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)))

/-- Complexification of the constant real marking on logarithms. -/
def logFrame : Two k ≃ₗ[ℝ] Two k :=
  complexCotangentEquiv.symm.trans ((logs T).trans complexCotangentEquiv)

/-- The induced frame on Dolbeault coordinates. -/
def dolFrame : Two k ≃ₗ[ℝ] Two k :=
  complexCotangentEquiv.symm.trans ((frame X Y X' Y' T).trans complexCotangentEquiv)

theorem logFrame_apply (z : Two k) :
    complexCotangentEquiv.symm (logFrame T z) =
      join (T (re (complexCotangentEquiv.symm z))) (T (im (complexCotangentEquiv.symm z))) :=
  LinearEquiv.symm_apply_apply _ _

theorem dolFrame_apply (z : Two k) :
    complexCotangentEquiv.symm (dolFrame X Y X' Y' T z) =
      frame X Y X' Y' T (complexCotangentEquiv.symm z) :=
  LinearEquiv.symm_apply_apply _ _

theorem coordinates_I (v : C) :
    complexCotangentEquiv (B v) = Complex.I • complexCotangentEquiv v := by
  apply Prod.ext <;> funext i <;> apply Complex.ext <;> simp [complexCotangentEquiv,
    complexPeriodCoordinates,complexCoordinate] <;> rfl

theorem transport_complex (F : C ≃ₗ[ℝ] C) (hf : ∀ v, F (B v) = B (F v))
    (a : ℂ) (z : Two k) :
    let f := complexCotangentEquiv.symm.trans (F.trans complexCotangentEquiv)
    f (a • z) = a • f z := by
  intro f
  have hi : f (Complex.I • z) = Complex.I • f z := by
    obtain ⟨v,rfl⟩ := complexCotangentEquiv.surjective z
    simp only [f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← coordinates_I,hf]
  have h (w : Two k) : a • w = a.re • w + a.im • (Complex.I • w) := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [h,map_add,map_smul,map_smul,hi,← h]

theorem logFrame_smul (a : ℂ) (z : Two k) : logFrame T (a • z) = a • logFrame T z :=
  transport_complex (logs T) (logs_B T) a z

theorem dolFrame_smul (h : ∀ w, T (J X Y w) = J X' Y' (T w)) (a : ℂ) (z : Two k) :
    dolFrame X Y X' Y' T (a • z) = a • dolFrame X Y X' Y' T z :=
  transport_complex _ (frame_B X Y X' Y' T h) a z

theorem logToDol_coord (M : MarkedPeriodMatrix k)
    (hy : (periodMatrixParts M).2 = Y.val) (z : Two k) :
    complexCotangentEquiv.symm (logToDol M z) =
      (logCoord (periodMatrixParts M).1 Y).symm (complexCotangentEquiv.symm z) := by
  rw [logToDol,LinearEquiv.symm_apply_apply,horizontalCoordinates,hy,Ring.inverse_unit]
  rfl

theorem logToDol_change (M M' : MarkedPeriodMatrix k)
    (hy : (periodMatrixParts M).2 = Y.val) (hy' : (periodMatrixParts M').2 = Y'.val)
    (z : Two k) :
    dolFrame (periodMatrixParts M).1 Y (periodMatrixParts M').1 Y' T (logToDol M z) =
      logToDol M' (logFrame T z) := by
  apply complexCotangentEquiv.symm.injective
  rw [dolFrame_apply,logToDol_coord Y M hy,logToDol_coord Y' M' hy',logFrame_apply,
    frame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
