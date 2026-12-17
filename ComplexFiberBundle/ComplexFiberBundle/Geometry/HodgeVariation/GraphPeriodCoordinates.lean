import ComplexFiberBundle.Geometry.PeriodMaps.RankOneHiggsQuotient
import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedHodgeFibers

/-!
Direct period coordinates for a real variation of weight one. The
normalized projection is (u,v) ↦ Πu + v. No symmetry of Π is used.
The scale i/2 on the first component of the kernel uses precisely the
normalization of the momentum in the explicit rank-one twist formulas.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Matrix
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}

abbrev Two (k : ℕ) := D k × D k
def scale : ℂ := Complex.I / 2

theorem scale_ne : scale ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)

def mat (M : MarkedPeriodMatrix k) : D k →L[ℂ] D k :=
  (Matrix.mulVecLin M).toContinuousLinearMap

theorem mat_apply (M : MarkedPeriodMatrix k) (v : D k) :
    mat M v = Matrix.mulVec M v := rfl

def proj (M : MarkedPeriodMatrix k) (v : Two k) : D k :=
  mat M v.1 + v.2

def incl (M : MarkedPeriodMatrix k) (p : D k) : Two k :=
  (scale • p,-(scale • mat M p))

def numer (M : MarkedPeriodMatrix k) (t : ℂ) (z : Two k) : Two k :=
  (0,t • z.1) - incl M z.2

def split (a : Two k) (q : D k) : Two k :=
  (q,-(scale⁻¹ • a.1))

theorem proj_numer (M : MarkedPeriodMatrix k) (t : ℂ) (z : Two k) :
    proj M (numer M t z) = t • z.1 := by
  simp [proj,numer,incl,sub_eq_add_neg,add_comm]

theorem split_numer (M : MarkedPeriodMatrix k) (t : ℂ) (z : Two k) :
    split (numer M t z) z.1 = z := by
  simp [split,numer,incl,inv_smul_smul₀ scale_ne]

theorem numer_split (M : MarkedPeriodMatrix k) (t : ℂ) (a : Two k) (q : D k)
    (ha : proj M a = t • q) : numer M t (split a q) = a := by
  simp [numer,incl,split,smul_inv_smul₀ scale_ne,← ha,proj]

def logFlat (M : MarkedPeriodMatrix k) (t : ℂ) (z : Two k) : Two k :=
  (-(t⁻¹ • scale • z.2),z.1 + t⁻¹ • scale • mat M z.2)

theorem logFlat_numer (M : MarkedPeriodMatrix k) {t : ℂ} (ht : t ≠ 0) (z : Two k) :
    logFlat M t z = t⁻¹ • numer M t z := by
  simp [logFlat,numer,incl,inv_smul_smul₀ ht,sub_eq_add_neg]

theorem logFlat_injective (M : MarkedPeriodMatrix k) {t : ℂ} (ht : t ≠ 0) :
    Function.Injective (logFlat M t) := by
  intro z w h
  rw [logFlat_numer _ ht,logFlat_numer _ ht] at h
  have he := congrArg (t • ·) h
  simp only [smul_inv_smul₀ ht] at he
  have hp := congrArg (proj M) he
  rw [proj_numer,proj_numer] at hp
  have hq := congrArg (t⁻¹ • ·) hp
  simp only [inv_smul_smul₀ ht] at hq
  exact (split_numer M t z).symm.trans
    ((congrArg₂ split he hq).trans (split_numer M t w))

def matrixAction (p : D k) : MarkedPeriodMatrix k →L[ℂ] D k :=
  let a (i : Fin k) : MarkedPeriodMatrix k →L[ℂ] D k := ContinuousLinearMap.proj i
  let b (j : Fin k) : D k →L[ℂ] ℂ := ContinuousLinearMap.proj j
  ContinuousLinearMap.pi fun i => ∑ j, (p j) • (b j).comp (a i)

theorem matrixAction_apply (p : D k) (M : MarkedPeriodMatrix k) :
    matrixAction p M = mat M p := by
  funext i
  simp [matrixAction,mat_apply,Matrix.mulVec,dotProduct,mul_comm]

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
