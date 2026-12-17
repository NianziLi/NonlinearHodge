import ComplexFiberBundle.Geometry.HodgeVariation.GraphSingularPeriods

/-! Real period logarithms and the cotangent coordinates. The integral
translations move only the abelian coordinate. -/

noncomputable section

open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts

namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}

def logToDol (M : MarkedPeriodMatrix k) (v : Two k) : Two k :=
  complexCotangentEquiv
    (horizontalCoordinates (periodMatrixParts M).1 (periodMatrixParts M).2
      (complexCotangentEquiv.symm v))

theorem logToDol_bijective (M : MarkedPeriodMatrix k)
    (hM : IsUnit (periodMatrixParts M).2) : Function.Bijective (logToDol M) := by
  let X := (periodMatrixParts M).1.toLinearMap
  let Y := (ContinuousLinearEquiv.ofUnit hM.unit).toLinearEquiv
  let c := complexCotangentEquiv (k:=k)
  have e : logToDol M = c ∘ ofPeriod Y X ∘ c.symm := by
    funext v
    exact congrArg c (horizontalCoordinates_eq_ofPeriod (periodMatrixParts M).1 hM.unit (c.symm v))
  rw [e]
  have h : Function.Bijective (ofPeriod Y X) :=
    ⟨Function.LeftInverse.injective (period_ofPeriod Y X),
      Function.RightInverse.surjective (ofPeriod_period Y X)⟩
  exact c.bijective.comp (h.comp c.symm.bijective)

theorem logToDol_sub (M : MarkedPeriodMatrix k) (v w : Two k) :
    logToDol M (v-w) = logToDol M v - logToDol M w := by
  unfold logToDol
  rw [← map_sub,map_sub complexCotangentEquiv.symm]
  congr 1
  simp only [horizontalCoordinates,Prod.fst_sub,Prod.snd_sub,map_sub,map_neg,Prod.mk_sub_mk]
  congr 2 <;> abel

abbrev IntPair (k : ℕ) := (Fin k → ℤ) × (Fin k → ℤ)

def intCoords (n : IntPair k) : Two k := ((fun i => (n.1 i : ℂ)),fun i => (n.2 i : ℂ))

def dolTranslation (M : MarkedPeriodMatrix k) (n : IntPair k) : Two k :=
  (proj M (intCoords n),0)

theorem logToDol_lattice (M : MarkedPeriodMatrix k) (n : IntPair k) :
    logToDol M (intCoords n) = dolTranslation M n := by
  let x : Fin k → ℝ := fun i => ↑(n.1 i)
  let y : Fin k → ℝ := fun i => ↑(n.2 i)
  have e : complexCotangentEquiv.symm (intCoords n) = ((x,0),(y,0)) := by
    change (fromComplex _,fromComplex _) = _
    simp [fromComplex,intCoords,x,y]
    rfl
  rw [logToDol,e]
  apply Prod.ext
  · funext i
    change complexCoordinate (y + (periodMatrixParts M).1 x,(periodMatrixParts M).2 x) i =
      (Matrix.mulVec M (fun j => (n.1 j : ℂ)) + (fun j => (n.2 j : ℂ))) i
    apply Complex.ext <;>
      simp [Matrix.mulVec,dotProduct,complexCoordinate,x,y,periodMatrixParts,
        matrixCoefficientPart,Complex.re_sum,Complex.im_sum,add_comm]
  · change complexCoordinate (-0,Ring.inverse (periodMatrixParts M).2
      (-((periodMatrixParts M).1 0) - 0)) = 0
    funext i
    simp [complexCoordinate]
    rfl

def dolSetoid (M : MarkedPeriodMatrix k) : Setoid (Two k) where
  r v w := ∃ n, v - w = dolTranslation M n
  iseqv := by
    have zero : dolTranslation M 0 = 0 := by
      have e : intCoords (0 : IntPair k) = 0 := by ext <;> simp [intCoords]
      rw [dolTranslation,e,proj]
      simp
    have sub (a b : IntPair k) : dolTranslation M (a-b) = dolTranslation M a - dolTranslation M b := by
      have e : intCoords (a-b) = intCoords a - intCoords b := by ext <;> simp [intCoords]
      simp only [dolTranslation,e,proj,map_sub,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,sub_zero]
      congr 1
      abel
    constructor
    · exact fun x => ⟨0,(sub_self x).trans zero.symm⟩
    · rintro x y ⟨a,ha⟩
      exact ⟨0-a,by rw [sub,zero,← ha];abel⟩
    · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a-(0-b),by rw [sub,sub,zero,← ha,← hb];abel⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
