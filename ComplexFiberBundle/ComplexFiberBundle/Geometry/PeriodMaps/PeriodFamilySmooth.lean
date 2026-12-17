import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFamily
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFiberDifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Smooth and complex coordinates on a marked family of period quotients -/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ} {S E : Type*}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)

section Chart

variable [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (ι : S → E) (hι : IsOpenEmbedding ι) (X : S → FamilyEnd k) (Y : S → (FamilyEnd k)ˣ)
  (hX : Continuous X) (hY : Continuous Y)

/-- A marking chart on the base together with both exponentiated periods. -/
def markedCoordinates : Quotient (Setoid.ker (familyPeriodUnits X Y)) → E × (Z × Z) :=
  Prod.map ι torusCoordinates ∘ familyQuotientHomeomorph X Y hX hY

omit [NormedSpace ℂ E] in
include hι in
theorem markedCoordinates_openEmbedding :
    IsOpenEmbedding (markedCoordinates ι X Y hX hY) :=
  (hι.prodMap torusCoordinates_openEmbedding).comp (familyQuotientHomeomorph X Y hX hY).isOpenEmbedding

private instance familyNonempty [Nonempty S] :
    Nonempty (Quotient (Setoid.ker (familyPeriodUnits X Y))) :=
  ⟨Quotient.mk _ (Classical.choice ‹Nonempty S›, 0)⟩

/-- The total marked lattice quotient has a complex analytic atlas over
every marking whose base coordinates embed as an open subset. -/
theorem markedQuotient_manifold [Nonempty S] :
    letI := (markedCoordinates_openEmbedding ι hι X Y hX hY).singletonChartedSpace
    IsManifold 𝓘(ℂ,E × (Z × Z)) ω (Quotient (Setoid.ker (familyPeriodUnits X Y))) :=
  (markedCoordinates_openEmbedding ι hι X Y hX hY).isManifold_singleton

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem markedCoordinates_mk (s : S) (w : Coordinates R) :
    markedCoordinates ι X Y hX hY (Quotient.mk _ (s,w)) =
      (ι s, quotientChart (familyYlin Y s) (X s).toLinearMap (Quotient.mk _ w)) := rfl

end Chart

section Smooth

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)

/-- At any parameter where the period matrix varies smoothly, both the
forward change to logarithmic periods and its inverse are smooth in base
and fiber jointly. Smoothness of the inverse imaginary period is derived. -/
theorem familyPeriod_smoothAt (z : E × Coordinates R)
    (hX : ContDiffAt ℝ ∞ X z.1) (hY : ContDiffAt ℝ ∞ (fun t => (Y t).val) z.1) :
    ContDiffAt ℝ ∞ (familyPeriod X Y) z ∧ ContDiffAt ℝ ∞ (familyOfPeriod X Y) z := by
  have inv : ContDiffAt ℝ ∞ (fun s => ((Y s)⁻¹).val) z.1 := by
    have hi := (contDiffAt_ringInverse ℝ (Y z.1) (n := ∞)).comp z.1 hY
    simpa only [Function.comp_def, Ring.inverse_unit] using hi
  have base : ContDiffAt ℝ ∞ (Prod.fst : E × Coordinates R → E) z := contDiffAt_fst
  have vert : ContDiffAt ℝ ∞ (Prod.snd : E × Coordinates R → Coordinates R) z := contDiffAt_snd
  have q := contDiffAt_fst.comp z vert
  have p := contDiffAt_snd.comp z vert
  have qx := contDiffAt_fst.comp z q
  have qy := contDiffAt_snd.comp z q
  have px := contDiffAt_fst.comp z p
  have py := contDiffAt_snd.comp z p
  have x := hX.comp z base
  have y := hY.comp z base
  have j := inv.comp z base
  constructor
  · exact base.prodMk (((j.clm_apply qy).prodMk px.neg).prodMk
      ((qx.sub (x.clm_apply (j.clm_apply qy))).prodMk ((x.clm_apply px).sub (y.clm_apply py))))
  · exact base.prodMk (((px.add (x.clm_apply qx)).prodMk (y.clm_apply qx)).prodMk
      (qy.neg.prodMk (j.clm_apply ((x.clm_apply qy).neg.sub py))))

/-- The quotient projection written in the marked chart is smooth on the
actual cotangent representatives, including the dependence on the base. -/
theorem familyProjection_smoothAt (z : E × Coordinates R)
    (hX : ContDiffAt ℝ ∞ X z.1) (hY : ContDiffAt ℝ ∞ (fun t => (Y t).val) z.1) :
    ContDiffAt ℝ ∞ (fun a : E × Coordinates R =>
      (a.1, torusCoordinates (familyPeriodUnits X Y a).2)) z := by
  let P := (complexPeriodCoordinates (k := k)).toContinuousLinearMap
  have hg := (familyPeriod_smoothAt X Y z hX hY).1
  have h := P.contDiff.contDiffAt.comp z (contDiffAt_snd.comp z hg)
  have ex : ContDiff ℝ ∞ periodExp := by
    unfold periodExp
    exact Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have c (T : E × Coordinates R → Z) (hT : ContDiffAt ℝ ∞ T z) :
      ContDiffAt ℝ ∞ (fun a i => periodExp (T a i)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact ex.contDiffAt.comp z ((ContinuousLinearMap.proj i : Z →L[ℝ] ℂ).contDiff.contDiffAt.comp z hT)
  exact contDiffAt_fst.prodMk ((c _ (contDiffAt_fst.comp z h)).prodMk (c _ (contDiffAt_snd.comp z h)))

end Smooth
end NonlinearHodge.PaperGeometry.PeriodCoordinates
