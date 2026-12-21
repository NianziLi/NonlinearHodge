import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitContraction
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarEnergy

/-!
# The Dolbeault obstruction of a projective orbit field

The contracted real curvature need not be closed. Its (0,1) component
always admits a local complex potential. In a nonvanishing linear frame
the potential is minus i times the Chern connection evaluated on the
orbit field. The remaining term in its derivative is complex-linear.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

open Vanishing.Scalar

variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}
    {ρ : L.Y.carrier → ℝ} {Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier}

local notation "E" => L.Y.model
local notation "Y" => L.Y.carrier
local notation "F" => (V I →L[ℂ] ℂ)
local notation "RI" => 𝓘(ℝ,E)
local notation "CI" => 𝓘(ℂ,E)

open private linearPart from NonlinearBKNMorphism.Geometry.Correspondence.LineLogMetric

section Local

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T]
    [IsScalarTower ℝ ℂ T]

theorem lineForm_smooth {φ : T → ℝ} {x : T} (h : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (lineForm φ) x :=
  linearPart.contDiff.contDiffAt.comp x (h.fderiv_right (m := ∞) (by simp))

private theorem potential_bar {A : T → T →L[ℂ] ℂ} {X : T → T} {x : T}
    (hA : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℂ X x)
    (W : T →L[ℝ] ℂ)
    (he : ∀ z, fderiv ℝ A x z (X x) - fderiv ℝ A x (X x) z = Complex.I * W z) :
    barPart (fderiv ℝ (fun y => -Complex.I * A y (X y)) x) = barPart W := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ T ℂ ℝ ℝ
  have h := ((R.hasFDerivAt.comp x hA.hasFDerivAt).clm_apply
    (hX.hasFDerivAt.restrictScalars ℝ)).const_mul (-Complex.I)
  let D := (-Complex.I) • ((A x).comp (fderiv ℂ X x) + fderiv ℝ A x (X x))
  have hd (z : T) : fderiv ℝ (fun y => -Complex.I * A y (X y)) x z = D z + W z := by
    refine (DFunLike.congr_fun h.fderiv z).trans ?_
    change -Complex.I * (A x (fderiv ℂ X x z) + fderiv ℝ A x z (X x)) =
      -Complex.I * (A x (fderiv ℂ X x z) + fderiv ℝ A x (X x) z) + W z
    rw [sub_eq_iff_eq_add.mp (he z)]
    linear_combination -W z * Complex.I_sq
  apply ContinuousLinearMap.ext
  intro z
  rw [barPart_apply,barPart_apply,hd,hd,map_smul,smul_eq_mul]
  linear_combination (D z / 2) * Complex.I_sq

end Local

/-- A smooth (0,1)-form in the preferred tangent coordinates. -/
def defect (L : ReductiveOfKahlerType K) (v : L.G.Lie)
    (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier) (y : L.Y.carrier) :
    L.Y.model →L[ℝ] ℂ :=
  barPart (Complex.ofRealCLM.comp (contraction L v Ω y))

def defectPotential (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (ρ : L.Y.carrier → ℝ) (v : L.G.Lie) (U : F) (p : L.Y.carrier) (x : L.Y.model) :=
  -Complex.I * lineForm (weight c ρ U p) x (field L v p x)

theorem exists_denominator {Z : ComplexManifold.{u}} (c : Coordinates Z I) (y : Z.carrier) :
    ∃ U : V I →L[ℂ] ℂ, U (c.lift y) ≠ 0 :=
  ⟨innerSL ℂ (c.lift y),inner_self_ne_zero.mpr (c.nonzero y)⟩

theorem field_smooth (L : ReductiveOfKahlerType K) (v : L.G.Lie)
    (p : L.Y.carrier) {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    ContDiffAt ℝ ∞ (field L v p) x := by
  let _ := FiniteDimensional.completeSpace ℂ L.Y.model
  have h := MultiComplexRegularity.differentiableOn_contDiffOn_complex
    (chartAt L.Y.model p).open_target
    (fun z hz => (field_diff L v p hz).differentiableWithinAt)
  exact (h.contDiffAt ((chartAt L.Y.model p).open_target.mem_nhds hx)).restrict_scalars ℝ

theorem barPart_chart (p : Y) (x : E) (hx : x ∈ (chartAt E p).target)
    (M : E →L[ℝ] ℂ) :
    barPart (M.comp (D E E (chartAt E p).symm x)) =
      (barPart M).comp (D E E (chartAt E p).symm x) := by
  have hc := (mdifferentiable_chart (I := CI) p).symm.mdifferentiableAt hx
  have hr := (mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx
  have rot (z : E) : D E E (chartAt E p).symm x (Complex.I • z) =
      Complex.I • D E E (chartAt E p).symm x z := complexJ_mfderiv hc hr _
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,barPart_apply,barPart_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rot]

namespace HyperplaneCurvature

variable (m : HyperplaneCurvature L c ρ Ω) (v : L.G.Lie)
    (U : V I →L[ℂ] ℂ) (p : L.Y.carrier) (x : L.Y.model)
    (hx : x ∈ (chartAt L.Y.model p).target)
    (hu : U (c.lift ((chartAt L.Y.model p).symm x)) ≠ 0)

include m hx hu in
theorem potential_smooth : ContDiffAt ℝ ∞ (defectPotential L c ρ v U p) x := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ
  have hA := lineForm_smooth (m.regular p U x hx hu)
  exact contDiffAt_const.mul
    ((R.contDiff.contDiffAt.comp x hA).clm_apply (field_smooth L v p hx))

include m hx hu in
theorem defect_local :
    barPart (fderiv ℝ (defectPotential L c ρ v U p) x) =
      (defect L v Ω ((chartAt E p).symm x)).comp (D E E (chartAt E p).symm x) := by
  unfold defect
  rw [← barPart_chart p x hx]
  apply potential_bar (lineForm_diff ((m.regular p U x hx hu).of_le (by simp)))
    (field_diff L v p hx)
  intro z
  rw [m.curvature p U x hx hu,← contraction_plot L v Ω p hx]
  rfl

end HyperplaneCurvature

end NonlinearBKNMorphism.ProjectiveMonodromy
