import NonlinearBKNMorphism.Analysis.Vanishing.LocalPullback

/-!
# Smooth parameter dependence of coordinate pullbacks

In a target chart the pullback is the coefficient map composed with
the spatial partial derivative. The parameter ranges over any real
normed space, in particular the complex time plane.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance pullParameterReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance pullParameterTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance pullParameterManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}}

local notation "RY" => 𝓘(ℝ,Y.model)

variable (α : Y.carrier → Y.model →L[ℝ] ℂ)

/-- Smoothness of the covector coefficients in every preferred chart. -/
def ChartSmooth : Prop :=
  ∀ x : Y.carrier, ContDiffOn ℝ ∞ (inParameter α (chartAt Y.model x).symm)
    (chartAt Y.model x).target

theorem ChartSmooth.continuous {α : Y.carrier → Y.model →L[ℝ] ℂ}
    (hα : ChartSmooth α) : ChartContinuous α :=
  fun x => (hα x).continuousOn

theorem inParameter_chart {p : Y.model → Y.carrier} {z : Y.model}
    (hp : ContMDiffAt RY RY ∞ p z) (x : Y.carrier)
    (hx : p z ∈ (chartAt Y.model x).source) :
    inParameter α p z =
      (inParameter α (chartAt Y.model x).symm (chartAt Y.model x (p z))).comp
        (fderiv ℝ (chartAt Y.model x ∘ p) z) := by
  let c := chartAt Y.model x
  have hc : ContMDiffAt RY RY ∞ c (p z) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have hd := mfderiv_comp z (hc.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  apply ContinuousLinearMap.ext
  intro v
  change α (p z) (D Y.model Y.model p z v) =
    α (c.symm (c (p z))) (MetricTensor.chartInverse c (p z) (fderiv ℝ (c ∘ p) z v))
  have he : fderiv ℝ (c ∘ p) z v =
      D Y.model Y.model c (p z) (D Y.model Y.model p z v) := DFunLike.congr_fun hd v
  rw [c.left_inv hx, he]
  exact congrArg (α (p z)) (MetricTensor.chartInverse_forward c contMDiffOn_chart
    contMDiffOn_chart_symm _ hx _).symm

variable (hα : ChartSmooth α) {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

include hα

theorem smooth_inParameter {P : T × Y.model → Y.carrier} {w : T × Y.model}
    (hp' : ∀ᶠ a in 𝓝 w, ContMDiffAt 𝓘(ℝ,T × Y.model) RY ∞ P a) :
    ContDiffAt ℝ ∞ (fun a : T × Y.model =>
      inParameter α (fun z => P (a.1,z)) a.2) w := by
  have hp := hp'.self_of_nhds
  let c := chartAt Y.model (P w)
  let q := c ∘ P
  let J := ContinuousLinearMap.inr ℝ T Y.model
  have hw : P w ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt RY RY ∞ c (P w) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hw)
  have hq : ContDiffAt ℝ ∞ q w := contMDiffAt_iff_contDiffAt.mp (hc.comp w hp)
  have he : ContDiffAt ℝ ∞ (inParameter α c.symm) (q w) :=
    (hα (P w)).contDiffAt (c.open_target.mem_nhds (c.map_source hw))
  have hd : ContDiffAt ℝ ∞ (fun a => (fderiv ℝ q a).comp J) w :=
    (hq.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  apply ((he.comp w hq).clm_comp hd).congr_of_eventuallyEq
  filter_upwards [hp', hp.continuousAt (c.open_source.mem_nhds hw)]
    with a ha hs
  let j : Y.model → T × Y.model := fun z => (a.1,z)
  have hj : HasFDerivAt j J a.2 :=
    (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id _)
  have hj' : ContMDiffAt RY 𝓘(ℝ,T × Y.model) ∞ j a.2 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  have hca : ContMDiffAt RY RY ∞ c (P a) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have hqa : DifferentiableAt ℝ q a :=
    (contMDiffAt_iff_contDiffAt.mp (hca.comp a ha)).differentiableAt (by simp)
  change inParameter α (P ∘ j) a.2 =
    (inParameter α c.symm (q a)).comp ((fderiv ℝ q a).comp J)
  rw [inParameter_chart α (ha.comp a.2 hj') (P w) hs]
  exact congrArg (inParameter α c.symm (q a)).comp
    (hqa.hasFDerivAt.comp a.2 hj).fderiv

theorem smooth_coordinatePull (F : T × Y.carrier → Y.carrier)
    (hF : ContMDiff (𝓘(ℝ,T).prod RY) RY ∞ F)
    (p : Y.carrier) (t : T) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => coordinatePull α (fun y => F (t,y)) p)) (t,z) := by
  let c := chartAt Y.model p
  have ht : ContMDiff 𝓘(ℝ,T × Y.model) 𝓘(ℝ,T) ∞ Prod.fst := contDiff_fst.contMDiff
  have hs : ContMDiff 𝓘(ℝ,T × Y.model) RY ∞ Prod.snd := contDiff_snd.contMDiff
  apply smooth_inParameter α hα (P := fun a : T × Y.model => F (a.1,c.symm a.2)) (w := (t,z))
  filter_upwards [(hs (t,z)).continuousAt (c.open_target.mem_nhds hz)] with a ha
  have hc : ContMDiffAt RY RY ∞ c.symm a.2 :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds ha)
  exact (hF _).comp a ((ht a).prodMk (hc.comp a (hs a)))

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
