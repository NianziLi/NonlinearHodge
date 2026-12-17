import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothReconstruction
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-! # Complex structures from real charts with intertwining differentials

Real charts identifying the same endomorphism with multiplication by
the imaginary unit have holomorphic changes of coordinates. They give
a new analytic atlas on the original topological space.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1200000

universe u

/-- Real coordinate charts adapted to a given tangent endomorphism. -/
structure IntegrableAtlas (M : ComplexManifold.{u})
    (K : M.carrier → M.model →ₗ[ℝ] M.model) where
  chart : M.carrier → OpenPartialHomeomorph M.carrier M.model
  mem : ∀ x, x ∈ (chart x).source
  forward : ∀ x y, y ∈ (chart x).source →
    ContMDiffAt 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) ∞ (chart x) y
  inverse : ∀ x z, z ∈ (chart x).target →
    ContMDiffAt 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) ∞ (chart x).symm z
  intertwine : ∀ x y, y ∈ (chart x).source → ∀ v : M.model,
    mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) (chart x) y (K y v) =
      Complex.I • (show M.model from mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) (chart x) y v)

namespace IntegrableAtlas

variable {M : ComplexManifold.{u}} {K : M.carrier → M.model →ₗ[ℝ] M.model}
  (a : IntegrableAtlas M K)

local notation "IR" => 𝓘(ℝ,M.model)

/-- On an overlap the real transition derivative is complex linear.
The inverse of the source chart supplies a preimage for each direction. -/
theorem transition_differentiableAt (x y : M.carrier) {z : M.model}
    (hz : z ∈ ((a.chart x).symm.trans (a.chart y)).source) :
    DifferentiableAt ℂ ((a.chart x).symm.trans (a.chart y)) z := by
  let F : M.model → M.model := a.chart y ∘ (a.chart x).symm
  let q := (a.chart x).symm z
  have hx : z ∈ (a.chart x).target := hz.1
  have hq : q ∈ (a.chart x).source := (a.chart x).map_target hx
  have hy : q ∈ (a.chart y).source := hz.2
  have dx := (a.forward x q hq).mdifferentiableAt (by simp)
  have dy := (a.forward y q hy).mdifferentiableAt (by simp)
  have di := (a.inverse x z hx).mdifferentiableAt (by simp)
  have dF : MDifferentiableAt IR IR F z := dy.comp z di
  have germ : F ∘ a.chart x =ᶠ[𝓝 q] a.chart y := by
    filter_upwards [(a.chart x).open_source.mem_nhds hq] with t ht
    exact congrArg (a.chart y) ((a.chart x).left_inv ht)
  have transfer (v : M.model) :
      fderiv ℝ F z (mfderiv IR IR (a.chart x) q v) = mfderiv IR IR (a.chart y) q v := by
    have hd := mfderiv_comp_apply_of_eq q dF dx ((a.chart x).right_inv hx) v
    rw [germ.mfderiv_eq (I := IR) (I' := IR), mfderiv_eq_fderiv] at hd
    exact hd.symm
  have surj : Function.Surjective (mfderiv IR IR (a.chart x) q) := by
    intro v
    refine ⟨mfderiv IR IR (a.chart x).symm z v, ?_⟩
    have eq : a.chart x ∘ (a.chart x).symm =ᶠ[𝓝 z] id :=
      (a.chart x).symm.eventually_left_inverse hx
    have hd := mfderiv_comp_apply (f := (a.chart x).symm) z dx di v
    rw [eq.mfderiv_eq (I := IR) (I' := IR), mfderiv_id] at hd
    exact hd.symm
  have complexLinear (w : M.model) : fderiv ℝ F z (Complex.I • w) = Complex.I • fderiv ℝ F z w := by
    obtain ⟨v,hv⟩ := surj w
    erw [← hv, ← a.intertwine x q hq, transfer, transfer, a.intertwine y q hy]
  change DifferentiableAt ℂ F z
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero
    (mdifferentiableAt_iff_differentiableAt.mp dF)
  apply ContinuousLinearMap.ext
  intro w
  unfold LocalDolbeault.dbar
  rw [LocalDolbeault.antiPart_apply, complexLinear, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]
  rfl

/-- All changes of adapted coordinates are complex analytic. -/
theorem transition (x y : M.carrier) :
    ContDiffOn ℂ ω ((a.chart x).symm.trans (a.chart y))
      ((a.chart x).symm.trans (a.chart y)).source := by
  letI := FiniteDimensional.complete ℂ M.model
  let t := (a.chart x).symm.trans (a.chart y)
  have hd : DifferentiableOn ℂ t t.source :=
    fun _ hz => (a.transition_differentiableAt x y hz).differentiableWithinAt
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd t.open_source hd).contDiffOn
    t.open_source.uniqueDiffOn

/-- The new atlas consists exactly of the prescribed charts. -/
def chartedSpace : ChartedSpace M.model M.carrier where
  atlas := Set.range a.chart
  chartAt := a.chart
  mem_chart_source := a.mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem isManifold :
    letI := a.chartedSpace
    IsManifold 𝓘(ℂ,M.model) ω M.carrier := by
  letI := a.chartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range a.chart at he
  change e' ∈ Set.range a.chart at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  simpa only [mfld_simps] using a.transition x y

/-- The complex manifold with the prescribed atlas and original topology. -/
def manifold : ComplexManifold.{u} where
  carrier := M.carrier
  model := M.model
  charted := a.chartedSpace
  smoothAtlas := a.isManifold

end IntegrableAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
