import ComplexFiberBundle.Geometry.HodgeVariation.GroupAtlas
import ComplexFiberBundle.Geometry.KahlerFibrations.GeneralExponentialChart
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open private chartD_compAt from ComplexFiberBundle.Algebra.LieGroups.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] (c : ExpChart G E)
    (hd : ∀ X, chartD E E c.exp 0 X = X)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (hl : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm 1)

include hd hf in
/-- The normalization of exp identifies tangent vectors in the original
atlas with the vectors in the exponential chart. -/
theorem adjointInChart (g : G) (y : E) : chartD E E (conjBy g) 1 y = c.Ad g y := by
  have hm : HolMul E G :=
    (contMDiff_mul (I := 𝓘(ℂ,E)) (n := ∞)).mdifferentiable (by simp)
  have dc : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (conjBy g) := by
    intro z
    have d : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun w : G => g*w) z :=
      (hm (g,z)).comp z (mdifferentiableAt_const.prodMk (mdifferentiable_id z))
    exact (hm (g*z,g⁻¹)).comp z (d.prodMk mdifferentiableAt_const)
  have da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (c.Ad g) 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr (c.Ad g).differentiableAt
  have h : conjBy g ∘ c.exp = c.exp ∘ c.Ad g := funext fun v => (expAd c g v).symm
  have e := congrArg (fun f : E → G => chartD E E f 0 y) h
  change chartD E E (conjBy g ∘ c.exp) 0 y = chartD E E (c.exp ∘ c.Ad g) 0 y at e
  rw [chartD_compAt _ (dc _) (hf 0),chartD_compAt _ (hf _) da,hd,c.exp_zero,
      map_zero,hd] at e
  have eq : chartD E E (c.Ad g) 0 = c.Ad g := by
    unfold chartD
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl
  rwa [eq] at e

include hd hf hl in
theorem bracketInChart (x y : E) : groupBracket E G x y = c.ad x y := by
  let F := fun g : G => c.Ad g y
  let ev := ContinuousLinearMap.apply ℂ E y
  let A := fun z : E => c.Ad (c.exp z)
  have d : HasFDerivAt (F ∘ c.exp) (ev.comp (fderiv ℂ A 0)) 0 :=
    ev.hasFDerivAt.comp 0 (adRegular c).hasFDerivAt
  have df : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) F 1 := by
    have hu : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (F ∘ c.exp) (c.exp.symm 1) := by
      rw [logOne]
      exact mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt
    refine (hu.comp _ hl).congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_target.mem_nhds (oneTarget c)] with g hg
    exact congrArg F (c.exp.right_inv hg).symm
  have e := chartD_compAt (0 : E) (f := c.exp) (g := F)
    (by rw [c.exp_zero]; exact df) (hf 0) x
  have eq : chartD E E (F ∘ c.exp) 0 = ev.comp (fderiv ℂ A 0) := by
    unfold chartD
    rw [mfderiv_eq_fderiv,d.fderiv]
    rfl
  rw [eq,c.exp_zero,hd] at e
  unfold groupBracket
  simp_rw [adjointInChart c hd hf]
  exact e.symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
