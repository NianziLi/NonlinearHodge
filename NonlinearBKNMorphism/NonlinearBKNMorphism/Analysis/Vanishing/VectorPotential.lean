import NonlinearBKNMorphism.Analysis.Vanishing.VectorGauge
import Batteries.Tactic.OpenPrivate

/-!
# Pullback of the tautological potential

The exterior differential of the global covector agrees in each
holomorphic chart with the pullback of i∂∂̄ of the squared norm on the
total space. This identifies the two-form used in the degree formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Bochner Coupling.Global
open scoped Manifold ContDiff
open private dc dc_smooth from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    [CompleteSpace W] (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)
    (hR : HolomorphicFrames R) (hu : SmoothSection R u)

local instance potentialRealSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

def graphChart (p : S) (y : E) : E × W := (y,(R p).coeff u y)

include hR hu in
private theorem chart_primitive (p : S) :
    let x := chartAt E p p
    let g := graphChart R u p
    asOne ∘ plotOne (sectionCurrent R u) (chartAt E p).symm =ᶠ[𝓝 x]
      (1/2 : ℝ) • (fun y => (dc (potential (R p).J) (g y)).compContinuousLinearMap
        (fderiv ℝ g y)) := by
  let x := chartAt E p p
  let g := graphChart R u p
  filter_upwards [plotOne_current hR hu p,(chartAt E p).open_target.mem_nhds
    ((chartAt E p).map_source (mem_chart_source E p))] with y hy hy'
  have hd := (hu p y hy').differentiableAt (by simp)
  have hg (v : E) : fderiv ℝ g y v = (v,fderiv ℝ ((R p).coeff u) y v) := by
    exact DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk hd.hasFDerivAt).fderiv v
  apply ContinuousAlternatingMap.ext
  intro b
  simp only [Function.comp_apply, hy, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change current (R p).A ((R p).unitary u) y (b 0) =
    (1/2 : ℝ) * (-fderiv ℝ (potential (R p).J) (g y) (I • fderiv ℝ g y (b 0)))
  rw [hg]
  change current (R p).A (fun z => (R p).J z ((R p).coeff u z)) y (b 0) = _
  rw [current_eq_potential ((R p).chern y hy') hd]
  change _ = (1/2 : ℝ) * (-fderiv ℝ (potential (R p).J) (y,(R p).coeff u y)
      (I • b 0,I • fderiv ℝ ((R p).coeff u) y (b 0)))
  ring

include hR hu in
/-- In holomorphic coordinates the pullback two-form is given by the
graph of the section, with no holomorphicity assumption on that graph. -/
theorem section_potential (p : S) :
    let x := chartAt E p p
    let g := graphChart R u p
    val (derivativeOne (sectionCurrent R u)) p =
      (1/2 : ℝ) • (Subfibrations.levi (potential (R p).J) (g x)).compContinuousLinearMap
        (fderiv ℝ g x) := by
  let x := chartAt E p p
  let g := graphChart R u p
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_id.prodMk (hu p x hx)
  have hp : ContDiffAt ℝ ∞ (potential (R p).J) (g x) := by
    have hj := (hR.matrix p x hx).comp (g x)
      (show ContDiffAt ℝ ∞ Prod.fst (g x) from contDiffAt_fst)
    exact (hj.clm_apply (contDiffAt_snd (p := g x))).norm_sq ℂ
  change extDeriv (asOne ∘ plotOne (sectionCurrent R u) (chartAt E p).symm) x = _
  rw [(chart_primitive R u hR hu p).extDeriv_eq, extDeriv_smul,
    extDeriv_pullback ((dc_smooth hp).differentiableAt (by simp)) hg (by simp)]
  rfl

end NonlinearBKNMorphism.Vanishing.Vector
