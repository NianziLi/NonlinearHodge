import NonlinearBKNMorphism.Cohomology.Transgression.PowerProjection
import NonlinearBKNMorphism.Cohomology.Transgression.FiberPowerIntegral

/-!
# The projection formula in Definition 5.30

After restricting to a base chart, the pullback of a two-form has
only horizontal arguments. The projection formula follows directly
from integration of the two relevant vertical coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)

variable [ChartedSpace B S] (ζ : Subfibrations.TwoForm B S)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [ChartedSpace B S] in
theorem inverse_projects (i : Fin P.count) {t : B × V} (ht : t ∈ (P.patch i).chart.target)
    (hy : t.1 ∈ q.target) : f ((P.patch i).chart.symm t) = q.symm t.1 := by
  let c := (P.patch i).chart
  have hx : c.symm t ∈ c.source := c.map_target ht
  have he : c (c.symm t) = t := c.right_inv ht
  have hq := P.reads i _ hx (by rw [show (P.patch i).chart _ = _ from he]; exact hy)
  exact (q.left_inv hq).symm.trans
    (congrArg q.symm ((P.projects i _ hx).symm.trans (congrArg Prod.fst he)))

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target)

include hf hi

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem inverse_projects_D (i : Fin P.count) {t : B × V} (ht : t ∈ (P.patch i).chart.target)
    (hy : t.1 ∈ q.target) (v : B × V) :
    D (B × V) B f ((P.patch i).chart.symm t)
        (D (B × V) (B × V) (P.patch i).chart.symm t v) = D B B q.symm t.1 v.1 := by
  let c := (P.patch i).chart
  have he : f ∘ c.symm =ᶠ[𝓝 t] q.symm ∘ Prod.fst := by
    filter_upwards [c.open_target.mem_nhds ht,
      continuous_fst.continuousAt.preimage_mem_nhds (q.open_target.mem_nhds hy)] with z hz hw
    exact P.inverse_projects i hz hw
  have h := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B))
  have hc := ((P.inverse i).contMDiffAt (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hq := (hi.contMDiffAt (q.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [mfderiv_comp t ((hf _).mdifferentiableAt (by simp)) hc,
    mfderiv_comp t hq (differentiableAt_fst.mdifferentiableAt),
    mfderiv_eq_fderiv, fderiv_fst] at h
  exact DFunLike.congr_fun h v

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem plot_sub_pull (i : Fin P.count) {t : B × V} (ht : t ∈ (P.patch i).chart.target)
    (hy : t.1 ∈ q.target) :
    plot (α - Subfibrations.pullTwo (B × V) f ζ) (P.patch i).chart.symm t =
      plot α (P.patch i).chart.symm t -
        (plot ζ q.symm t.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ B V) := by
  apply two_ext
  intro a b
  let c := (P.patch i).chart
  let L := D (B × V) (B × V) c.symm t
  have e : L ∘ ![a,b] = ![L a,L b] := by funext j; fin_cases j <;> rfl
  have d : (D B B q.symm t.1) ∘ (ContinuousLinearMap.fst ℝ B V ∘ ![a,b]) =
      ![D B B q.symm t.1 a.1,D B B q.symm t.1 b.1] := by funext j; fin_cases j <;> rfl
  change (val α (c.symm t) (L ∘ ![a,b]) -
      val (Subfibrations.pullTwo (B × V) f ζ) (c.symm t) (L ∘ ![a,b])) =
    val α (c.symm t) (L ∘ ![a,b]) -
      val ζ (q.symm t.1) (D B B q.symm t.1 ∘ (ContinuousLinearMap.fst ℝ B V ∘ ![a,b]))
  rw [e, d, val_pull, show f (c.symm t) = _ from P.inverse_projects i ht hy,
    show D (B × V) B f (c.symm t) (L a) = _ from P.inverse_projects_D hf hi i ht hy a,
    show D (B × V) B f (c.symm t) (L b) = _ from P.inverse_projects_D hf hi i ht hy b]

theorem fiberVolume_sub_pull {y : B} (hy : y ∈ q.target) :
    P.fiberVolume e O (α - Subfibrations.pullTwo (B × V) f ζ) y =
      P.fiberVolume e O α y := by
  apply fiberIntegral_congr
  intro i z ht
  unfold volumeCoeff verticalCoeff powerPlot
  rw [P.plot_sub_pull α ζ hf hi i ht hy]
  rw [vertical_power_sub _ _ _ _ (fun _ => rfl)]

variable {P e O α} [BorelSpace V] [ν.IsAddHaarMeasure]

/-- The correction by the base form is exactly subtraction of the
fiber volume times the coefficient of that form. -/
theorem Orients.fiberPair_sub_pull (ho : P.Orients e O)
    (hα : Subfibrations.SmoothTwo α) (a b : B) {y : B} (hy : y ∈ q.target) :
    P.fiberPair e O (α - Subfibrations.pullTwo (B × V) f ζ) a b y =
      P.fiberPair e O α a b y - P.fiberVolume e O α y * plot ζ q.symm y ![a,b] := by
  let r := ((k : ℝ)+1) * plot ζ q.symm y ![a,b]
  let g := P.pairCoeff e O α a b
  let v := P.volumeCoeff e O α
  have hr : P.RegularCoeff (fun i t => r * v i t) :=
    fun i t ht hu => contDiffAt_const.mul (ho.volume_regular hα i t ht hu)
  have he : P.fiberIntegral (P.pairCoeff e O (α - Subfibrations.pullTwo (B × V) f ζ) a b) y =
      P.fiberIntegral (fun i t => g i t - r * v i t) y := by
    apply fiberIntegral_congr
    intro i z ht
    unfold g v r pairCoeff volumeCoeff verticalCoeff powerPlot
    rw [P.plot_sub_pull α ζ hf hi i ht hy, lifted_power_sub _ _ _ _ (fun _ => rfl)]
    rw [show ContinuousLinearMap.fst ℝ B V (a,0) = a from rfl,
      show ContinuousLinearMap.fst ℝ B V (b,0) = b from rfl, mul_sub, mul_left_comm]
    rfl
  unfold fiberPair fiberVolume
  rw [he, fiberIntegral_sub (ho.pair_regular hα a b) hr hy, fiberIntegral_scale]
  unfold r v
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

