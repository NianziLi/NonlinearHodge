import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedProjection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas
import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots

/-!
# The ramified curve in the trivial unitary ruling

The two coordinate functions of the covering equation give a holomorphic
inclusion in the product surface. At a branch point the projection to
the torus alone has zero differential. The analytic local model gives
a left inverse on the full product and hence a split tangent injection
also over zeros and poles.
-/
noncomputable section
namespace NonlinearBKNMorphism.Branched

open Set Filter Examples DegreeChange Polarized.Jumping Coupling.Global
open scoped Manifold ContDiff Topology Examples.Square GraphDegree.Elliptic
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,Coord 2)

/-- The base point and its square root in the untwisted surface. -/
def inclusion (x : Curve) : Twisted 1 := x.val

theorem inclusion_embedding : Topology.IsEmbedding inclusion :=
  Topology.IsEmbedding.subtypeVal

private theorem weight_trivial (i : Bool) (z : ℂ) : Twisted.weight 1 i z = 1 := by
  simp [Twisted.weight,Twisted.ρ]

private theorem choose_coord (x : Curve) :
    ∃ i, Twisted.coord i = chartAt ℂ (root x) := by
  rcases (show chartAt ℂ (root x) = affineChart ∨ chartAt ℂ (root x) = inftyChart from
    chart_mem_atlas ℂ (root x)) with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

/-- The local components are just the ordinary elliptic and sphere coordinates. -/
def ambient (x : Curve) (y : Twisted 1) :=
  (chartAt ℂ (b x) (Twisted.product 1 y).1,
    chartAt ℂ (root x) (Twisted.product 1 y).2)

theorem ambient_hol (x : Curve) :
    ContMDiffAt K 𝓘(ℂ,ℂ × ℂ) ∞ (ambient x) (inclusion x) := by
  obtain ⟨i,hi⟩ := choose_coord x
  let a := (Square.covering.surjective (b x)).choose
  have hx : inclusion x ∈ (Twisted.chart 1 i a).source := by
    refine ⟨mem_chart_source ℂ (b x),?_⟩
    rw [hi]
    exact mem_chart_source ℂ (root x)
  have hc := contMDiffAt_pi_module_iff.mp (Twisted.chart_smooth 1 i a hx)
  have hs : (fun y => Twisted.chart 1 i a y 1) =
      (fun y => chartAt ℂ (root x) (Twisted.product 1 y).2) := by
    funext y
    rw [Twisted.chart_second,weight_trivial,hi,inv_one,one_mul]
  exact (hc 0).prodMk_space (hs ▸ hc 1)

theorem inclusion_hol : ContMDiff J K ∞ inclusion := by
  intro x
  obtain ⟨i,hi⟩ := choose_coord x
  let d := chartAt ℂ (b x)
  let e := chartAt ℂ (root x)
  have hd : b x ∈ d.source := mem_chart_source _ _
  have he : root x ∈ e.source := mem_chart_source _ _
  let W (q : Curve) : Coord 2 := ![d (b q), e (root q)]
  have hw : ContMDiffAt J K ∞ W x := by
    have hd' : ContMDiffOn J J ∞ d d.source := contMDiffOn_chart
    have he' : ContMDiffOn J J ∞ e e.source := contMDiffOn_chart
    apply contMDiffAt_pi_module_iff.mpr
    intro k
    fin_cases k
    · exact (hd'.contMDiffAt (d.open_source.mem_nhds hd)).comp x (b_smooth x)
    · exact (he'.contMDiffAt (e.open_source.mem_nhds he)).comp x (root_smooth x)
  apply ((Twisted.param_smooth 1 i _).comp x hw).congr_of_eventuallyEq
  filter_upwards [(b_smooth x).continuousAt.eventually (d.open_source.eventually_mem hd),
    (root_smooth x).continuousAt.eventually (e.open_source.eventually_mem he)] with q hq hq'
  change inclusion q = (Twisted.param 1 i (W q))
  unfold Twisted.param
  rw [weight_trivial,one_mul,hi]
  exact Prod.ext (torus_right (b x) (b q) hq).symm (e.left_inv hq').symm

private theorem test_hol {q : ℂ → Curve} {z : ℂ} (h : Test q z) :
    ContMDiffAt J J ∞ q z := by
  rw [contMDiffAt_iff_target]
  exact ⟨(Topology.IsInducing.subtypeVal (t := points)).continuousAt_iff.mpr
    (h.1.continuousAt.prodMk h.2.continuousAt),
    (cover.patch (q z)).read q z (cover.source (q z)) h⟩

/-- A local retraction to the curve supplied by the same analytic equation
as the covering atlas. -/
theorem inclusion_retraction (x : Curve) :
    ∃ R : Twisted 1 → Curve, ContMDiffAt K J ∞ R (inclusion x) ∧
      R ∘ inclusion =ᶠ[𝓝 x] id := by
  classical
  let d := chartAt ℂ (b x)
  let e := chartAt ℂ (root x)
  let z := d (b x)
  let w := e (root x)
  let f (u : ℂ) := e (meromorphicFunction (Square.π u))
  have hd : b x ∈ d.source := mem_chart_source _ _
  have he : root x ∈ e.source := mem_chart_source _ _
  have hc : e = affineChart ∨ e = inftyChart := chart_mem_atlas ℂ (root x)
  have hz : Square.π z = b x := torus_right _ _ hd
  have h₀ : meromorphicFunction (Square.π z) ∈ e.source := by
    rw [hz,← equation x]
    exact (squared_value e hc _ he).1
  have hf : AnalyticAt ℂ f z ∧ (f z = 0 → deriv f z ≠ 0) :=
    exists_function.choose_spec.2.2 z e hc h₀
  have hw : w^2 = f z := coordinate_equation x x he hd
  obtain ⟨L⟩ := local_model hf.1 hw hf.2
  let path (t : ℂ) := (Square.π (L.base t),e.symm (L.fiber t))
  let P (t : ℂ) : Curve := if h : path t ∈ points then ⟨path t,h⟩ else x
  have ht : Tendsto L.base (𝓝 0) (𝓝 z) := by
    simpa only [L.base_zero] using L.analyticBase.continuousAt.tendsto
  have hg : Continuous meromorphicFunction := exists_function.choose_spec.1
  have hg' : Tendsto (fun t => meromorphicFunction (Square.π (L.base t))) (𝓝 0)
      (𝓝 (meromorphicFunction (Square.π z))) :=
    hg.continuousAt.tendsto.comp (Square.covering.continuous.continuousAt.tendsto.comp ht)
  have hP : ∀ᶠ t in 𝓝 (0 : ℂ), (P t).val = path t := by
    filter_upwards [L.equation,hg'.eventually (e.open_source.eventually_mem h₀)] with t h k
    have hm : path t ∈ points := by
      change squared (e.symm (L.fiber t)) = meromorphicFunction (Square.π (L.base t))
      rw [squared_chart e hc,h]
      exact e.left_inv k
    simp [P,hm]
  have hpath : ContMDiffAt J J ∞ P 0 := by
    apply test_hol
    constructor
    · apply ((projection_smooth _).comp 0
        (contMDiffAt_iff_contDiffAt.mpr L.analyticBase.contDiffAt)).congr_of_eventuallyEq
      exact hP.mono fun _ h => congrArg Prod.fst h
    · have hei : ContMDiffOn J J ∞ e.symm e.target := contMDiffOn_chart_symm
      apply ((hei.contMDiffAt (e.open_target.mem_nhds (sphere_target e hc _))).comp 0
        (contMDiffAt_iff_contDiffAt.mpr L.analyticFiber.contDiffAt)).congr_of_eventuallyEq
      exact hP.mono fun _ h => congrArg Prod.snd h
  let F := L.coord ∘ ambient x
  have hF : ContMDiffAt K J ∞ F (inclusion x) :=
    (contMDiffAt_iff_contDiffAt.mpr L.smooth.contDiffAt).comp (f := ambient x) _ (ambient_hol x)
  have hF₀ : F (inclusion x) = 0 := L.center
  refine ⟨P ∘ F,(show ContMDiffAt J J ∞ P (F (inclusion x)) by rwa [hF₀]).comp _ hF,?_⟩
  have hm : Tendsto (ambient x ∘ inclusion) (𝓝 x) (𝓝 (z,w)) :=
    (ambient_hol x).continuousAt.tendsto.comp (inclusion_hol x).continuousAt.tendsto
  have hp : Tendsto (F ∘ inclusion) (𝓝 x) (𝓝 0) := by
    rw [← hF₀]
    exact hF.continuousAt.tendsto.comp (inclusion_hol x).continuousAt.tendsto
  filter_upwards [hp.eventually hP, hm.eventually L.left,
    (b_smooth x).continuousAt.eventually (d.open_source.eventually_mem hd),
    (root_smooth x).continuousAt.eventually (e.open_source.eventually_mem he)] with y hy hl hy₁ hy₂
  obtain ⟨l,r⟩ := hl (coordinate_equation x y hy₂ hy₁)
  apply Subtype.ext
  change (P ((F ∘ inclusion) y)).val = y.val
  rw [hy]
  change (Square.π (L.base (L.coord ((ambient x ∘ inclusion) y))),
    e.symm (L.fiber (L.coord ((ambient x ∘ inclusion) y)))) = _
  rw [l,r]
  exact Prod.ext (torus_right _ _ hy₁) (e.left_inv hy₂)

theorem inclusion_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Coord 2) ∞ inclusion := by
  intro x
  have h := contMDiffAt_iff.mp (inclusion_hol x)
  exact contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars ℝ⟩

theorem inclusion_injective (x : Curve) :
    Function.Injective (D ℂ (Coord 2) inclusion x) := by
  obtain ⟨R,hR,hleft⟩ := inclusion_retraction x
  have hf := inclusion_smooth x
  have hg : ContMDiffAt 𝓘(ℝ,Coord 2) 𝓘(ℝ,ℂ) ∞ R (inclusion x) := by
    have h := contMDiffAt_iff.mp hR
    exact contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars ℝ⟩
  have hh := hleft.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_id] at hh
  have hi : Function.LeftInverse (D (Coord 2) ℂ R (inclusion x)) (D ℂ (Coord 2) inclusion x) :=
    fun v => DFunLike.congr_fun hh v
  exact hi.injective

/-- In the preferred charts the map is an ordinary holomorphic immersion. -/
theorem inclusion_chart (x : Curve) :
    let z : ℂ → Coord 2 := chartAt (Coord 2) (inclusion x) ∘ inclusion ∘ (chartAt ℂ x).symm
    ContDiffAt ℂ ∞ z (chartAt ℂ x x) ∧ Function.Injective (fderiv ℝ z (chartAt ℂ x x)) := by
  intro z
  constructor
  · have h := (contMDiffAt_iff.mp (inclusion_hol x)).2
    rw [show Set.range (𝓘(ℂ,ℂ)) = univ from range_id,contDiffWithinAt_univ] at h
    exact h
  intro v w hv
  apply inclusion_injective x
  unfold D
  rw [mfderiv, ite_eq_left ((inclusion_smooth x).mdifferentiableAt (by simp)),
    show Set.range (𝓘(ℝ,ℂ)) = univ from range_id, fderivWithin_univ]
  exact hv

theorem exists_immersion :
    ∃ f : Curve → Twisted 1, ContMDiff J K ∞ f ∧
      ∀ x, Function.Injective (D ℂ (Coord 2) f x) :=
  ⟨inclusion,inclusion_hol,inclusion_injective⟩

end NonlinearBKNMorphism.Branched
