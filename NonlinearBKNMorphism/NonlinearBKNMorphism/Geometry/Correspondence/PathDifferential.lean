import NonlinearBKNMorphism.Geometry.Correspondence.PathCover

/-!
# Differentials of the universal covering charts

The path cover, its branches and all deck transformations use the same
coordinate model. Their actual differentials become the identity. The
formulas apply over both ℂ and ℝ, with no differentiability hypotheses
on the choice of sheets.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Topology
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover
universe u
variable {K : KahlerBase.{u}}

theorem endpoint_germ (p : PathCover K) :
    (chartAt K.S.model (endpoint p) ∘ endpoint ∘ (chart p).symm) =ᶠ[𝓝 (chart p p)] id := by
  have hp : p ∈ (chart p).source := mem_chart_source K.S.model p
  filter_upwards [(chart p).open_target.mem_nhds ((chart p).map_source hp)] with z hz
  change chartAt K.S.model (endpoint p) (endpoint ((chart p).symm z)) = _
  rw [← chart_apply p]
  exact (chart p).right_inv hz

theorem section_germ {x : K.S.carrier} {f : K.S.carrier → PathCover K}
    (hf : (endpoint ∘ f) =ᶠ[𝓝 x] id) :
    (chart (f x) ∘ f ∘ (chartAt K.S.model x).symm) =ᶠ[𝓝 (chartAt K.S.model x x)] id := by
  let e := chartAt K.S.model x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hp : endpoint (f x) = x := hf.eq_of_nhds
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (e.symm.continuousAt (e.map_source hx)).tendsto
    rwa [e.left_inv hx] at h
  filter_upwards [ht.eventually hf,e.open_target.mem_nhds (e.map_source hx)] with z hz hz'
  change chart (f x) (f (e.symm z)) = z
  change endpoint (f (e.symm z)) = e.symm z at hz
  rw [chart_apply,hp,hz]
  exact e.right_inv hz'

theorem branch_germ (p : PathCover K) {x : K.S.carrier} (hx : x ∈ (branch p).source) :
    (chart (branch p x) ∘ branch p ∘ (chartAt K.S.model x).symm) =ᶠ[𝓝 (chartAt K.S.model x x)] id :=
  section_germ (eventually_of_mem ((branch p).open_source.mem_nhds hx)
    (fun _ h ↦ branch_right p h))

theorem deck_germ (γ : K.PiOne) (p : PathCover K) :
    (chart (γ • p) ∘ (γ • ·) ∘ (chart p).symm) =ᶠ[𝓝 (chart p p)] id := by
  filter_upwards [endpoint_germ p] with z hz
  change chart (γ • p) (γ • ((chart p).symm z)) = _
  rw [chart_apply]
  exact hz

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 K.S.model]

theorem endpoint_derivative (p : PathCover K) :
    HasMFDerivAt 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) (atlas K).π p (ContinuousLinearMap.id 𝕜 K.S.model) :=
  ⟨continuous_endpoint.continuousAt,
    ((hasFDerivAt_id (𝕜 := 𝕜) _).congr_of_eventuallyEq (endpoint_germ p)).hasFDerivWithinAt⟩

theorem branch_derivative (p : PathCover K) {x : K.S.carrier} (hx : x ∈ (branch p).source) :
    HasMFDerivAt 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ((atlas K).branch p) x (ContinuousLinearMap.id 𝕜 K.S.model) :=
  ⟨(branch p).continuousAt hx,
    ((hasFDerivAt_id (𝕜 := 𝕜) _).congr_of_eventuallyEq (branch_germ p hx)).hasFDerivWithinAt⟩

theorem deck_derivative (γ : K.PiOne) (p : PathCover K) :
    HasMFDerivAt 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) (γ • ·) p (ContinuousLinearMap.id 𝕜 K.S.model) :=
  ⟨(continuous_deck γ).continuousAt,
    ((hasFDerivAt_id (𝕜 := 𝕜) _).congr_of_eventuallyEq (deck_germ γ p)).hasFDerivWithinAt⟩

theorem smooth_deck (γ : K.PiOne) :
    ContMDiff 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ∞ (fun p : PathCover K ↦ γ • p) := by
  intro p
  exact contMDiffAt_iff.mpr ⟨(continuous_deck γ).continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (deck_germ γ p)).contDiffWithinAt⟩

theorem projection_smooth (p : PathCover K) :
    ContMDiffAt 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ∞ endpoint p :=
  contMDiffAt_iff.mpr ⟨continuous_endpoint.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (endpoint_germ p)).contDiffWithinAt⟩

theorem branch_smooth (p : PathCover K) {x : K.S.carrier} (hx : x ∈ (branch p).source) :
    ContMDiffAt 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ∞ (branch p) x :=
  contMDiffAt_iff.mpr ⟨(branch p).continuousAt hx,
    (contDiffAt_id.congr_of_eventuallyEq (branch_germ p hx)).contDiffWithinAt⟩

def sheetDiffeomorph (p : PathCover K) :
    PartialDiffeomorph 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) (PathCover K) K.S.carrier ∞ where
  toPartialEquiv := (branch p).symm.toPartialEquiv
  open_source := (branch p).open_target
  open_target := (branch p).open_source
  contMDiffOn_toFun := by
    change ContMDiffOn 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ∞ (branch p).symm _
    rw [branch_symm]
    exact fun q _ ↦ (projection_smooth 𝕜 q).contMDiffWithinAt
  contMDiffOn_invFun := fun _ hx ↦ (branch_smooth 𝕜 p hx).contMDiffWithinAt

theorem local_diffeomorph (K : KahlerBase.{u}) [NormedSpace 𝕜 K.S.model] :
    IsLocalDiffeomorph 𝓘(𝕜,K.S.model) 𝓘(𝕜,K.S.model) ∞ (atlas K).π := by
  intro p
  refine ⟨sheetDiffeomorph 𝕜 p,mem_target p,?_⟩
  intro q _
  exact (congrFun (branch_symm p) q).symm

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
