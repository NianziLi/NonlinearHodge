import NonlinearBKNMorphism.Geometry.Correspondence.FrameMotion

/-!
# Lifting an associated frame to the group on a sheet

A principal frame determines a group element over every point of
the sheet. Its inverse action on each fixed fiber point is smooth
near the center because the inverse of the associated frame is.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def sheetFrameQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance sheetFrameAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  sheetFrameQuotient _

set_option maxHeartbeats 1200000


open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]




open GeometricData Axes

namespace FrameAt
variable {L form H}

omit [Nonempty L.Y.carrier] in
theorem slice_continuousAt (x : X) {s : B} (hs : (s,(0 : V)) ∈ domain L x) :
    ContinuousAt (fun t => endpoint (slicePath L x t)) s := by
  have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  have h : Continuous (fun t : B => Axes.origin L x + t) := continuous_const.add continuous_id
  have he : ContinuousAt (baseChart L x).symm (Axes.origin L x + s) :=
    (baseChart L x).symm.continuousAt hs.1.1
  apply (he.comp h.continuousAt).congr
  filter_upwards [ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem hs)] with t ht
  exact (endpoint_slice x ht).symm

omit [Nonempty L.Y.carrier] in
theorem slice_smooth (x : X) {t : B} (ht : (t,(0 : V)) ∈ domain L x) (y : Y) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ (fun u => (atlas K).point L (slicePath L x u) y) t := by
  have he : sliceFiber L y 0 = y := by
    unfold sliceFiber
    rw [smul_zero,add_zero,(chartAt V y).left_inv (mem_chart_source _ _)]
  have h : (fun u => (atlas K).point L (slicePath L x u) y) =
      param L x y ∘ (fun u => (u,(0 : V))) := by
    funext u
    rw [Function.comp_apply,param_slice,he]
  rw [h]
  exact ((family L x).forward ht y).comp t
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt

theorem lift_frame
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)
    (x : X) (e : ∀ r : S, FrameAt L form H r)
    (s : B) (hs : (s,(0 : V)) ∈ domain L x)
    (he : SmoothAt e (endpoint (slicePath L x s))) :
    ∃ g : B → G, (∀ t, g t • form = HarmonicReduction.family form H (slicePath L x t)) ∧
      ∀ᶠ t in 𝓝 s, ∀ y : Y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun u => (g u)⁻¹ • y) t := by
  let p := slicePath L x
  let r := fun t => endpoint (p t)
  let f := sliceFrame L form H x
  choose k hk using fun t => (f t).transition (e (r t)) eqv
  let g := fun t => (f t).g * (k t).val
  have hg (t : B) (y : Y) :
      (e (r t)).eval y = (atlas K).point L (p t) (g t • y) := by
    rw [hk]
    unfold g
    rw [mul_smul]
    rfl
  refine ⟨g,?_,?_⟩
  · intro t
    unfold g
    rw [mul_smul,show (k t).val • form = form from (k t).property]
    exact (f t).hg
  have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  filter_upwards [(slice_continuousAt x hs).eventually he.inverse,
    ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem hs)] with t htu ht
  intro y
  have heq (u : B) : (e (r u)).eval ((g u)⁻¹ • y) = (atlas K).point L (p u) y := by
    rw [hg,smul_inv_smul]
  have hu : (fun u => (g u)⁻¹ • y) = read e ∘ (fun u => (atlas K).point L (p u) y) := by
    funext u
    rw [Function.comp_apply,← heq,read_eval]
  have hd : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (read e) ((atlas K).point L (p t) y) := by
    rw [← heq]
    exact htu _
  rw [hu]
  exact hd.comp t (slice_smooth x ht y)

end FrameAt
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
