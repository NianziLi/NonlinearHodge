import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalFlatGauge
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothFrameLifts
import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental

/-!
# Smoothness in a flat frame

In any fixed fiber chart, the horizontal part of a smooth connection
recovers the values of the infinitesimal action of its displacement.
A finite set of reference points detects the Lie algebra by faithfulness
of the group action. Thus the whole displacement is smooth.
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

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L


open Filter Global Hamiltonian GeometricData Sections FiberFrame
open NzLean.DifferentialGeometry.Lemma232

namespace Axes

set_option maxHeartbeats 1200000

variable [Nonempty L.Y.carrier] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]

variable (H₀ : Sections.RealConnection K.S.model L.Y.model (monodromyBundle L).f)

omit [Nonempty L.Y.carrier] [TopologicalSpace L.G.Points] in
theorem faithful_action (g k : G) (hf : ∀ y : Y, g • y = k • y) : g = k := by
  apply L.faithful
  apply CategoryTheory.Aut.ext
  apply CategoryTheory.Iso.ext
  apply ComplexManifold.HolomorphicMap.ext
  exact hf

theorem fundamental_smooth (x : X) {α : B → B →ₗ[ℝ] E} (ha : InFlatFrame L H₀ x α)
    (s : B) (hs : (s,(0 : V)) ∈ domain L x) (a : B) (i : Y) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun t => fundamental G E V i (α t a)) s := by
  let e := fiberChart L i
  have hzero : e.symm 0 = i := by
    change (chartAt V i).symm (chartAt V i i + radius L i • (0 : V)) = i
    rw [smul_zero,add_zero,(chartAt V i).left_inv (mem_chart_source _ _)]
  let j := D V V e.symm 0
  let g (z : A) := (coordinates L H₀ x).horizontalPart i z a
  have hg : ContDiffAt ℝ ∞ g (s,0) :=
    ((family L x).push_smooth (lifts (P := bundleP) H₀ ((bundleP).f x))
      (fun _ y hy => horizontal_smooth (K := H₀) (region L x y hy) _) a i hs).snd
  have hk : ContDiffAt ℝ ∞ (fun t : B => j (g (t,0))) s :=
    j.contDiff.contDiffAt.comp s (hg.comp s (contDiffAt_id.prodMk contDiffAt_const))
  apply (contMDiffAt_iff_contDiffAt.mpr hk).congr_of_eventuallyEq
  have h : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  filter_upwards [h.continuousAt.eventually ((domain L x).isOpen.eventually_mem hs)] with t ht
  have h₁ : g (t,0) = chartField G E e 0 (α t a) := read_flat L H₀ x ha i ht a
  have h₂ : j (chartField G E e 0 (α t a)) = fundamental G E V (e.symm 0) (α t a) :=
    FiberFrame.chart_inverse e (fiberChart_smooth L i) (fiberChart_inv_smooth L i) 0
      (fiberChart_mem L x i hs) _
  rw [h₁,h₂,hzero]

variable [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

theorem smooth_in_flat_frame (x : X) {α : B → B →ₗ[ℝ] E} (ha : InFlatFrame L H₀ x α)
    (s : B) (hs : s ∈ (fun b => origin L x + b) ⁻¹' ((baseChart L x).target ∩
      (baseChart L x).symm ⁻¹' (atlas K).sheet (path L x))) (a : B) :
    ContDiffAt ℝ ∞ (fun t => α t a) s := by
  let T := HamiltonianAction.action G E Y V
  have hi : Function.Injective T := fundamental_injective (faithful_action L)
  let Xs := fun t => T (α t a)
  obtain ⟨g,hg,he⟩ := SmoothFrameLifts.exists_lift T Xs s
    (Eventually.of_forall fun t => ⟨α t a,rfl⟩)
    (fundamental_smooth L H₀ x ha s ⟨hs,Metric.mem_ball_self zero_lt_one⟩ a)
  exact (contMDiffAt_iff_contDiffAt.mp hg).congr_of_eventuallyEq (he.mono fun t ht => hi ht)

end Axes
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
