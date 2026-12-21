import NonlinearBKNMorphism.Geometry.Correspondence.FrameMotion
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeTransition
import NonlinearBKNMorphism.Geometry.Correspondence.TangentDual

/-!
# The dual connection of a smoothly represented reduction

It suffices for the Kähler orbit to have local smooth representatives.
No compatibility of these choices with the principal charts or with
deck transformations is required. Their compact transitions recover
tangency, hence flatness of the dual connection.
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

@[instance_reducible] private def smoothReductionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance smoothReductionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  smoothReductionQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]

/-- Smoothness of the orbit-valued map in the sense of local lifts. -/
def SmoothRepresentatives (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, (s,(0 : V)) ∈ Axes.domain L x →
    ∃ g : B → G, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g s ∧
      ∀ᶠ t in 𝓝 s, g t • form = HarmonicReduction.family form H (Axes.slicePath L x t)

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

variable (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c

local notation "D₀" => realConnection L

open GeometricData Axes

open PrincipalEquations LocalField
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle

variable (hc : R.CartanCharts h c)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]

section Tangency

variable [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

omit [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [FiniteDimensional ℂ E] in
theorem tangent_of_principal (hp : R.PrincipalCharts h c)
    (x : X) (g : B → G) (t a : B) (ht : (t,(0 : V)) ∈ domain L x)
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t)
    (hr : ∀ᶠ u in 𝓝 t, g u • form = HarmonicReduction.family form H (slicePath L x u)) :
    R.TangentAt h c x g t a := by
  let r := (bundleP).f x
  let s := endpoint (slicePath L x t)
  have hs : s ∈ (chartAt B r).source := by
    rw [show s = _ from FrameAt.endpoint_slice x ht]
    exact (baseChart L x).map_target ht.1.1
  have hc : chartAt B r s = Axes.origin L x + t := FrameAt.slice_center x ht
  obtain ⟨e,α,he,_,hu⟩ := hp r a s hs
  obtain ⟨k,l,h₀,hk,hq,hv⟩ := FrameAt.relative_position (Z := Z) eqv x e g t ht he hg hr
  let b := α (Axes.origin L x + t)
  let d := b - D B Z k t a
  let m := adjoint Z l⁻¹ d
  refine ⟨m,?_⟩
  intro y
  let z := l • y
  let q := fun u => (atlas K).point L (slicePath L x u) (g u • y)
  let w := (Axes.origin L x + t,chartAt V z z)
  let f := FrameAt.coords e r z
  have hq' : ∀ᶠ u in 𝓝 t, q u = (e (endpoint (slicePath L x u))).eval ((k u)⁻¹ • z) :=
    hq.mono fun _ h => h y
  have htq : f w = q t := by
    have h₁ : q t = (e s).eval ((k t)⁻¹ • z) := hq'.self_of_nhds
    rw [h₀,inv_one,one_smul] at h₁
    have h₂ := FrameAt.center e hs z
    rw [hc] at h₂
    exact h₂.trans h₁.symm
  have h' := (hu z).self_of_nhds
  rw [hc] at h'
  have hu' : MovingAction.field K₀ z a α w = (a,fundamental K₀ Z V z b) :=
    Prod.ext rfl (MovingAction.at_center K₀ z b)
  have hh : D A A f w (a,fundamental K₀ Z V z b) =
      (show A from lifts (P := bundleP) H₀ r a (q t)) := by
    rw [← hu']
    have h₁ : D A A f w (MovingAction.field K₀ z a α w) = horizontalAxis H₀ r a (f w) := h'.2
    rw [htq] at h₁
    change _ = horizontalAxis H₀ r (axisCoord r a) (q t)
    rw [axis_id]
    exact h₁
  have hh' := FrameAt.motion_lift e x t a ht z H₀ k b hk h₀ q hq' h'.1 hh
  have hm : D V V (fun u : Y => l • u) y (fundamental K₀ Z V y m) =
      fundamental K₀ Z V z d := by
    rw [← action_adjoint,show adjoint Z l m = d by
      unfold m
      rw [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply]]
  have h₃ := hv y (fundamental K₀ Z V y m)
  rw [hm] at h₃
  exact hh'.trans (congrArg (D B A q t a + ·) h₃.symm)

omit [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [FiniteDimensional ℂ E] in
theorem tangent_gauge (hp : R.PrincipalCharts h c) (hs : SmoothRepresentatives L form H E) :
    R.TangentGauge h c E := by
  intro x s ht
  obtain ⟨g,hg,hf⟩ := hs x s ht
  refine ⟨g,hg,?_⟩
  have hd : ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hg.of_le (by simp))).mono fun _ h => h.mdifferentiableAt (by simp)
  have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  filter_upwards [hd,hf.eventually_nhds,ho.continuousAt.eventually
    ((domain L x).isOpen.eventually_mem ht)] with t hd hh ht
  exact ⟨hh.self_of_nhds,fun a => R.tangent_of_principal h c hp x g t a ht hd hh⟩

end Tangency

theorem dualFlat_of_smooth
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hs : SmoothRepresentatives L form H E) : R.DualFlat h c hc E := by
  let _ := smoothGroupAction L hcoord
  let _ := smoothSubgroupAction L hcoord (stabilizer L form) hH
  exact R.dualFlat_of_tangent h c hc hcoord hH hr
    (R.tangent_gauge h c (hc.principal _ _ _) hs)

/-- The dual curvature condition follows from smooth representatives
and the Cartan charts. -/
def splittingOfSmoothReduction
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hs : SmoothRepresentatives L form H E)
    (hp : R.Pluriharmonic h c hc E) : Splitting.{u,u} L :=
  R.splittingOfMatrix h c hc hcoord hH hr (R.dualFlat_of_smooth h c hc hcoord hH hr hs) hp

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
