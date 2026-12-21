import NonlinearBKNMorphism.Geometry.Correspondence.BaireActionLift
import NonlinearBKNMorphism.Geometry.Correspondence.SheetRepresentative
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothReduction

/-!
# Dual flatness without a choice of smooth group representatives

Lift an associated frame pointwise to the group. Its inverse acts
smoothly on each fixed fiber point. A Baire argument supplies a
smooth point in each open subset of a neighborhood. The curvature
of the dual connection is continuous and is zero at all such points.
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

@[instance_reducible] private def denseReductionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance denseReductionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  denseReductionQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]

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

variable [SigmaCompactSpace L.G.Points]

omit [Nonempty L.Y.carrier] [SigmaCompactSpace L.G.Points] in
private theorem continuous_curvature {α : B → B →ₗ[ℝ] E} {s : B}
    (ha : ∀ a, ContDiffAt ℝ ∞ (fun t => α t a) s) (a b : B) :
    ContinuousAt (fun u => fderiv ℝ (fun t => α t b) u a -
      fderiv ℝ (fun t => α t a) u b + (2 : ℕ) • commutator G (α u a) (α u b)) s := by
  let C := (show IsBilinearMap ℂ (commutator G (L := E)) from commutator_bilinear).toLinearMap
  let T : E →L[ℂ] E →L[ℂ] E :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp C)
  have h₁ := ((ha b).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := a))
  have h₂ := ((ha a).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := b))
  have h₃ : ContinuousAt (fun u => T (α u a) (α u b)) s :=
    (T.continuous.continuousAt.comp (ha a).continuousAt).clm_apply (ha b).continuousAt
  simp only [two_smul]
  exact (h₁.sub h₂).add (h₃.add h₃)

theorem dualFlat_of_cartan
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form)) :
    R.DualFlat h c hc E := by
  let _ := smoothGroupAction L hcoord
  let _ := smoothSubgroupAction L hcoord (stabilizer L form) hH
  have hk := compact_conjugation hcoord hH hr
  have hi := hH.mdifferentiable (by simp) 1
  have horb := inverseOrbitHol L hcoord
  have hp := hc.principal R h c
  intro x s hs
  dsimp only
  intro a b
  let α := R.flatForm h c hc x (E := E)
  let F := fun u => fderiv ℝ (fun t => α t b) u a -
    fderiv ℝ (fun t => α t a) u b + (2 : ℕ) • commutator G (α u a) (α u b)
  change F s = 0
  have h₀ : (s,(0 : V)) ∈ domain L x := ⟨hs,Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨e,he⟩ := hp.smooth R h c (endpoint (slicePath L x s))
  obtain ⟨g,hg,hf⟩ := FrameAt.lift_frame eqv x e s h₀ he
  have ha := R.in_flat_frame h c hc hi horb x
  have hcont : ContinuousAt F s :=
    continuous_curvature (L := L) (α := α) (smooth_in_flat_frame L H₀ x ha s hs) a b
  by_contra hn
  have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  have hne : ∀ᶠ t in 𝓝 s, F t ≠ 0 := hcont.eventually (isOpen_ne.eventually_mem hn)
  have hnb := (hne.and (ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem h₀))).and hf
  obtain ⟨U,hU,hopen,hsU⟩ := mem_nhds_iff.mp hnb
  obtain ⟨u,hu,hgu⟩ := exists_contMDiffAt_of_inverse_orbits (E := E) («V» := V) (k := g)
    (faithful_action L) hopen ⟨s,hsU⟩ (fun t ht => (hU ht).2)
  have hC : IsBilinearMap ℂ (commutator G (L := E)) := commutator_bilinear
  have hσ : ∀ v w, hk.realLinear (commutator G v w) =
      commutator G (hk.realLinear v) (hk.realLinear w) :=
    hk.bracket hC (map_range_closed (stabilizer L form).subtype hH)
  apply (hU hu).1.1
  refine dual_flat hk.realLinear hσ hgu (α := α) ?_ ?_ a b
  · exact fun v => (smooth_in_flat_frame L H₀ x ha u (hU hu).1.2.1 v).differentiableAt (by simp)
  have hd : ∀ᶠ t in 𝓝 u, MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hgu.of_le (by simp))).mono fun _ h => h.mdifferentiableAt (by simp)
  filter_upwards [hd,hopen.eventually_mem hu] with t ht htU
  intro v
  have hq := R.tangent_of_principal h c hp x g t v (hU htU).1.2 ht (Eventually.of_forall hg)
  obtain ⟨k,hk'⟩ := R.tangent_formula h c hc hi horb x g t v (hU htU).1.2 ht hq
  exact R.cartan_formula h c hc hi horb hk x t v g (hg t) k hk'

def splittingOfCartan
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hp : R.Pluriharmonic h c hc E) : Splitting.{u,u} L :=
  R.splittingOfMatrix h c hc hcoord hH hr (R.dualFlat_of_cartan h c hc hcoord hH hr) hp

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
