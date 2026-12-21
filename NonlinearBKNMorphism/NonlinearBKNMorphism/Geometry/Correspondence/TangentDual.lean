import NonlinearBKNMorphism.Geometry.Correspondence.ReductionCartan
import NonlinearBKNMorphism.Geometry.Correspondence.FlatSliceDerivative
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAction

/-!
# Horizontal transport in a compact frame

Tangency of the horizontal lift to the compact reduction identifies
the coefficient of the connection in a moving frame. Together with
the rotated displacement this proves the Cartan formula and the
flatness of the dual connection.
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

@[instance_reducible] private def tangentGaugeQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance tangentGaugeAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  tangentGaugeQuotient _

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

/-- In the moving frame, the vertical component of the horizontal
lift is a fundamental vector field of the compact group. -/
def TangentAt (x : X) (g : B → G) (t a : B) : Prop :=
  ∃ k : Z, ∀ y : Y,
    let p := slicePath L x t
    let q (s : B) := (atlas K).point L (slicePath L x s) (g s • y)
    let v := D V V (fun z : Y => g t • z) y (fundamental K₀ Z V y k)
    (show A from lifts (P := bundleP) H₀ ((bundleP).f x) a (q t)) =
      D B A q t a + (show A from ((dev).vf p (g t • y) v).val)

/-- Local smooth representatives along which the compact reduction
is tangent to horizontal transport. -/
def TangentGauge (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, (s,(0 : V)) ∈ domain L x →
    ∃ g : B → G, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g s ∧
      ∀ᶠ t in 𝓝 s, g t • form = HarmonicReduction.family form H (slicePath L x t) ∧
        ∀ a, R.TangentAt h c x g t a

variable [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

omit [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] in
theorem tangent_formula
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (x : X) (g : B → G) (t a : B) (ht : (t,(0 : V)) ∈ domain L x)
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t)
    (hr : R.TangentAt h c x g t a) :
    ∃ k : Z, R.flatForm h c hc x t a (E := E) =
      compactAdjoint (form := form) (g t) k - adjoint E (g t) (gaugeForm E g t a) := by
  obtain ⟨k,hk⟩ := hr
  refine ⟨k,?_⟩
  apply fundamental_injective (E := E) («V» := V) (faithful_action L)
  funext z
  obtain ⟨y,rfl⟩ : ∃ y : Y, g t • y = z := ⟨(g t)⁻¹ • z,smul_inv_smul _ _⟩
  let p := slicePath L x t
  let q (s : B) := (atlas K).point L (slicePath L x s) (g s • y)
  let F := fundamental G E V (g t • y)
  let T := D V A ((atlas K).point L p) (g t • y)
  let f (s : B) := g s • y
  let Kd := D V V (fun z : Y => g t • z) y
  let w := gaugeForm E g t a
  have hf : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V) f t := by
    have hy : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (fun _ : G => y) := contMDiff_const
    have ho : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (fun r : G => r • y) := contMDiff_id.smul hy
    exact (ho.mdifferentiable (by simp) _).comp t hg
  have hd : D B V f t a = -Kd (fundamental G E V y w) := by
    have he := gauge_action_deriv («V» := V) hg (f := fun _ => y) mdifferentiableAt_const a
    have hz : D B V (fun _ : B => y) t a = 0 := by
      simp [D,mfderiv_const]
      rfl
    rw [hz,zero_sub,map_neg] at he
    exact he
  have he : (show A from lifts (P := bundleP) H₀ ((bundleP).f x) a (q t)) -
      (show A from lifts (P := bundleP) D₀ ((bundleP).f x) a (q t)) =
        T (F (R.flatForm h c hc x t a)) := R.in_flat_frame h c hc hi horb x t ht.1 (g t • y) a
  have hv : (show A from lifts (P := bundleP) H₀ ((bundleP).f x) a (q t)) =
      D B A q t a + T (Kd (fundamental K₀ Z V y k)) := hk y
  have hl : D B A q t a = (show A from lifts (P := bundleP) D₀ ((bundleP).f x) a (q t)) +
      T (D B V f t a) := slice_derivative L x ht hf a
  apply (dev).vf_injective p (g t • y)
  apply Subtype.ext
  change T (F (R.flatForm h c hc x t a)) =
    T (F (compactAdjoint (form := form) (g t) k - adjoint E (g t) w))
  rw [← he,hv,hl,hd,map_neg,map_sub F,map_sub T]
  unfold F Kd
  rw [adjoint_fundamental hi,action_adjoint]
  abel

omit [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem dualFlat_of_tangent
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (ht : R.TangentGauge h c E) : R.DualFlat h c hc E := by
  let _ := smoothGroupAction L hcoord
  let _ := smoothSubgroupAction L hcoord (stabilizer L form) hH
  have hk := compact_conjugation hcoord hH hr
  have hi := hH.mdifferentiable (by simp) 1
  have horb := inverseOrbitHol L hcoord
  intro x s hs
  have h₀ : (s,(0 : V)) ∈ domain L x := ⟨hs,Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨g,hg,he⟩ := ht x s h₀
  have hC : IsBilinearMap ℂ (commutator G (L := E)) := commutator_bilinear
  have hσ : ∀ a b, hk.realLinear (commutator G a b) =
      commutator G (hk.realLinear a) (hk.realLinear b) :=
    hk.bracket hC (map_range_closed (stabilizer L form).subtype hH)
  apply dual_flat hk.realLinear hσ hg
  · have ha := R.in_flat_frame h c hc hi horb x
    exact fun a => (smooth_in_flat_frame L H₀ x ha s hs a).differentiableAt (by simp)
  have hd : ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hg.of_le (by simp))).mono fun _ h => h.mdifferentiableAt (by simp)
  have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
  filter_upwards [he,hd,ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem h₀)]
    with t hh hd ht
  intro a
  obtain ⟨k,hk'⟩ := R.tangent_formula h c hc hi horb x g t a ht hd (hh.2 a)
  exact R.cartan_formula h c hc hi horb hk x t a g hh.1 k hk'

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
