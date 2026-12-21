import NonlinearBKNMorphism.Geometry.Correspondence.SheetGaugeLift
import NonlinearBKNMorphism.Geometry.Correspondence.SheetGaugeMotion
import NonlinearBKNMorphism.Geometry.Correspondence.SheetGaugeCurvature

/-!
# From a compact reduction to geometric connection data

Both the lift and its curvature are intrinsic to the reduction.
The local complex chart on the fibre is arbitrary. The model moment
map and the equivariant reduction supply all remaining bundle data.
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


open Filter Global Hamiltonian
open GeometricData Sections
variable [Nonempty L.Y.carrier]
open NzLean.DifferentialGeometry.Lemma232

@[instance_reducible] private def sheetReductionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance sheetReductionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  sheetReductionQuotient _

set_option maxHeartbeats 900000


variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]


namespace SheetGauge
variable {L form H E} (d : SheetGauge L form H E)
open FiberFrame

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]

    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [CompactSpace (stabilizer L form)] [T2Space L.G.Points]
    [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

local notation "jK" => Subgroup.subtype (stabilizer L form)

variable (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)
    (hc : ∀ s : K.S.carrier, ∃ d : SheetGauge L form H E, s ∈ d.U)
    (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (stabilizer L form).subtype)
    (hi : Function.Injective (D Z E (stabilizer L form).subtype 1))
    (σ : CompactConjugation (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap))


variable (act : HamiltonianAction (stabilizer L form) Z L.Y.carrier L.Y.model)
    (model : ∀ y v w, act.form y v w = (form.eval (y,v,w)).im)
    (horb : ∀ y : L.Y.carrier, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,L.Y.model)
      (fun g : L.G.Points => g⁻¹ • y))

def data : ReductionData L form H eqv (Z := Z) where
  action := act
  model := model
  lift := lift hc hi σ
  split := lift_split hc hi σ
  curvature := curvature eqv hc hj hi σ


def localConnection (r : S) :
    (data eqv hc hj hi σ act model).LocalConnection r where
  P := d.patch r
  M := GaugeParts.M hi σ (d.representative r)
  ψ := GaugeParts.ψ hi σ (d.representative r)
  smooth _ hb := GaugeParts.M_smooth hi σ (d.smooth_rep hb)
  smoothψ _ hb := GaugeParts.ψ_smooth hi σ (d.smooth_rep hb)
  horizontal i z hz a := by
    have hs : (chartAt B r).symm z.1 ∈ d.U := hz.1.2
    exact (d.compact_local hj hi σ horb i hz a).trans
      (d.lift_at eqv hc hj hi σ hs ((chartAt V i).symm z.2) _).symm
  flat i z hz a := d.flat_local hj hi σ horb i hz a
  curvature s hs := d.curvature_at eqv hc hj hi σ r s hs

include horb in
theorem hasLocalConnection :
    (data eqv hc hj hi σ act model).HasLocalConnection := by
  intro r s hs
  obtain ⟨q,hq⟩ := hc s
  exact ⟨q.localConnection eqv hc hj hi σ act model horb r,q.patch_base.mpr ⟨hs,hq⟩⟩

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
