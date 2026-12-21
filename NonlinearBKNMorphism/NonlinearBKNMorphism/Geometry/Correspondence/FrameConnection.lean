import NonlinearBKNMorphism.Geometry.Correspondence.CartanCharts
import NonlinearBKNMorphism.Geometry.Correspondence.FramePatch
import NonlinearBKNMorphism.Geometry.Correspondence.KahlerFiberFrame

/-!
# From local horizontal lifts to the compact connection

The connection charts and the Cartan charts are read from the same
compact frame. The assembled metric and local operators therefore
use the same coefficients on every slice.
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

@[instance_reducible] private def fromFrameQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance fromFrameAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  fromFrameQuotient _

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

/-- The two lift formulae in a single compact gauge. -/
structure LocalConnection (r : S) where
  P : FramePatch L form H r
  M : B → B →L[ℝ] Z
  ψ : B → B →L[ℝ] Z
  smooth : ∀ b ∈ P.U, ContDiffAt ℝ ∞ M b
  smoothψ : ∀ b ∈ P.U, ContDiffAt ℝ ∞ ψ b
  horizontal : ∀ i : Y, ∀ z ∈ (P.chart i).target, ∀ a : B,
    D A A (P.chart i).symm z (a,chartField K₀ Z (chartAt V i) z.2 (M z.1 a)) =
      R.lift ((P.chart i).symm z) (D B B (chartAt B r).symm z.1 a)
  flat : ∀ i : Y, ∀ z ∈ (P.chart i).target, ∀ a : B,
    D A A (P.chart i).symm z ((a,chartField K₀ Z (chartAt V i) z.2 (M z.1 a)) +
      (0,Complex.I • chartField K₀ Z (chartAt V i) z.2 (ψ z.1 a))) =
        (realConnection L).lift ((P.chart i).symm z) (D B B (chartAt B r).symm z.1 a)
  curvature : ∀ s ∈ P.base, ∀ a b : B,
    (R.curvature a b).val (P.sectionAt eqv s) =
      FiberFrame.curvature (commutator K₀) M (chartAt B r s)
        (D B B (chartAt B r) s a) (D B B (chartAt B r) s b)

namespace LocalConnection
variable {R} {r : K.S.carrier} (d : R.LocalConnection r)

theorem axis {s : S} (hs : s ∈ (chartAt B r).source) (a : B) :
    D B B (chartAt B r).symm (chartAt B r s) (D B B (chartAt B r) s a) = a := by
  let e := chartAt B r
  have he : e.symm ∘ e =ᶠ[𝓝 s] id :=
    (e.open_source.eventually_mem hs).mono fun _ h => e.left_inv h
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp _ ((mdifferentiable_chart _).symm.mdifferentiableAt (e.map_source hs))
    ((mdifferentiable_chart _).mdifferentiableAt hs),mfderiv_id] at hd
  exact DFunLike.congr_fun hd a

omit [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z] in
theorem second (i : Y) {x : X} (hx : x ∈ (d.P.chart i).source) (a : B) :
    (D A A (d.P.chart i) x (R.lift x a)).2 = chartField K₀ Z (chartAt V i) (d.P.chart i x).2
      (d.M (d.P.chart i x).1 (D B B (chartAt B r) ((bundleP).f x) a)) := by
  let b := D B B (chartAt B r) ((bundleP).f x) a
  have hs := d.horizontal i _ ((d.P.chart i).map_source hx) b
  have he : D B B (chartAt B r).symm (d.P.chart i x).1 b = a := axis hx.1.1 a
  rw [(d.P.chart i).left_inv hx,he] at hs
  rw [← hs,d.P.inverse_deriv i hx]

variable [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

/-- The associated connection chart, using the actual fibre tensor. -/
def chart (i : Y) : Chart R.associated :=
  Chart.ofKahler («Y» := L.Y) R.associated h R.model i (d.P.chart i) (d.P.sectionAt eqv)
    d.M (fun x => D B B (chartAt B r) ((bundleP).f x))
    (d.P.chart_smooth i) (d.P.chart_inv_smooth i) (d.P.section_projects eqv)
    (fun _ hx => d.P.represents eqv i hx) (fun _ hx z _ => d.P.slice i hx z)
    (fun _ hz => hz.2) (fun _ hx => d.smooth _ hx.1.2)
    (fun _ hx => d.P.first i hx) (fun _ hx => d.second i hx)
    (fun _ hx a b => congrArg (HamiltonianAction.action K₀ Z Y V)
      (d.curvature _ hx.1 a b))

end LocalConnection

/-- Local gauges around all base points, expressed in any base chart. -/
def HasLocalConnection : Prop :=
  ∀ r s : S, s ∈ (chartAt B r).source → ∃ d : R.LocalConnection r, s ∈ d.P.base

namespace HasLocalConnection
variable {R} (g : R.HasLocalConnection)

include g in
theorem cartan (c : Chart.Cover R.associated) : R.CartanCharts h c := by
  intro r a s hs
  obtain ⟨d,hd⟩ := g r s hs
  refine ⟨d.P.e,fun b => d.M b a,fun b => d.ψ b a,d.P.smoothAt hd,
    (d.smooth _ hd.2).clm_apply contDiffAt_const,
    (d.smoothψ _ hd.2).clm_apply contDiffAt_const,?_⟩
  intro y
  have ht : (chartAt B r s,chartAt V y y) ∈ (d.P.chart y).target :=
    ⟨hd.2,(chartAt V y).map_source (mem_chart_source _ _)⟩
  filter_upwards [(d.P.chart y).open_target.eventually_mem ht] with z hz
  have he : chartAt B r ((bundleP).f ((d.P.chart y).symm z)) = z.1 := by
    change chartAt B r ((bundleP).f (FrameAt.coords d.P.e r y z)) = _
    rw [d.P.coord_project,(chartAt B r).right_inv (d.P.target hz.1)]
  have hm := d.horizontal y z hz a
  have hf := d.flat y z hz a
  have ht' : D B B (chartAt B r).symm z.1 a = baseAxis r a ((bundleP).f ((d.P.chart y).symm z)) := by
    unfold baseAxis
    rw [he]
  rw [ht'] at hm hf
  exact ⟨d.P.coords_smooth y z hz.1 hz.2,hm,hf⟩

variable [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

def cover : Chart.Cover R.associated where
  atPoint x := by
    let s := (bundleP).f x
    let d := (g s s (mem_chart_source _ _)).choose
    exact d.chart h (FrameAt.read d.P.e x)
  mem x := by
    let s := (bundleP).f x
    let d := (g s s (mem_chart_source _ _)).choose
    exact d.P.center (x := x) (g s s (mem_chart_source _ _)).choose_spec

end HasLocalConnection
end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
