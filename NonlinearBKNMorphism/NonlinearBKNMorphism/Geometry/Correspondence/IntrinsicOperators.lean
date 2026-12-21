import NonlinearBKNMorphism.Geometry.Correspondence.ComomentGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.StableAxes
import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorSmooth

/-!
# Independent geometric hypotheses for the two morphism identities

Relative holomorphicity can be supplied by sections of the direct image,
or by the quotient operators of two real connections. Stability of the
comoment domain and the harmonic equations put the real curvature in
that domain. No parallel equation on the potentials is used in this step.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance intrinsicOpBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicOpBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance intrinsicOpBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance intrinsicOpMeasV : MeasurableSpace V := borel V
local instance intrinsicOpMeasY : MeasurableSpace Y := borel Y
local instance intrinsicOpBorelV : BorelSpace V := ⟨rfl⟩
local instance intrinsicOpBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

open AdaptedCoordinates ConnectionFields

namespace RelativePair
variable {K : RealConnection B V P.f}

theorem of_sections
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hs : GeneratorSections P θ θbar) : RelativePair H θ θbar :=
  ⟨ha,hd,hs.smooth,generator_brackets hs⟩

theorem sections_iff : RelativePair H θ θbar ↔
    RelativeLift (RealConnection.quotientPartial P H) ∧
    Lifting (RealConnection.quotientDbar P H) ∧ GeneratorSections P θ θbar :=
  ⟨fun h => ⟨h.hpartial,h.hdbar,generator_sections (H := H) h.conjugate h.generators⟩,
    fun h => of_sections h.1 h.2.1 h.2.2⟩

variable [PreconnectedSpace Y]

theorem lifts_iff {A : AlmostConnection P} {D : QuotientDbar P}
    (ha : InducesPartial P H A) (hd : InducesDbar P H D) :
    RelativePair H θ θbar ↔ RelativeLift A ∧ Lifting D ∧ GeneratorSections P θ θbar := by
  obtain ⟨U,ι,⟨q⟩⟩ := adapted_of_bundle P H
  rw [sections_iff,← and_assoc,← and_assoc,← relative_quotients_iff q,← relative_lifts_iff q ha hd]

theorem connections_iff :
    RelativePair H (theta P H K) (thetaBar P H K) ↔
      (RelativeLift (RealConnection.quotientPartial P H) ∧
        Lifting (RealConnection.quotientDbar P H)) ∧
      (RelativeLift (RealConnection.quotientPartial P K) ∧
        Lifting (RealConnection.quotientDbar P K)) := by
  obtain ⟨U,ι,⟨q⟩⟩ := adapted_of_bundle P H
  rw [sections_iff,← and_assoc]
  refine and_congr_right fun h => ?_
  exact ((shifted_lifts_iff q (recover P H K) h.1 h.2).trans
    (relative_generators_iff_sections q (smooth_bar P H K))).symm

variable (r : RelativePair H θ θbar)
    (hD : FiberDomain θ θbar m)

def axes : Σ (U : X → Opens (B × V)) (ι : X → Type v),
    (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x) := by
  let e := adapted_of_bundle P H
  let U := e.choose
  let ι := e.choose_spec.choose
  let q := Classical.choice e.choose_spec.choose_spec
  exact ⟨U,ι,fun x => ⟨q x,(q x).relative_of_quotients r.hpartial r.hdbar,
    (q x).relative_generators r.conjugate r.generators,
    hD.admissible H r.conjugate _⟩⟩

end RelativePair

namespace HolomorphicAxes
variable {U : Opens (B × V)} {ι : Type v} {x : X}
    (a : HolomorphicAxes H θ θbar m x U ι)
    (hd : StableDomain (P := P) H m) (he : Equivariant g m)
    (h : a.coordinates.Harmonic θ θbar)

include hd he h in
theorem stable_curvature [Nontrivial V] (b c : B) :
    FiberComoment.along P.f (curvatureAxis H (P.f x) b c) (P.f x) ∈ m.space (P.f x) := by
  let q := a.coordinates
  have h₀ := a.pair.curvature_mem q.index q.mem (a.harmonic_iff.mpr h) (q.total_image he)
    (fun _ hr _ hs => ChartFamily.image_closed hr hs (q.closed he))
    (fun u _ hZ => (a.lift u).preserves (a.stable hd _) hZ)
    (fun u => ⟨_,⟨a.adapted _,_,a.gen u⟩,a.gen u⟩) b c
  obtain ⟨Z,hZ,hR⟩ := h₀
  have k := (a.lift_axis b).lie (a.lift_axis c)
  have hz : FiberComoment.along P.f (curvatureAxis H (P.f x) b c) (P.f x) =
      FiberComoment.along P.f Z (P.f x) := by
    funext y
    have hy := q.covers y.val y.property
    exact (k.recovered (b := 0) q.index q.mem hy).symm.trans (hR.recovered q.index q.mem hy)
  rw [hz]
  exact local_member _ _ hZ.1

end HolomorphicAxes

/-- Hypotheses common to the two morphism identities. -/
structure StableOperators (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) : Prop extends RelativePair H θ θbar where
  domain : FiberDomain θ θbar m
  vertical : RelativeLaw g m
  stable : StableDomain (P := P) H m
  equivariant : Equivariant g m
  flat : Linearization.RealChart.Flat (totalConnection P H θ θbar conjugate)
  pseudo : PseudoFlat H θ

namespace StableOperators
variable [PreconnectedSpace Y] (d : StableOperators g H θ θbar m)

def degree : DegreeCharts.{u,v,w,z,v} g H θ θbar V := by
  classical
  let q := d.toRelativePair.axes d.domain
  by_cases hv : Nontrivial V
  · have ha := fun x => (q.2.2 x).harmonic_of_curvatures d.flat d.pseudo
    exact DegreeCharts.of_operators q.2.2 d.stable d.equivariant
      (fun x => (q.2.2 x).stable_curvature d.stable d.equivariant (ha x)) d.vertical ha
  let _ := not_nontrivial_iff_subsingleton.mp hv
  exact DegreeCharts.of_unified (UnifiedCharts.discrete g θ θbar
    (fun x => (q.2.2 x).coordinates) m)

theorem degree_moment : d.degree.moment = m := by
  unfold degree
  dsimp only
  split
  · unfold DegreeCharts.of_operators
    split <;> rfl
  · rfl

def unified (hp : m.Parallel H) (hw : PreservesFiberForm g H) :
    UnifiedCharts.{u,v,w,z,v} g H θ θbar V :=
  let q := d.toRelativePair.axes d.domain
  UnifiedCharts.of_operators q.2.2 hp d.equivariant d.vertical hw
    (fun x => (q.2.2 x).harmonic_of_curvatures d.flat d.pseudo)

def action : SectionAction.{u,v,w,z,v} g H θ θbar d.degree.moment V where
  L := d.degree.L
  E := d.degree.E
  index := d.degree.index
  presentation := d.degree.presentation
  action := d.degree.action
  conjugate := d.degree.conjugate

theorem corrected_iff (ζ : Subfibrations.TwoForm B S) :
    Corrected d.degree.presentation Ω ζ ↔ BaseCorrection (P := P) H m Ω ζ := by
  have e := d.action.corrected_iff (Ω := Ω) ζ
  exact e.trans (iff_of_eq (congrArg (fun m' => BaseCorrection (P := P) H m' Ω ζ)
    d.degree_moment))

end StableOperators

/-- The hypotheses for the anomaly identity do not require a closed
extension of the vertical form. -/
structure ParallelOperators (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) : Prop extends RelativePair H θ θbar where
  domain : FiberDomain θ θbar m
  vertical : RelativeLaw g m
  parallel : m.Parallel H
  equivariant : Equivariant g m
  preserves : PreservesFiberForm g H
  flat : Linearization.RealChart.Flat (totalConnection P H θ θbar conjugate)
  pseudo : PseudoFlat H θ

namespace ParallelOperators
variable [PreconnectedSpace Y] (d : ParallelOperators g H θ θbar m)

omit [PreconnectedSpace Y] in
include d in
theorem stable : StableOperators g H θ θbar m :=
  ⟨d.toRelativePair,d.domain,d.vertical,stable_of_parallel d.parallel,d.equivariant,d.flat,d.pseudo⟩

def unified : UnifiedCharts.{u,v,w,z,v} g H θ θbar V :=
  d.stable.unified d.parallel d.preserves

end ParallelOperators

theorem ComomentGeometry.toParallelOperators
    (d : ComomentGeometry g H θ θbar m Ω)
    (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar d.conjugate))
    (hg : PseudoFlat H θ) :
    ParallelOperators g H θ θbar m :=
  ⟨d.toRelativePair,d.domain,d.vertical,d.parallel,d.equivariant,
    RestrictedMetric.preserves_of_closed P Ω d.smooth d.closed d.induces,hf,hg⟩

/-- Properness supplies the comoment and all its laws under preservation
of the relative form, even with no global extension. -/
theorem RelativePair.parallel_of_proper [ConnectedSpace Y]
    (r : RelativePair H θ θbar) (hp : IsProperMap P.f) (hw : PreservesFiberForm g H)
    (hm : ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈
      (RealFiber.slice P g H s).hamiltonians)
    (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar r.conjugate))
    (hg : PseudoFlat H θ) :
    ∃! m : FiberComoment B V P.f,
      FiberNormalized P g H m ∧ ParallelOperators g H θ θbar m := by
  obtain ⟨M,⟨hn,hl,ha,he⟩,_⟩ := existsUnique_proper_comoment P g H hp hw
  have hd : FiberDomain θ θbar M := by
    intro s b
    rw [hn.1]
    exact hm s b
  exact ⟨M,⟨hn,r,hd,hl,ha,equivariant_iff_fiber.mpr he,hw,hf,hg⟩,
    fun N hN => ProperAxes.unique hp hN.1 hn⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
