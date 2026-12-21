import NonlinearBKNMorphism.Geometry.Correspondence.AtlasDomain
import NonlinearBKNMorphism.Geometry.Correspondence.SaturatedCoordinates

/-!
# Adapted families over arbitrary connected fibers

A smooth complex atlas for the total complex structure suffices.
For positive fiber dimension the construction uses the local charts at
every point of nearby fibers. In dimension zero a connected fiber is
a single point and one can use the finite construction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {J : TotalJ P}

local instance atlasBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance atlasRealBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IR" => 𝓘(ℝ,B × V)
local notation "IC" => 𝓘(ℂ,B × V)


omit [T2Space S] [SecondCountableTopology S] in
private theorem center_axis_id (s : S) (v : B) : axisCoord s v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) v

theorem adapted_positive [Nontrivial V] (A : BaseCover J) (hA : A.toCover.Smooth)
    (H : RealConnection B V P.f) (x : X) :
    ∃ (U : Opens E) (ι : Type v) (q : AdaptedCoordinates (P := P) H x U ι),
      ∀ i t, t ∈ U → ∀ a : E, D E E (q.charts.p i) t (Complex.I • a) =
        J.endomorphism (q.charts.p i t) (D E E (q.charts.p i) t a) := by
  let s := P.f x
  obtain ⟨L,U,h0,hU,h⟩ := LocalAtlas.common_domain A hA x
  let inRegion := fun y : X => P.f y ∈ (chartAt B s).source ∧
    chartAt B s (P.f y) - chartAt B s s ∈ L
  let ι := {y : X // inRegion y}
  choose p hp hr hc ht using (fun y : ι => h y.val y.property.1 y.property.2)
  let c : ChartFamily E X U ι :=
    { p := p
      mem := fun i => (hp i).subset
      smooth := fun i => (hr i).2.1
      smooth_inv := fun i => (hr i).inv }
  have covers (y : X) : c.Covers y ↔ inRegion y := by
    constructor
    · rintro ⟨i,t,hu,rfl⟩
      obtain ⟨h₁,h₂,_⟩ := hc i t hu
      refine ⟨h₁,?_⟩
      change chartAt B (P.f x) (P.f (p i t)) - chartAt B (P.f x) (P.f x) ∈ L
      rw [h₂,add_sub_cancel_left]
      exact hU t hu
    · intro hy
      exact ⟨⟨y,hy⟩,ht ⟨y,hy⟩⟩
  have center : c.Covers x := (covers x).mpr ⟨mem_chart_source _ _,by simpa [s] using h0⟩
  have region (y : X) (hy : c.Covers y) : P.f y ∈ (chartAt B s).source :=
    ((covers y).mp hy).1
  have sat (y : X) (hy : c.Covers y) (z : X) (he : P.f z = P.f y) : c.Covers z := by
    rw [covers]
    unfold inRegion
    rw [he]
    exact (covers y).mp hy
  have adapt (i : ι) (t : E) (hu : t ∈ U) :
      chartAt B s (P.f (c.p i t)) = chartAt B s s + axisCoord s t.1 := by
    rw [center_axis_id]
    exact (hc i t hu).2.1
  have hol (i : ι) (t : E) (hu : t ∈ U) (a : E) :
      D E E (c.p i) t (Complex.I • a) =
        J.endomorphism (c.p i t) (D E E (c.p i) t a) := (hc i t hu).2.2 a
  exact ⟨U,ι,⟨c,center,region,sat,adapt,
    vertical_of_complex (J := J) H s c region adapt hol⟩,hol⟩

omit [NormedSpace ℂ V] [SecondCountableTopology Y] [T2Space Y] [FiniteDimensional ℝ V]
  [IsManifold 𝓘(ℝ,V) ∞ Y] in
private theorem compact_point_fiber [PreconnectedSpace Y] [Subsingleton V] :
    CompactSpace Y := by
  have : DiscreteTopology Y := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    let e := chartAt V y
    have hy : y ∈ e.source := mem_chart_source _ _
    have he : e.source = {y} := by
      ext z
      exact ⟨fun hz => e.injOn hz hy (Subsingleton.elim _ _),
        fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
    exact he ▸ e.open_source
  have : Subsingleton Y :=
    ⟨fun x y => isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y)⟩
  infer_instance

theorem adapted_connected [PreconnectedSpace Y] (A : BaseCover J) (hA : A.toCover.Smooth)
    (H : RealConnection B V P.f) (x : X) :
    ∃ (U : Opens E) (ι : Type v) (q : AdaptedCoordinates (P := P) H x U ι),
      ∀ i t, t ∈ U → ∀ a : E, D E E (q.charts.p i) t (Complex.I • a) =
        J.endomorphism (q.charts.p i t) (D E E (q.charts.p i) t a) := by
  by_cases h : Nontrivial V
  · exact adapted_positive A hA H x
  have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
  have : CompactSpace Y := compact_point_fiber (V := V)
  obtain ⟨n,r,_,q,hq,_⟩ := adapted_of_proper_complex A hA (proper_of_compact P) H x
  let c : ChartFamily E X (productBall B V r) (ULift.{v} (Fin n)) :=
    { p := fun i => q.charts.p i.down
      mem := fun i => q.charts.mem i.down
      smooth := fun i => q.charts.smooth i.down
      smooth_inv := fun i => q.charts.smooth_inv i.down }
  have he (y : X) : c.Covers y ↔ q.charts.Covers y :=
    ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩
  refine ⟨_,_,⟨c,(he x).mpr q.center,fun y hy => q.region y ((he y).mp hy),?_,
    fun i => q.adapt i.down,fun i => q.hol i.down⟩,fun i => hq i.down⟩
  exact fun y hy z hz => (he z).mpr (q.saturated y ((he y).mp hy) z hz)

/-- Smoothness and integrability supply a family with a common domain
inRegion each saturated neighborhood. No compactness of the fibers is required. -/
theorem adapted_of_cover [PreconnectedSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    {C : Cover J.endomorphism F} (hC : C.Smooth) (H : RealConnection B V P.f) :
    ∃ (U : X → Opens E) (ι : X → Type v)
      (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)),
      ∀ x i t, t ∈ U x → ∀ a : E, D E E ((q x).charts.p i) t (Complex.I • a) =
        J.endomorphism ((q x).charts.p i t) (D E E ((q x).charts.p i) t a) := by
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨A,hA⟩ := baseCover_exists C
  choose U ι q h using adapted_connected A (hA hC) H
  exact ⟨U,ι,q,h⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
