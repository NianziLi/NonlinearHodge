import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCurvatureTesting

/-!
# Curvature equivalences on the Cartesian bundle

The pullback implications require no rank hypothesis. In the reverse
direction it suffices that the image of the regular points be dense.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance eqcModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance eqcModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance eqcSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance eqcSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.RealChart

variable (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hb : SmoothConjugateField P θbar) (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
  {r : M} {s : S}

local notation "L" => connection P p hp H
local notation "φ" => pullHiggs P p hp H θ θbar hb
local notation "ψ" => pullConjugate P p hp H θ θbar hb
local notation "u" => movedAxis (B := B) p r s

def DenseRegular (D B : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {M S : Type*}
    [TopologicalSpace M] [ChartedSpace D M] [TopologicalSpace S] [ChartedSpace B S]
    (p : M → S) : Prop :=
  Dense {s | ∃ y, p y = s ∧ Function.Surjective (realD D B p y)}

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 M] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [T2Space M] [SecondCountableTopology M]
    [T2Space S] [SecondCountableTopology S] in
theorem regular_of_submersion (hs : Function.Surjective p)
    (hr : ∀ y, Function.Surjective (realD D B p y)) :
    DenseRegular D B p := by
  intro s
  obtain ⟨y,rfl⟩ := hs s
  exact subset_closure ⟨y,rfl,hr y⟩

include hp in
omit [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S] in
theorem movedAxis_surjective {y : M} (hy : p y ∈ (chartAt B s).source)
    (hd : Function.Surjective (realD D B p y)) :
    Function.Surjective (fun c : D => movedAxis (B := B) p y s c y) := by
  intro b
  obtain ⟨v,hv⟩ := hd (baseAxis s b (p y))
  refine ⟨axisCoord y v,?_⟩
  change movedAxis (B := B) p y s (axisCoord y v) y = b
  rw [movedAxis_eq p hp hy,GeometricData.center_axis,hv]
  exact Bochner.MetricTensor.forward_chartInverse (chartAt B s)
    contMDiffOn_chart contMDiffOn_chart_symm _ hy b

include hol

theorem component_forget {t : Cartesian p P.f} (hr : t.val.1 ∈ (chartAt D r).source)
    (hs : p t.val.1 ∈ (chartAt B s).source) (k : Part) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (component Q L φ k r a b t) =
      component P H θ k s (u a t.val.1) (u b t.val.1) t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  cases k
  · exact curvature_forget P p hp H (t := t) hr hs a b
  · unfold component
    have f := curvature_forget P p hp H (t := t) hr hs
    have e := movedAxis_rotate p hp hol hr hs
    erw [map_add,map_sub,inducedJ_forget P p hp hol H,map_add,
      f a b,f (Complex.I • a) (Complex.I • b),f (Complex.I • a) b,f a (Complex.I • b),e a,e b]
    rfl
  · exact mixed_forget P p hp H θ θbar hb hol (t := t) hr hs a b
  · exact (higgs_brackets P p hp H θ θbar hb hol (t := t) hr hs a b).1

theorem vanishes_pull {k : Part} (h : vanishes P H θ k) :
    letI := atlas P p hp
    letI := manifold P p hp
    vanishes Q L φ k := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r t ht a b
  let s := p t.val.1
  have hs := mem_chart_source B s
  have hx : P.f t.val.2 ∈ (chartAt B s).source := by rw [← t.property]; exact hs
  have hv := component_vertical Q L φ (x := t) ht k a b
  have e := (component_forget P p hp H θ θbar hb hol (t := t) (r := r)
    (s := s) ht hs k a b).trans (h s t.val.2 hx _ _)
  let w : verticalSpace D V π₁ t := ⟨_,hv⟩
  have he : fiberEquiv P p hp t w = 0 := Subtype.ext e
  have hw : w = 0 := (fiberEquiv P p hp t).injective (he.trans (map_zero _).symm)
  exact congrArg Subtype.val hw

theorem vanishes_iff (hd : DenseRegular D B p) (k : Part) :
    letI := atlas P p hp
    letI := manifold P p hp
    vanishes Q L φ k ↔ vanishes P H θ k := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine ⟨fun h => component_dense P H θ hd k ?_,vanishes_pull P p hp H θ θbar hb hol⟩
  intro s x hx hs a b
  obtain ⟨y,hy,hr⟩ := hx
  let t : C := ⟨(y,x),hy⟩
  have h₀ : p y ∈ (chartAt B s).source := by rwa [hy]
  have hj := movedAxis_surjective p hp h₀ hr
  obtain ⟨a',ha⟩ := hj a
  obtain ⟨b',hb'⟩ := hj b
  have e := component_forget P p hp H θ θbar hb hol (t := t) (r := y) (s := s)
    (mem_chart_source D y) h₀ k a' b'
  have hz := h y t (mem_chart_source D y) a' b'
  erw [hz,map_zero] at e
  rw [← ha,← hb']
  exact e.symm

theorem pseudoFlat_pull (h : PseudoFlat H θ) :
    letI := atlas P p hp
    letI := manifold P p hp
    PseudoFlat (P := Q) L φ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨e,f,g⟩ := (pseudoFlat_iff_parts P H θ).mp h
  exact (pseudoFlat_iff_parts Q L φ).mpr
    ⟨vanishes_pull P p hp H θ θbar hb hol e,vanishes_pull P p hp H θ θbar hb hol f,
      vanishes_pull P p hp H θ θbar hb hol g⟩

theorem pseudoFlat_pull_iff (hd : DenseRegular D B p) :
    letI := atlas P p hp
    letI := manifold P p hp
    PseudoFlat (P := Q) L φ ↔ PseudoFlat H θ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  erw [pseudoFlat_iff_parts Q L φ,pseudoFlat_iff_parts P H θ,vanishes_iff P p hp H θ θbar hb hol hd,
    vanishes_iff P p hp H θ θbar hb hol hd,vanishes_iff P p hp H θ θbar hb hol hd]

theorem flat_pull (h : Flat (totalConnection P H θ θbar hb)) :
    letI := atlas P p hp
    letI := manifold P p hp
    Flat (totalConnection Q L φ ψ (pullConjugate_smooth P p hp H θ θbar hb)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  rw [pull_totalConnection]
  exact vanishes_pull P p hp (totalConnection P H θ θbar hb) θ θbar hb hol (k := .real) h

theorem flat_pull_iff (hd : DenseRegular D B p) :
    letI := atlas P p hp
    letI := manifold P p hp
    Flat (totalConnection Q L φ ψ (pullConjugate_smooth P p hp H θ θbar hb)) ↔
      Flat (totalConnection P H θ θbar hb) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  rw [pull_totalConnection]
  exact vanishes_iff P p hp (totalConnection P H θ θbar hb) θ θbar hb hol hd .real

end NonlinearBKNMorphism.Subfibrations.Cartesian
