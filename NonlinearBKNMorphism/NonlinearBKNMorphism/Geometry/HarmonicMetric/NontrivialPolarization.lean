import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedFamily
import NonlinearBKNMorphism.Geometry.HarmonicMetric.AssociatedModelDegree

/-!
# Nontriviality of a polarization in positive fiber dimension

No real primitive can exist on the total space if the pullback to
one compact nonempty fiber is a Kähler class.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential
open Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff

variable {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) 1 Y] [SecondCountableTopology Y] [T2Space Y] [CompactSpace Y]
  [Nonempty Y] [Nontrivial E]
  {Ω : TwoForm E Y} (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

include hΩ in
theorem not_exact : ¬ ExactTwo Ω := by
  intro h
  have he := exact_constant_trace Ω hΩ h.closed h hΩ.2.1
    (fun p q => (tr_self Ω hΩ p).trans (tr_self Ω hΩ q).symm)
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have hp : 0 < val Ω y ![v,Complex.I • v] := hΩ.2.2 ⟨y,v⟩ hv
  rw [he] at hp
  exact lt_irrefl _ (show (0 : ℝ) < 0 from hp)

include hΩ in
theorem class_not_exact {α : TwoForm E Y} (h : ExactTwo (Ω - α)) : ¬ ExactTwo α := by
  intro he
  have heq : Ω - α - (-1 : ℝ) • α = Ω := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    change val Ω y v - val α y v - (-1 : ℝ) * val α y v = val Ω y v
    ring
  exact not_exact hΩ (heq ▸ h.sub (he.smul (-1)))

end NonlinearBKNMorphism.Polarized.Potential

open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance polarObstructDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X] (g : FiberwiseKahlerMetric P)
  (K : Bochner.Line.Atlas (B × E) X)

local notation "ρ" => Bochner.Line.Atlas.c₁ (detAtlas C hC hD g)
local notation "j" => inc C hC hD
local notation "tangentMap" => tangent C hC hD


variable [Nonempty S] [CompactSpace Y] [Nontrivial E]

theorem nonzero_polarization (hs : FiberwiseCscK C hC hD g K) :
    ¬ ExactTwo K.c₁ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨x,hx⟩ := P.surjective s
  let _ : Nonempty (Fiber C hC hD s) := ⟨(⟨x,hx⟩ : {z : X // P.f z = s})⟩
  obtain ⟨ωF,hωF,_,_,hclass,_⟩ := hs s
  exact fun h => class_not_exact hωF hclass (h.pull (Slices.smooth C hC hD s))

theorem nonzero_extension (hs : FiberwiseCscK C hC hD g K) {η : TwoForm A X}
    (hr : ∀ (x : X) (v w : verticalSpace B E P.f x),
      val η x ![v.val,w.val] = g.omegaRel.form x v w) : ¬ ExactTwo η := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨x,hx⟩ := P.surjective s
  let _ : Nonempty (Fiber C hC hD s) := ⟨(⟨x,hx⟩ : {z : X // P.f z = s})⟩
  obtain ⟨ωF,hωF,_,hres,_⟩ := hs s
  have he : pullTwo E (j s) η = ωF := by
    funext y
    change val (pullTwo E (j s) η) y = val ωF y
    apply two_ext
    intro a b
    exact (val_pull (j s) η y a b).trans
      ((hr (j s y) (tangentMap s y a) (tangentMap s y b)).trans (hres y a b).symm)
  intro h
  exact not_exact hωF (he ▸ h.pull (Slices.smooth C hC hD s))

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric

namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E



variable [Nonempty S.carrier] [CompactSpace Y] [Nonempty Y] [Nontrivial E]
  {Ω : TwoForm E Y} {η : TwoForm (S.model × E) X}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
    [IsManifold 𝓘(ℝ,E) ∞ Y] in
theorem nonzero_restriction (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)
    (hr : Restricts Q i Ω η) : ¬ ExactTwo η := by
  obtain ⟨s⟩ := ‹Nonempty S.carrier›
  obtain ⟨_,r,_,_,_,_,_⟩ := i.bundle.frames s
  let f := fun y => Q.q (i.inc (r s),y)
  have hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,A) f :=
    fun y => (secondAxis (Q.holQ (i.inc (r s),y))).1
  have he : pullTwo E f η = Ω := by
    funext y
    change val (pullTwo E f η) y = val Ω y
    apply two_ext
    intro a b
    exact (val_pull f η y a b).trans (hr (r s) y a b)
  intro h
  exact Potential.not_exact hΩ (he ▸ h.pull (smooth_of_complex (holomorphic_smooth hf)))

end NonlinearBKNMorphism.Polarized.Principal

