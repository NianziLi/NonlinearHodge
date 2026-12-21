import NonlinearBKNMorphism.Geometry.Correspondence.StableAxes
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFramed

/-! Stability of a restricted smooth domain for Lemma 5.25. No Hamiltonian
primitive or parallelism equation is needed. -/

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
local instance fgStabModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance fgStabModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance fgStabSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fgStabSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs VectorField GeometricData

variable (m : FiberComoment B V P.f) (H : RealConnection B V P.f)
    {g : FiberwiseKahlerMetric P}
local notation "μ" => comoment P p m hp
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g

theorem stable_generated (hp₀ : StableDomain (P := P) H m)
    (gen : LocallyGenerated P p hp m) :
    letI := atlas P p hp
    letI := manifold P p hp
    StableDomain (P := Q) L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r a A ha t ht
  let y := t.val.1
  let s := p y
  have hs : p y ∈ (chartAt B s).source := mem_chart_source _ _
  have hx : P.f t.val.2 ∈ (chartAt B s).source := by rw [← t.property]; exact hs
  obtain ⟨d⟩ := gen r A ha y ht
  let u := movedAxis (B := B) p r s a
  let G := axisFamily P H s
  let U := horizontalAxis L r a
  have hv (z : C) (_ : π₁ z ∈ (chartAt D r).source) :
      realD E D π₁ z (U z) = baseAxis r a (π₁ z) := (L).right _ _
  have hu : ∀ᶠ z in 𝓝 y, ∀ w : C, π₁ w = z → realD E (B × V) π₂ w (U w) = G w.val.2 (u z) := by
    filter_upwards [(hp y).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hs)]
      with z hz
    intro w hw
    subst z
    exact axis_forget P p hp H (t := w) hz a
  have hm := movedAxis_smooth p hp (r := r) (s := s) (y := y) ht hs a
  obtain ⟨hv',he⟩ := d.bracket U G u r a ht hm
    (fun x h b => horizontal_smooth (P := P) (K := H) (r := s) (x := x)
      (by rw [h]; exact hs) b) ha
    (fun z hz => horizontal_smooth (P := Q) (K := L) (r := r) (x := z)
      (by change π₁ z ∈ _; rw [hz]; exact ht) a)
    hu hv
  let w := realD D (Fin d.n → ℝ) d.coeff y (baseAxis r a y)
  let Z := fun x => d.family x w
  let V₀ := fun x => d.family x (d.coeff y)
  let T := mlieBracket IX (horizontalAxis H s (u y)) V₀
  have hm₁ : FiberComoment.along P.f Z (P.f t.val.2) ∈ m.space (P.f t.val.2) :=
    (d.admissible w t.val.2 hx).2
  have hd := hp₀ s (u y) V₀ (d.admissible (d.coeff y)) t.val.2 hx
  have hm₂ : FiberComoment.along P.f T (P.f t.val.2) ∈ m.space (P.f t.val.2) := hd
  have hm₃ : FiberComoment.along P.f (fun x => Z x + T x) (P.f t.val.2) ∈ m.space (P.f t.val.2) :=
    (m.space (P.f t.val.2)).add_mem hm₁ hm₂
  obtain ⟨k,_⟩ := transport_value (P := P) (p := p) (hp := hp) (m := m)
    t _ hm₃ (mlieBracket IE U A) hv' he
  exact k

theorem framed_stable (h : Framed P m) (hS : StableDomain (P := P) H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    StableDomain (P := Q) L μ :=
  stable_generated P p hp m H hS (h.generated P p hp m)


include H in
/-- Smoothness, the vertical equation and equivariance pass to a restricted
domain whose bundle admits smooth local frames. -/
theorem framed_vertical (h : Framed P m) (hv : RelativeLaw g m) (he : Equivariant g m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) g₁ μ ∧ Equivariant (P := Q) g₁ μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have gen := h.generated P p hp m
  exact ⟨vertical_generated P p hp m hv gen,
    equivariant_iff_fiber.mpr (equivariant_generated P p hp m H (equivariant_iff_fiber.mp he) gen)⟩

theorem framed_parallel_law (h : Framed P m) (hv : RelativeLaw g m) (ha : m.Parallel H) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).Parallel L :=
  parallel_generated P p hp m H hv ha (h.generated P p hp m)

end NonlinearBKNMorphism.Subfibrations.Cartesian
