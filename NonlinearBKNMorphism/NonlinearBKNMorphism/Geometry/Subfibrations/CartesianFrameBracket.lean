import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFrame

/-!
# Brackets in the pulled comoment domain

The Lie derivative of a vertical field written in local generators
contains the derivative of its base-dependent coefficients. For
brackets of two vertical fields these terms are zero.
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
local instance cmbrModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cmbrModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cmbrSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cmbrSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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

variable {P p hp} {m : FiberComoment B V P.f}

local notation "μ" => comoment P p m hp
local notation "TC" => TangentBundle IE C
local notation "TX" => TangentBundle IX X

namespace Expansion

variable {A : Cartesian p P.f → D × V} {y : M} (d : Expansion P p m hp y A)
    {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

omit [T2Space M] [SecondCountableTopology M] in
theorem bracket (U : C → E) (G : (x : X) → R →ₗ[ℝ] TangentSpace IX x)
    (u : M → R) (r : M) (a : D) (hr : y ∈ (chartAt D r).source)
    (hu : ContMDiffAt IM 𝓘(ℝ,R) ∞ u y)
    (hG : ∀ (x : X), P.f x = p y → ∀ c : R, ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,G z c⟩ : TX)) x) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).Admissible A r →
    (∀ t : C, π₁ t = y → ContMDiffAt IE (ModelWithCorners.tangent IE) ∞
      (fun z => (⟨z,U z⟩ : TC)) t) →
    (∀ᶠ z in 𝓝 y, ∀ t : C, π₁ t = z → realD E (B × V) π₂ t (U t) = G t.val.2 (u z)) →
    (∀ t : C, π₁ t ∈ (chartAt D r).source → realD E D π₁ t (U t) = baseAxis r a (π₁ t)) →
    let Z := mlieBracket IE U A
    (∀ t : {t : C // π₁ t = y}, realD E D π₁ t.val (Z t.val) = 0) ∧
    pushField P p hp y rfl (FiberComoment.along π₁ Z y) =
      FiberComoment.along P.f (fun x =>
        d.family x (realD D (Fin d.n → ℝ) d.coeff y (baseAxis r a y)) +
        mlieBracket IX (fun w => G w (u y)) (fun w => d.family w (d.coeff y)) x) (p y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro hA hU hpush hproj Z
  let q := Cartesian.smooth P p hp
  have av (t : C) (ht : π₁ t ∈ (chartAt D r).source) : realD E D π₁ t (A t) = 0 :=
    (μ).vertical _ _ (hA t ht).2 ⟨t,rfl⟩
  constructor
  · intro t
    have ht : π₁ t.val ∈ (chartAt D r).source := t.property.symm ▸ hr
    have hn := (q.left t.val).continuousAt.eventually ((chartAt D r).open_source.eventually_mem ht)
    apply bracket_vertical_of_constant (H := U) (Y := A) q.left ht (hU _ t.property)
      (hA _ ht).1 (a := a) (b := 0)
    · filter_upwards [hn] with z hz
      have k : MDifferentiableAt IM IM (chartAt D r) (π₁ z) :=
        (mdifferentiable_chart r).mdifferentiableAt hz
      have e := mfderiv_comp z k ((q.left z).mdifferentiableAt (by simp))
      refine (DFunLike.congr_fun e (U z)).trans ?_
      change realD D D (chartAt D r) (π₁ z) (realD E D π₁ z (U z)) = a
      rw [hproj _ hz]
      exact Bochner.MetricTensor.forward_chartInverse (chartAt D r)
        contMDiffOn_chart contMDiffOn_chart_symm _ hz a
    · filter_upwards [hn] with z hz
      have k : MDifferentiableAt IM IM (chartAt D r) (π₁ z) :=
        (mdifferentiable_chart r).mdifferentiableAt hz
      have e := mfderiv_comp z k ((q.left z).mdifferentiableAt (by simp))
      refine (DFunLike.congr_fun e (A z)).trans ?_
      exact (congrArg (realD D D (chartAt D r) (π₁ z)) (av z hz)).trans (map_zero _)
  funext x
  let t := (onFiber P p y rfl x).val
  have ha (c : Fin d.n → ℝ) :=
    (d.admissible c x.val (by rw [x.property]; exact mem_chart_source _ _)).1
  have h₀ : ∀ᶠ z in 𝓝 t, Global.D E (B × V) π₂ z (U z) = G (π₂ z) ((u ∘ π₁) z) := by
    filter_upwards [(q.left t).continuousAt.eventually hpush] with z hz
    exact hz z rfl
  have j := pushed_bracket₂ G d.family (U := U) (V := A) (u := u ∘ π₁)
    (v := d.coeff ∘ π₁) (x := t) q.right (hU t rfl) (hA t hr).1 (hG _ x.property) ha
    (hu.comp t (q.left t)) (d.smooth.comp t (q.left t)) h₀ (d.read_at t rfl)
  have h₁ : Global.D E R (u ∘ π₁) t (A t) = 0 := by
    refine (DFunLike.congr_fun (mfderiv_comp t (hu.mdifferentiableAt (by simp))
      ((q.left t).mdifferentiableAt (by simp))) (A t)).trans ?_
    exact (congrArg (realD D R u y) (av t hr)).trans (map_zero _)
  have h₂ : Global.D E (Fin d.n → ℝ) (d.coeff ∘ π₁) t (U t) =
      realD D (Fin d.n → ℝ) d.coeff y (baseAxis r a y) := by
    refine (DFunLike.congr_fun (mfderiv_comp t (d.smooth.mdifferentiableAt (by simp))
      ((q.left t).mdifferentiableAt (by simp))) (U t)).trans ?_
    exact congrArg (realD D (Fin d.n → ℝ) d.coeff y) (hproj t hr)
  erw [h₁,map_zero,sub_zero,h₂] at j
  exact j

end Expansion

omit [T2Space M] [SecondCountableTopology M] in
/-- Membership and evaluation can both be tested on a single
transported field, without requiring its extension to be smooth. -/
theorem transport_value (t : C) (Z : (x : X) → TangentSpace IX x)
    (hm : FiberComoment.along P.f Z (P.f t.val.2) ∈ m.space (P.f t.val.2)) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : C → E,
      (∀ w : {w : C // π₁ w = t.val.1}, realD E D π₁ w.val (A w.val) = 0) →
      pushField P p hp t.val.1 rfl (FiberComoment.along π₁ A t.val.1) =
        FiberComoment.along P.f Z (p t.val.1) →
      FiberComoment.along π₁ A t.val.1 ∈ (μ).space t.val.1 ∧ (μ).value A t = m.value Z t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A hv he
  have e (s : S) (hs : p t.val.1 = s) :
      pushField P p hp t.val.1 hs (FiberComoment.along π₁ A t.val.1) =
        FiberComoment.along P.f Z s := by subst s; exact he
  have hA : FiberComoment.along π₁ A t.val.1 ∈ (μ).space t.val.1 := by
    refine ⟨hv,?_⟩
    intro s hs
    rw [e s hs]
    rw [← hs,t.property]
    exact hm
  refine ⟨hA,?_⟩
  erw [FiberComoment.value_eq _ _ hA,FiberComoment.value_eq _ _ hm]
  exact congrArg (m.μ t.val.2) (Subtype.ext (e _ t.property))

end NonlinearBKNMorphism.Subfibrations.Cartesian
