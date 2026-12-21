import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComoment
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianPreservation

/-!
# Identifying the symplectic slices of a Cartesian bundle

Use the same parametrizing manifold, metric, complex structure and
volume on a fiber and its pullback. The one-form defining a Hamiltonian
is then literally the same one-form on the parametrizing manifold.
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
local instance cslModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cslModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cslSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cslSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs
variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "IV" => 𝓘(ℝ,V)

section Slice

variable (y : M)

def sliceEquiv : Y ≃ {t : C // π₁ t = y} :=
  (RealFiber.slice P g H (p y)).e.trans (fiberHomeomorph p P.f y).symm.toEquiv

local notation "F" => RealFiber.slice P g H (p y)
local notation "i" => fun z : Y => Subtype.val (sliceEquiv P p g H y z)

omit [T2Space M] [SecondCountableTopology M] in
theorem smooth_slice :
    letI := atlas P p hp
    ContMDiff IV IE ∞ i := by
  let _ := atlas P p hp
  apply ((smooth P p hp).map_iff _).mpr
  exact ⟨contMDiff_const,(F).smooth⟩

def slice :
    letI := atlas P p hp
    letI := manifold P p hp
    SymplecticSlice V Y π₁ y (connectionTwo (P := Q) g₁ L) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine
    { e := sliceEquiv P p g H y
      smooth := smooth_slice P p hp g H y
      metric := (F).metric
      J := (F).J
      square := (F).square
      compatible := ?_ }
  intro z v w
  have hc := connection_two P p hp g H g₁ (metric_apply P p hp g)
  have hi := smooth_slice P p hp g H y
  have hd (a : V) : Global.D V (B × V) (F).incl z a =
      Global.D E (B × V) π₂ ((i) z) (Global.D V E i z a) :=
    DFunLike.congr_fun (mfderiv_comp z
      (((smooth P p hp).right ((i) z)).mdifferentiableAt (by simp))
      ((hi z).mdifferentiableAt (by simp))) _
  refine ((F).compatible z v w).trans ?_
  change val (pullTwo V (F).incl (connectionTwo g H)) z ![v,w] =
    val (pullTwo V i (connectionTwo (P := Q) g₁ L)) z ![v,w]
  erw [hc,val_pull,val_pull,val_pull,hd,hd]
  rfl

local notation "G" => slice P p hp g H y

theorem slice_contraction (W : {t : C // π₁ t = y} → E) :
    letI := atlas P p hp
    letI := manifold P p hp
    (G).contraction W = (F).contraction (pushField P p hp y rfl W) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  funext z
  apply ContinuousLinearMap.ext
  intro a
  have hc := connection_two P p hp g H g₁ (metric_apply P p hp g)
  have hd : Global.D V (B × V) (F).incl z a =
      Global.D E (B × V) π₂ ((G).incl z) (Global.D V E (G).incl z a) :=
    DFunLike.congr_fun (mfderiv_comp z
      (((smooth P p hp).right ((G).incl z)).mdifferentiableAt (by simp))
      ((smooth_slice P p hp g H y z).mdifferentiableAt (by simp))) a
  erw [SymplecticSlice.contraction_eval,SymplecticSlice.contraction_eval,hd]
  have eq (t : C) (u v : E) :
      val (connectionTwo (P := Q) g₁ L) t ![u,v] =
        val (connectionTwo g H) t.val.2
          ![Global.D E (B × V) π₂ t u,Global.D E (B × V) π₂ t v] := by
    rw [hc,val_pull]
    rfl
  erw [eq]
  rfl

local instance slMeasureV : MeasurableSpace V := borel V
local instance slBorelV : BorelSpace V := ⟨rfl⟩
local instance slMeasureY : MeasurableSpace Y := borel Y
local instance slBorelY : BorelSpace Y := ⟨rfl⟩

/-- No compactness is required to transport a specified normalized
primitive, including the integrability and the zero mean. -/
theorem slice_hamiltonian (W : {t : C // π₁ t = y} → E) :
    letI := atlas P p hp
    letI := manifold P p hp
    W ∈ (G).hamiltonians ↔
      (∀ t, realD E D π₁ t.val (W t) = 0) ∧
      pushField P p hp y rfl W ∈ (F).hamiltonians := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have he := slice_contraction P p hp g H y W
  constructor
  · rintro ⟨hv,h,hh⟩
    refine ⟨hv,?_,h,?_⟩
    · intro x
      let t := onFiber P p y rfl x
      have h₁ := (smooth P p hp).compatible hp P.smooth t.val (W t)
      exact h₁.symm.trans ((congrArg (realD D B p t.val.val.1) (hv t)).trans (map_zero _))
    · rw [he] at hh
      exact hh
  · rintro ⟨hv,_,h,hh⟩
    refine ⟨hv,h,?_⟩
    rw [he]
    exact hh

end Slice

end NonlinearBKNMorphism.Subfibrations.Cartesian
