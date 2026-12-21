import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFamily
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Holomorphic expression of a change of base in centered charts

The differential in the centered chart coincides with the transported
horizontal direction in the Cartesian family.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f)

local instance coordinateRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance coordinateBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp

open Set Filter TopologicalSpace Graphs.Hamiltonian Coupling.LocalField
open Graphs.Hamiltonian.GeometricData (lifts)
open Coupling.Global (baseAxis)

local notation "F" => D × V
local notation "E" => B × V
local notation "IM" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,B)
local notation "IX" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,F)

set_option maxHeartbeats 1500000

namespace PullFamily

universe j

variable {H} (t : Cartesian p P.f) {O : Opens (B × V)} {ι : Type j}
  (q : AdaptedCoordinates (P := P) H t.val.2 O ι)


def baseMap (b : D) : B :=
  let k := chartAt B (P.f t.val.2)
  k (p (pointOf P p t b)) - k (P.f t.val.2)

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

omit [T2Space M] [SecondCountableTopology M] in
include hol in
theorem baseMap_regular {r : F} (hr : r ∈ region (D := D) P p t O) :
    ContDiffAt ℂ 2 (baseMap P p t) r.1 := by
  let m := chartAt D t.val.1
  let k := chartAt B (P.f t.val.2)
  let j : D → D := fun s => m t.val.1 + s
  let c := k ∘ p ∘ m.symm
  let A := m.target ∩ m.symm ⁻¹' (p ⁻¹' k.source)
  have ho : IsOpen A := m.symm.isOpen_inter_preimage (k.open_source.preimage hol.continuous)
  have hm : MDifferentiableOn 𝓘(ℂ,D) 𝓘(ℂ,B) c A := by
    intro s hs
    have h₁ : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) m.symm s :=
      (mdifferentiable_chart (I := 𝓘(ℂ,D)) t.val.1).symm.mdifferentiableAt hs.1
    have h₂ : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) k (p (m.symm s)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,B)) (P.f t.val.2)).mdifferentiableAt hs.2
    exact (h₂.comp s ((hol _).comp s h₁)).mdifferentiableWithinAt
  have hj : j r.1 ∈ A := ⟨hr.1,hr.2.1⟩
  have hc : ContDiffAt ℂ ∞ c (j r.1) := contMDiffAt_iff_contDiffAt.mp
    ((holomorphic_smoothOn ho hm).contMDiffAt (ho.mem_nhds hj))
  exact ((hc.comp r.1 (show ContDiffAt ℂ ∞ j r.1 from
    contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const).of_le (by simp)


omit [T2Space M] [SecondCountableTopology M] in
include hp hol in
theorem transported_eq {r : F} (hr : r ∈ region (D := D) P p t O) (b : D) :
    transported P p t b r.1 = fderiv ℂ (baseMap P p t) r.1 b := by
  let _ := realBaseSmooth B S
  let m := chartAt D t.val.1
  let k := chartAt B (P.f t.val.2)
  let j : D → D := fun s => m t.val.1 + s
  let v := pointOf (D := D) P p t r.1
  let c := k ∘ p ∘ m.symm
  have h₁ : MDifferentiableAt IM IM m.symm (j r.1) :=
    (mdifferentiable_chart (I := IM) t.val.1).symm.mdifferentiableAt hr.1
  have h₂ : MDifferentiableAt IS IS k (p v) :=
    (mdifferentiable_chart (I := IS) (P.f t.val.2)).mdifferentiableAt hr.2.1
  have h₃ := (hp v).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt IM IS (p ∘ m.symm) (j r.1) :=
    h₃.comp (f := m.symm) (j r.1) h₁
  have hd : realD D B c (j r.1) = (realD B B k (p v)).comp
      ((realD D B p v).comp (realD D D m.symm (j r.1))) := by
    refine (realD_comp (j r.1) (f := p ∘ m.symm) h₂ hl).trans ?_
    rw [realD_comp (j r.1) (f := m.symm) h₃ h₁]
    rfl
  have hc : DifferentiableAt ℝ c (j r.1) :=
    mdifferentiableAt_iff_differentiableAt.mp (h₂.comp (f := p ∘ m.symm) (j r.1) hl)
  have hj : HasFDerivAt j (ContinuousLinearMap.id ℝ D) r.1 :=
    (hasFDerivAt_id r.1).const_add (m t.val.1)
  have he : fderiv ℝ (baseMap P p t) r.1 = realD D B c (j r.1) := by
    rw [realD_model]
    exact ((hc.hasFDerivAt.comp _ hj).sub_const (k (P.f t.val.2))).fderiv
  have hC : fderiv ℝ (baseMap P p t) r.1 =
      (fderiv ℂ (baseMap P p t) r.1).restrictScalars ℝ :=
    (((baseMap_regular P p t hol hr).differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  have e : axisCoord t.val.1 b = b :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := IM) (x := t.val.1)) b
  rw [he,hd] at hC
  have hmv : m v = j r.1 := m.right_inv hr.1
  change realD B B k (p v) (realD D B p v (realD D D m.symm (m v) (axisCoord t.val.1 b))) = _
  rw [e,hmv]
  exact DFunLike.congr_fun hC b


end PullFamily

end NonlinearBKNMorphism.Subfibrations.Cartesian

