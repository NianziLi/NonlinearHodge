import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.PushedBracket
import NonlinearBKNMorphism.Geometry.Coupling.ClosedCurvature

/-!
# The curvature of the actual pullback connection

Under the second projection the lifted coordinates become a moving
linear combination of base axes. Both coefficient-derivative terms
are horizontal. Verticality of the two curvatures removes them, even
where the differential of the base-change map has deficient rank.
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
local instance curvModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance curvModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance curvSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance curvSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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

open VectorField

variable {r : M} {s : S} {y : M}

def movedAxis (r : M) (s : S) (a : D) (y : M) : B :=
  realD D B (chartAt B s ∘ p) y (baseAxis r a y)

include hp in
omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 M] [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S] in
theorem movedAxis_eq (hy : p y ∈ (chartAt B s).source) (a : D) :
    movedAxis (B := B) (D := D) p r s a y =
      realD B B (chartAt B s) (p y) (realD D B p y (baseAxis r a y)) := by
  have hc : MDifferentiableAt IS IS (chartAt B s) (p y) :=
    (mdifferentiable_chart s).mdifferentiableAt hy
  exact DFunLike.congr_fun (mfderiv_comp y hc ((hp y).mdifferentiableAt (by simp))) _

include hp in
omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 M] [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S] in
theorem unmove (hy : p y ∈ (chartAt B s).source) (a : D) :
    baseAxis s (movedAxis (B := B) (D := D) p r s a y) (p y) = realD D B p y (baseAxis r a y) := by
  rw [movedAxis_eq p hp hy]
  exact Bochner.MetricTensor.chartInverse_forward (chartAt B s) contMDiffOn_chart contMDiffOn_chart_symm _ hy _

include hp in
omit [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S] in
theorem movedAxis_chart (hr : y ∈ (chartAt D r).source) (hs : p y ∈ (chartAt B s).source)
    (a : D) :
    movedAxis (B := B) (D := D) p r s a y = fderiv ℝ ((chartAt B s ∘ p) ∘ (chartAt D r).symm)
      (chartAt D r y) a := by
  let k := chartAt D r
  have hc : MDifferentiableAt IS IS (chartAt B s) (p y) :=
    (mdifferentiable_chart s).mdifferentiableAt hs
  have hd : MDifferentiableAt IM IS (chartAt B s ∘ p) (k.symm (k y)) := by
    rw [k.left_inv hr]
    exact hc.comp y ((hp y).mdifferentiableAt (by simp))
  have hi := (mdifferentiable_chart (I := IM) r).symm.mdifferentiableAt (k.map_source hr)
  have h := mfderiv_comp (k y) hd hi
  rw [mfderiv_eq_fderiv] at h
  have he : fderiv ℝ ((chartAt B s ∘ p) ∘ k.symm) (k y) a =
      realD D B (chartAt B s ∘ p) (k.symm (k y)) (baseAxis r a y) := DFunLike.congr_fun h a
  rw [k.left_inv hr] at he
  exact he.symm

include hp in
omit [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S] in
theorem movedAxis_smooth (hr : y ∈ (chartAt D r).source) (hs : p y ∈ (chartAt B s).source)
    (a : D) : ContMDiffAt IM IS ∞ (movedAxis (B := B) (D := D) p r s a) y := by
  let k := chartAt D r
  let h := chartAt B s
  have cf : ContMDiffOn IM IM ∞ k k.source := contMDiffOn_chart
  have ci : ContMDiffOn IM IM ∞ k.symm k.target := contMDiffOn_chart_symm
  have ch : ContMDiffOn IS IS ∞ h h.source := contMDiffOn_chart
  have hk := cf.contMDiffAt (k.open_source.mem_nhds hr)
  have hi := ci.contMDiffAt (k.open_target.mem_nhds (k.map_source hr))
  have hm := (ch.contMDiffAt (h.open_source.mem_nhds hs)).comp y (hp y)
  have d := contMDiffAt_iff_contDiffAt.mp (hm.comp_of_eq hi (k.left_inv hr))
  have h₁ := (contMDiffAt_iff_contDiffAt.mpr (d.fderiv_right (m := ∞) (by simp))).comp y hk
  apply (h₁.clm_apply (contMDiffAt_const (c := a))).congr_of_eventuallyEq
  filter_upwards [k.open_source.eventually_mem hr,
    (hp y).continuousAt.eventually (h.open_source.eventually_mem hs)] with z hz hu
  exact movedAxis_chart p hp hz hu a

variable (H : RealConnection B V P.f)

def axisFamily (s : S) (x : X) : B →ₗ[ℝ] TangentSpace IX x :=
  (H.lift x).comp (realD B B (chartAt B s).symm (chartAt B s (P.f x))).toLinearMap

omit [T2Space M] [SecondCountableTopology M] in
theorem axis_forget {t : Cartesian p P.f} (hs : p t.val.1 ∈ (chartAt B s).source) (a : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (horizontalAxis (connection P p hp H) r a t) =
      axisFamily P H s t.val.2 (movedAxis (B := B) (D := D) p r s a t.val.1) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine (connection_forget P p hp H t (baseAxis r a t.val.1)).trans ?_
  change H.lift t.val.2 _ = H.lift t.val.2 (baseAxis s _ (P.f t.val.2))
  rw [← t.property,unmove p hp hs]

theorem curvature_forget {t : Cartesian p P.f} (hr : t.val.1 ∈ (chartAt D r).source)
    (hs : p t.val.1 ∈ (chartAt B s).source) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (curvatureAxis (connection P p hp H) r a b t) =
      curvatureAxis H s (movedAxis (B := B) (D := D) p r s a t.val.1) (movedAxis (B := B) (D := D) p r s b t.val.1) t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let h := smooth P p hp
  let A := axisFamily P H s
  let u (a : D) := movedAxis (B := B) (D := D) p r s a ∘ π₁
  have h₀ : P.f (π₂ t) ∈ (chartAt B s).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact hs
  have k (a : D) : ContMDiffAt IE IS ∞ (u a) t :=
    (movedAxis_smooth p hp hr hs a).comp t (h.left t)
  have eq (a : D) : ∀ᶠ y in 𝓝 t, Global.D E (B × V) π₂ y (horizontalAxis (connection P p hp H) r a y) =
      A (π₂ y) (u a y) := by
    filter_upwards [((hp.comp h.left) t).continuousAt.eventually
      ((chartAt B s).open_source.eventually_mem hs)] with z hz
    exact axis_forget P p hp H hz a
  have hs₁ (c : D) := horizontal_smooth (P := Q) (K := connection P p hp H) (r := r) (x := t) hr c
  have hs₂ (c : B) := horizontal_smooth (P := P) (K := H) h₀ c
  have e := pushed_bracket A A (U := horizontalAxis (connection P p hp H) r a) (V := horizontalAxis (connection P p hp H) r b)
    h.right (hs₁ a) (hs₁ b) hs₂ hs₂ (k a) (k b) (eq a) (eq b)
  let w := curvatureAxis H s (u a t) (u b t) (π₂ t)
  have hw := curvature_vertical_at P H h₀ (u a t) (u b t)
  have hv := curvature_vertical_at Q (connection P p hp H) (s := r) (x := t) hr a b
  let v := Global.D E (B × V) π₂ t (curvatureAxis (connection P p hp H) r a b t)
  have hproj : Global.D (B × V) B P.f (π₂ t) v = 0 := by
    have h' := h.compatible hp P.smooth t (curvatureAxis (connection P p hp H) r a b t)
    exact h'.symm.trans ((congrArg (realD D B p t.val.1) hv).trans (map_zero _))
  let q := verticalProjection H (π₂ t)
  have hz (a : B) : q (A (π₂ t) a) = 0 := verticalProjection_horizontal H _ _
  have hq := congrArg q e
  erw [map_add,map_sub,hz,hz,sub_zero,zero_add] at hq
  have e' : q v = q w := hq
  exact congrArg Subtype.val ((verticalProjection_vertical H _ ⟨v,hproj⟩).symm.trans
    (e'.trans (verticalProjection_vertical H _ ⟨w,hw⟩)))

end NonlinearBKNMorphism.Subfibrations.Cartesian
