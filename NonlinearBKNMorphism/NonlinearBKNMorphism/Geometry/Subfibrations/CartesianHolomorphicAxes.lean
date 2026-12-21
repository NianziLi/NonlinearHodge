import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCurvature
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexHessian
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCurvatures

/-!
# Holomorphic variation of the coefficients of lifted axes

The derivative of a coordinate vector under a holomorphic map varies
holomorphically in the source chart. The differential of the Cartesian
projection also intertwines the total complex structures.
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
local instance haxModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance haxModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance haxSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance haxSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) {y r : M} {s : S}

omit [T2Space M] [SecondCountableTopology M] in
theorem baseAxis_rotate (hr : y ∈ (chartAt D r).source) (a : D) :
    baseAxis r (Complex.I • a) y = Complex.I • baseAxis r a y := by
  have h := (chartAt D r).map_source hr
  exact complexJ_mfderiv ((mdifferentiable_chart (I := 𝓘(ℂ,D)) r).symm.mdifferentiableAt h)
    ((mdifferentiable_chart (I := IM) r).symm.mdifferentiableAt h) a

section Varying

include hp hol
omit [T2Space M] [SecondCountableTopology M] [T2Space S] [SecondCountableTopology S]

theorem movedAxis_rotate (hr : y ∈ (chartAt D r).source) (hs : p y ∈ (chartAt B s).source)
    (a : D) :
    movedAxis (B := B) p r s (Complex.I • a) y = Complex.I • movedAxis (B := B) p r s a y := by
  unfold movedAxis
  rw [baseAxis_rotate hr]
  exact complexJ_mfderiv
    (((mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt hs).comp y (hol y))
    (((mdifferentiable_chart (I := IS) s).mdifferentiableAt hs).comp y
      ((hp y).mdifferentiableAt (by simp))) _

theorem movedAxis_hol (hr : y ∈ (chartAt D r).source) (hs : p y ∈ (chartAt B s).source)
    (a : D) :
    MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,B) (movedAxis (B := B) p r s a) y := by
  let k := chartAt D r
  let c := chartAt B s
  let q := (c ∘ p) ∘ k.symm
  have h : ∀ᶠ t in 𝓝 (k y), DifferentiableAt ℂ q t := by
    have hc := (hp.continuous.continuousAt (x := k.symm (k y))).comp
      (k.continuousAt_symm (k.map_source hr))
    have h₀ : p (k.symm (k y)) ∈ c.source := by rw [k.left_inv hr]; exact hs
    filter_upwards [k.open_target.eventually_mem (k.map_source hr),
      hc.eventually (c.open_source.eventually_mem h₀)] with t ht hv
    have l := ((mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt (show p (k.symm t) ∈ c.source from hv)).comp (k.symm t)
      (hol (k.symm t))
    exact (l.comp t ((mdifferentiable_chart (I := 𝓘(ℂ,D)) r).symm.mdifferentiableAt ht)).differentiableAt
  have ci : ContMDiffOn IM IM ∞ k.symm k.target := contMDiffOn_chart_symm
  have ch : ContMDiffOn IS IS ∞ c c.source := contMDiffOn_chart
  have hi := ci.contMDiffAt (k.open_target.mem_nhds (k.map_source hr))
  have hm := (ch.contMDiffAt (c.open_source.mem_nhds hs)).comp y (hp y)
  have d : ContDiffAt ℝ ∞ q (k y) := contMDiffAt_iff_contDiffAt.mp (hm.comp_of_eq hi (k.left_inv hr))
  have f := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableAt_fderiv_apply_of_real_smooth h d a
  apply (f.mdifferentiableAt.comp y
    ((mdifferentiable_chart (I := 𝓘(ℂ,D)) r).mdifferentiableAt hr)).congr_of_eventuallyEq
  filter_upwards [k.open_source.eventually_mem hr,
    (hp y).continuousAt.eventually (c.open_source.eventually_mem hs),
    (k.continuousAt hr).eventually h] with t ht hv ht'
  change movedAxis (B := B) p r s a t = fderiv ℂ q (k t) a
  rw [movedAxis_chart p hp ht hv]
  exact DFunLike.congr_fun (ht'.hasFDerivAt.restrictScalars ℝ).fderiv a

theorem movedAxis_deriv_rotate (hr : y ∈ (chartAt D r).source)
    (hs : p y ∈ (chartAt B s).source) (a b : D) :
    realD D B (movedAxis (B := B) p r s b) y (baseAxis r (Complex.I • a) y) =
      Complex.I • realD D B (movedAxis (B := B) p r s b) y (baseAxis r a y) := by
  rw [baseAxis_rotate hr]
  exact complexJ_mfderiv (movedAxis_hol p hp hol hr hs b)
    ((movedAxis_smooth p hp hr hs b).mdifferentiableAt (by simp)) _

end Varying

variable (H : RealConnection B V P.f)
local notation "L" => connection P p hp H

include hol in
theorem inducedJ_forget (t : C) (v : E) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t ((inducedJ Q L).J t v) =
      (inducedJ P H).J t.val.2 (realD E (B × V) π₂ t v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let F := realD E (B × V) π₂ t
  let u := verticalProjection L t v
  let w := verticalProjection H t.val.2 (F v)
  change F ((show E from ((Q).J t u).val) + (show E from (L).lift t (Complex.I • realD E D π₁ t v))) =
    (show B × V from (P.J t.val.2 w).val) +
      (show B × V from H.lift t.val.2 (Complex.I • realD (B × V) B P.f t.val.2 (F v)))
  rw [map_add]
  congr 1
  · have e : fiberEquiv P p hp t u = w := connection_vertical P p hp H t v
    exact congrArg Subtype.val ((fiberEquiv_complex P p hp t u).trans
      (congrArg (P.J t.val.2) e))
  · refine (connection_forget P p hp H t _).trans (congrArg (H.lift t.val.2) ?_)
    exact (show realD D B p t.val.1 (Complex.I • realD E D π₁ t v) =
      Complex.I • realD D B p t.val.1 (realD E D π₁ t v) from
        complexJ_mfderiv (hol _) ((hp _).mdifferentiableAt (by simp)) _).trans
          (congrArg (Complex.I • ·) ((smooth P p hp).compatible hp P.smooth t v))

end NonlinearBKNMorphism.Subfibrations.Cartesian
