import NonlinearBKNMorphism.Geometry.HarmonicMetric.FiberClass

/-!
# Patching potentials along the base

The partition weights are constant on the entire fiber. Therefore no
derivative of a weight enters the restricted curvature, and its value
is the convex combination of the curvatures of the extended potentials.
-/

noncomputable section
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
local instance meanFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X]


namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "j" => inc C hC hD
local notation "δ" => Coupling.Global.D
variable (L : Bochner.Line.Atlas (B × E) X)


open private chart_regular from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
open private levi_multiple from NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
private theorem levi_finite {ι : Type} (r : ι → ℝ) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) (T : Finset ι) (a b : E) :
    levi (fun y => ∑ i ∈ T, r i * f i y) x ![a,b] =
      ∑ i ∈ T, r i * levi (f i) x ![a,b] := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [levi_apply contDiffAt_const]
    simp
  | @insert i T hi ih =>
    let g := fun y => ∑ l ∈ T, r l * f l y
    have hg : ContDiffAt ℝ ∞ g x :=
      ContDiffAt.sum fun l _ => contDiffAt_const.mul (hf l)
    simp only [Finset.sum_insert hi]
    change levi (r i • f i + g) x ![a,b] = _
    have hi' : ContDiffAt ℝ ∞ (r i • f i) x := (hf i).const_smul (r i)
    rw [levi_sum hi' hg,levi_multiple (hf i),ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    exact congrArg (_ + ·) ih

variable (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S univ)
  (u : S → X → ℝ) (hu : ∀ s, ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ (u s))

def patched (P : ComplexFiberBundleOver B E X S Y) (x : X) :=
  ∑ i ∈ ρ.finsupport (P.f x), ρ i (P.f x) * u i x

omit [IsManifold IM 1 X] [FiniteDimensional ℂ E] in
include hu in
theorem patched_smooth : ContMDiff IR 𝓘(ℝ,ℝ) ∞ (patched ρ u P) := by
  intro x
  have h : ContMDiffAt IR 𝓘(ℝ,ℝ) ∞
      (fun z => ∑ i ∈ ρ.fintsupport (P.f x), ρ i (P.f z) * u i z) x := by
    apply ContMDiffAt.sum
    intro i _
    exact (((ρ i).contMDiff _).comp x (P.smooth x)).mul (hu i x)
  apply h.congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.eventually
    (ρ.eventually_fintsupport_subset (P.f x))] with y hy
  apply Finset.sum_subset ((ρ.finsupport_subset_fintsupport (P.f y)).trans hy)
  intro i _ hi
  have hz : ρ i (P.f y) = 0 := by
    by_contra hn
    exact hi ((ρ.mem_finsupport (P.f y)).mpr hn)
  rw [hz,zero_mul]

include hu in
theorem curvature_sum (s : S) (x : F s) (a b : E) :
    val (pullTwo E (j s) (scale L (patched ρ u P) (patched_smooth (P := P) ρ u hu)).c₁)
        x ![a,b] =
    ∑ i ∈ ρ.finsupport s, ρ i s *
      val (pullTwo E (j s) (scale L (u i) (hu i)).c₁) x ![a,b] := by
  let _ := complexAtlasSmooth E (F s)
  let _ := realAtlasOfComplex E (F s)
  let g := fun i => u i ∘ j s
  let c := chartAt E x
  have he : (patched ρ u P ∘ j s) ∘ c.symm =
      fun y => ∑ i ∈ ρ.finsupport s, ρ i s * (g i ∘ c.symm) y := by
    funext y
    simp only [Function.comp_apply,g,patched,inc_eq]
  have hg (i : S) : ContDiffAt ℝ ∞ (g i ∘ c.symm) (c x) :=
    chart_regular ((hu i).comp (Slices.smooth C hC hD s)) x x (mem_chart_source _ _)
  have h : val (ddc E (patched ρ u P ∘ j s)) x ![a,b] =
      ∑ i ∈ ρ.finsupport s, ρ i s * val (ddc E (g i)) x ![a,b] := by
    change levi ((patched ρ u P ∘ j s) ∘ c.symm) (c x) ![a,b] = _
    rw [he]
    exact levi_finite _ _ _ hg _ a b
  simp_rw [evaluation C hC hD L]
  rw [h]
  simp_rw [mul_add,mul_div_assoc']
  rw [Finset.sum_add_distrib,← Finset.sum_mul,ρ.sum_finsupport s (mem_univ s),one_mul,
    ← Finset.sum_div]

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
