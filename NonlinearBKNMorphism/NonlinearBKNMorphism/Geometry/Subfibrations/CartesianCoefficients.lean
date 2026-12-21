import NonlinearBKNMorphism.Geometry.Correspondence.RelativeDisplacement
import NonlinearBKNMorphism.Geometry.Products.Pullback
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness of the actual coefficients in adapted charts

This supplies the hypotheses of the product curvature formulas from the
smooth horizontal lifts, without requiring a choice of Hamiltonians.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Sections ComplexCoordinates Coupling LocalField Global Filter Set GeometricData TopologicalSpace
open NonlinearBKNMorphism.Products
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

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

  {P : ComplexFiberBundleOver B V X S Y} {H : RealConnection B V P.f}
  {O : Opens (B × V)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x O ι)
  (θ : AlmostHiggsField P) (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y)
  (hs : SmoothConjugateField P θbar)

local instance chartRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance chartBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
set_option maxHeartbeats 900000

/-- The conjugate Higgs term and the holomorphic connection coefficient. -/
def thetaBarPart (i : ι) (t : B × V) : B →L[ℝ] V :=
  realAnti (-antiPart (q.generatorPart θ θbar i t))

def partialPart (i : ι) (t : B × V) : B →L[ℝ] V :=
  ((plusPart (q.horizontalPart i t)).restrictScalars ℝ).toContinuousLinearMap

theorem lift_regular (K : RealConnection B V P.f)
    (i : ι) {t : B × V} (ht : t ∈ O) (b : B) :
    ContDiffAt ℝ ∞ (fun r => q.fiberComponent (lifts (P := P) K (P.f x)) i r b) t :=
  (q.charts.push_smooth (lifts (P := P) K (P.f x))
    (fun _ y hy => horizontal_smooth (K := K) (q.region y hy) _) b i ht).snd

include hs in
theorem generator_regular (i : ι) {t : B × V} (ht : t ∈ O) (b : B) :
    ContDiffAt ℝ ∞ (fun r => q.generatorPart θ θbar i r b) t := by
  let K := totalConnection P H θ θbar hs
  have h := (q.lift_regular H i ht (Complex.I • b)).sub (q.lift_regular K i ht (Complex.I • b))
  apply ((h.const_smul Complex.I).const_smul ((2 : ℂ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [O.isOpen.eventually_mem ht] with r hr
  exact q.relative_generator_formula (K := K) (θ := θ) (θbar := θbar) (fun _ _ => rfl) i r hr b


omit [FiniteDimensional ℝ V] in
private theorem base_diff {A : B × V → B →L[ℝ] V} {t : B × V}
    (h : ∀ b, ContDiffAt ℝ ∞ (fun r => A r b) t) :
    DifferentiableAt ℝ (fun b => A (b,t.2)) t.1 := by
  have ha : ContDiffAt ℝ ∞ A t :=
    contDiffWithinAt_univ.mp (contDiffWithinAt_clm_apply.mpr
      (fun b => (h b).contDiffWithinAt))
  exact (ha.differentiableAt (by simp)).comp t.1
    (differentiableAt_id.prodMk (differentiableAt_const t.2))

omit [FiniteDimensional ℝ V] in
private theorem pure_realAnti (A : B →ₗ⋆[ℂ] V) : Pure false (realAnti A) := by
  intro w
  change A (Complex.I • w) = -(Complex.I • A w)
  rw [map_smulₛₗ, Complex.conj_I,neg_smul]

omit [FiniteDimensional ℝ V] in
private theorem pure_realLinear (A : B →ₗ[ℂ] V) :
    Pure true (A.restrictScalars ℝ).toContinuousLinearMap :=
  fun w => map_smul A Complex.I w

include hs in
theorem thetaBar_regular (i : ι) {t : B × V} (ht : t ∈ O) :
    Pure false (q.thetaBarPart θ θbar i t) ∧
    DifferentiableAt ℝ (fun b => q.thetaBarPart θ θbar i (b,t.2)) t.1 := by
  refine ⟨pure_realAnti _,base_diff (t := t) (A := q.thetaBarPart θ θbar i) ?_⟩
  intro b
  exact ((q.generator_regular θ θbar hs i ht b).add
    ((q.generator_regular θ θbar hs i ht (Complex.I • b)).const_smul Complex.I)).neg

include hs in
theorem coefficients_regular (i : ι) {t : B × V} (ht : t ∈ O) :
    (q.coefficients θ θbar i).Regular t.1 t.2 := by
  let A := q.coefficients θ θbar i
  let h := (2 : ℝ)⁻¹
  have hg (b : B) := q.generator_regular θ θbar hs i ht b
  have hl (b : B) := q.lift_regular H i ht b
  have ht₁ (b : B) : ContDiffAt ℝ ∞ (fun r => A.theta r b) t :=
    (hg b).sub ((hg (Complex.I • b)).const_smul Complex.I)
  have ht₂ (b : B) : ContDiffAt ℝ ∞ (fun r => A.dbar r b) t :=
    ((hl b).add ((hl (Complex.I • b)).const_smul Complex.I)).const_smul h
  refine ⟨?_,pure_realAnti _,base_diff (t := t) (A := A.dbar) ht₂,
    pure_realLinear _,base_diff (t := t) (A := A.theta) ht₁⟩
  intro p
  cases p
  · refine ⟨pure_realAnti _,base_diff (t := t) (A := A.total false) ?_⟩
    intro b
    exact (ht₂ b).add (((hg b).add ((hg (Complex.I • b)).const_smul Complex.I)).neg)
  · refine ⟨pure_realLinear _,base_diff (t := t) (A := A.total true) ?_⟩
    intro b
    exact (((hl b).sub ((hl (Complex.I • b)).const_smul Complex.I)).const_smul h).add (ht₁ b)

end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

