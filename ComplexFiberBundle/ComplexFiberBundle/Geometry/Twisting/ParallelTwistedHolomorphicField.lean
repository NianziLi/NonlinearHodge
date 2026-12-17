import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerParallelFields
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
§6.1, Lemma 6.11, line 2347.

We use holomorphic charts for J_A and their real tangent trivializations.
The second complex structure may vary in these charts. Its Kähler condition
is expressed by orthogonality and parallelism for the same Levi-Civita
connection. Real holomorphicity is expressed by the vanishing Lie derivative
of the complex structure.
-/

namespace NzLean.VariationNonabelianHodgeStructure.Lemma611

noncomputable section

open NonlinearHodge NonlinearHodge.PaperGeometry
open RelativeSymplectic KahlerParallel
open Bundle FiberBundle
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] {g : V → Form V} {p : V}

/-- The coordinate equation for a smooth parallel endomorphism field.
The two Christoffel terms account for its output and input indices. -/
def ParallelEndAt (G : KahlerMetricAt g p) (A : V → V →L[ℝ] V) : Prop :=
  ContDiffAt ℝ ∞ A p ∧
    ∀ a u : V, fderiv ℝ A p a u + G.christoffel a (A p u) =
      A p (G.christoffel a u)

/-- The coordinate formula for the equation L_X J = 0, evaluated on
constant coordinate directions. It includes the derivative of J itself. -/
def RealHolomorphicAt (J : V → V →L[ℝ] V) (X : V → V) (q : V) : Prop :=
  DifferentiableAt ℝ X q ∧
    ∀ u : V, fderiv ℝ X q (J q u) =
      J q (fderiv ℝ X q u) + fderiv ℝ J q (X q) u

/-- Torsion freeness converts the Lie derivative equation into complex
linearity of the covariant derivative, including in a varying frame. -/
private theorem commutes_of_lie_derivative (G : KahlerMetricAt g p)
    {J : V → V →L[ℝ] V} {X : V → V}
    (hJ : ParallelEndAt G J) (hX : RealHolomorphicAt J X p) (u : V) :
    covariantDerivative G X (J p u) = J p (covariantDerivative G X u) := by
  change fderiv ℝ X p (J p u) + G.christoffel (J p u) (X p) =
    J p (fderiv ℝ X p u + G.christoffel u (X p))
  rw [hX.2 u, G.torsionFree (J p u) (X p), add_assoc,
    hJ.2 (X p) u, G.torsionFree (X p) u, map_add]

/-- The product rule for the actual field obtained by applying a
parallel endomorphism to a differentiable vector field. -/
private theorem covariant_apply (G : KahlerMetricAt g p)
    {B : V → V →L[ℝ] V} {X : V → V}
    (hB : ParallelEndAt G B) (hX : DifferentiableAt ℝ X p) (u : V) :
    covariantDerivative G (fun z => B z (X z)) u =
      B p (covariantDerivative G X u) := by
  have dB : DifferentiableAt ℝ B p := hB.1.differentiableAt (by simp)
  have d : fderiv ℝ (fun z => B z (X z)) p u =
      B p (fderiv ℝ X p u) + fderiv ℝ B p u (X p) := by
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_comm] using
      congrArg (fun L : V →L[ℝ] V => L u)
        (dB.hasFDerivAt.clm_apply hX.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => B z (X z)) p u +
      G.christoffel u (B p (X p)) =
    B p (fderiv ℝ X p u + G.christoffel u (X p))
  rw [d, add_assoc, hB.2 u (X p), map_add]

variable [IsScalarTower ℝ ℂ V]

/-- The calculation of Lemma 6.11 in one J_A-holomorphic chart. -/
private theorem vanishes_in_chart (G : KahlerMetricAt g p)
    {J B : V → V →L[ℝ] V} {X : V → V}
    (hJ : ParallelEndAt G J) (hB : ParallelEndAt G B)
    (hinj : Function.Injective (B p))
    (hinter : ∀ u : V, B p (Complex.I • u) = J p (B p u))
    (hsurj : Function.Surjective (fun u : V => Complex.I • u - J p u))
    (hv : DifferentiableAt ℂ X p)
    (hw : RealHolomorphicAt J (fun z => B z (X z)) p) :
    covariantDerivative G X = 0 := by
  let A : V → V →L[ℝ] V := fun _ => complexStructure
  have dA : fderiv ℝ A p = 0 := by simp [A]
  have hA : ParallelEndAt G A := by
    refine ⟨contDiffAt_const, ?_⟩
    intro a u
    rw [dA]
    change (0 : V) + G.christoffel a (Complex.I • u) =
      Complex.I • G.christoffel a u
    rw [zero_add, G.parallelI]
  have hX : RealHolomorphicAt A X p := by
    refine ⟨hv.restrictScalars ℝ, ?_⟩
    intro u
    rw [dA]
    change fderiv ℝ X p (Complex.I • u) =
      Complex.I • fderiv ℝ X p u + (0 : V)
    rw [add_zero, hv.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ X p).map_smul Complex.I u
  have commA (u : V) : covariantDerivative G X (Complex.I • u) =
      Complex.I • covariantDerivative G X u :=
    commutes_of_lie_derivative G hA hX u
  have commB (u : V) : covariantDerivative G X (J p u) =
      Complex.I • covariantDerivative G X u := by
    apply hinj
    rw [← covariant_apply G hB hX.1 (J p u),
      commutes_of_lie_derivative G hJ hw u,
      covariant_apply G hB hX.1 u, hinter]
  -- The covariant derivative annihilates the image of J_A - J_B.
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨u, hu⟩ := hsurj w
  change Complex.I • u - J p u = w at hu
  change covariantDerivative G X w = 0
  rw [← hu, map_sub, commA u, commB u, sub_self]

end Pointwise

section Geometry

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℝ,V) 1 Y]

/-- The actual real tangent fiber of the manifold. -/
abbrev RTangent (y : Y) := TangentSpace 𝓘(ℝ,V) y

def chartPoint (x : Y) : V := (chartAt V x) x

/-- The tangent trivialization of the chart centered at x. Outside its
base set we extend it by the trivialization centered at y. All derivatives
below are taken at the center, where only the original germ matters. -/
def tangentFrame (x y : Y) : RTangent V y ≃L[ℝ] V := by
  classical
  let e := trivializationAt V (TangentSpace 𝓘(ℝ,V)) x
  by_cases hy : y ∈ e.baseSet
  · exact e.continuousLinearEquivAt ℝ y hy
  · let f := trivializationAt V (TangentSpace 𝓘(ℝ,V)) y
    have hy' : y ∈ f.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    exact f.continuousLinearEquivAt ℝ y hy'

/-- Components of a real tangent section in one fixed chart. -/
def fieldInChart (X : ∀ y : Y, RTangent V y) (x : Y) (z : V) : V :=
  let y := (chartAt V x).symm z
  tangentFrame V x y (X y)

/-- Conjugation by the tangent trivialization gives the coordinate
endomorphism of the same real tangent bundle. -/
def endInChart (A : ∀ y : Y, RTangent V y →L[ℝ] RTangent V y)
    (x : Y) (z : V) : V →L[ℝ] V :=
  let y := (chartAt V x).symm z
  let e := tangentFrame V x y
  e.toContinuousLinearMap.comp ((A y).comp e.symm.toContinuousLinearMap)

private theorem endInChart_center
    (A : ∀ y : Y, RTangent V y →L[ℝ] RTangent V y) (x : Y) (u : V) :
    endInChart V A x (chartPoint V x) u =
      tangentFrame V x x (A x ((tangentFrame V x x).symm u)) := by
  have hc : (chartAt V x).symm (chartPoint V x) = x :=
    (chartAt V x).left_inv (mem_chart_source V x)
  exact congrArg (fun y : Y =>
    tangentFrame V x y (A y ((tangentFrame V x y).symm u))) hc

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- The metric coefficients are obtained by pulling the given bilinear
form on each tangent fiber back along the inverse tangent frame. -/
def metricInChart
    (g : ∀ y : Y, RTangent V y →ₗ[ℝ] RTangent V y →ₗ[ℝ] ℝ)
    (x : Y) (z : V) : Form V := by
  let y := (chartAt V x).symm z
  let e := (tangentFrame V x y).symm
  let l (u : V) : V →ₗ[ℝ] ℝ :=
    (g y (e u)).comp e.toContinuousLinearMap.toLinearMap
  let b : V →ₗ[ℝ] V →L[ℝ] ℝ :=
    { toFun := fun u => ⟨l u, (l u).continuous_of_finiteDimensional⟩
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change g y (e (u + v)) (e w) =
          g y (e u) (e w) + g y (e v) (e w)
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro r u
        apply ContinuousLinearMap.ext
        intro w
        change g y (e (r • u)) (e w) = r • g y (e u) (e w)
        simp only [map_smul, LinearMap.smul_apply] }
  exact ⟨b, b.continuous_of_finiteDimensional⟩

/-- The first complex structure on the real tangent bundle, obtained
from multiplication by i in its holomorphic chart. -/
def firstComplexStructure (x : Y) : RTangent V x →L[ℝ] RTangent V x :=
  let e := tangentFrame V x x
  e.symm.toContinuousLinearMap.comp
    ((complexStructure : V →L[ℝ] V).comp e.toContinuousLinearMap)

/-- Lemma 6.11. The smooth symmetric metric has the positive, Hermitian,
torsion-free, metric-compatible and parallel-I Christoffel data of
`KahlerMetricAt` in its J_A charts. The orthogonal parallel complex
structure J is J_B. The fiberwise equivalences β form the smooth real
twisting isomorphism. Vanishing of the covariant derivative in every
centered chart expresses global parallelism of v. -/
theorem parallel_of_twisted_holomorphic
    [T2Space Y] [IsManifold 𝓘(ℂ,V) ∞ Y]
    (g : ∀ y : Y, RTangent V y →ₗ[ℝ] RTangent V y →ₗ[ℝ] ℝ)
    (_hg : ∀ x : Y, ContDiffAt ℝ ∞ (metricInChart V g x) (chartPoint V x) ∧
      ∀ u w : RTangent V x, g x u w = g x w u)
    (G : ∀ x : Y, KahlerMetricAt (metricInChart V g x) (chartPoint V x))
    (J : ∀ y : Y, RTangent V y →L[ℝ] RTangent V y)
    (hJ : ∀ x : Y, (∀ u : RTangent V x, J x (J x u) = -u) ∧
      (∀ u w : RTangent V x, g x (J x u) (J x w) = g x u w) ∧
      ParallelEndAt (G x) (endInChart V J x))
    (β : ∀ y : Y, RTangent V y ≃L[ℝ] RTangent V y)
    (hinter : ∀ (x : Y) (u : RTangent V x),
      β x (firstComplexStructure V x u) = J x (β x u))
    (hβ : ∀ x : Y, ParallelEndAt (G x)
      (endInChart V (fun y => (β y).toContinuousLinearMap) x))
    (hinv : ∀ x : Y, Function.Bijective
      (fun u : RTangent V x => firstComplexStructure V x u - J x u))
    (v : ∀ y : Y, RTangent V y)
    (hv : ∀ x : Y, DifferentiableAt ℂ (fieldInChart V v x) (chartPoint V x))
    (hw : ∀ x : Y, RealHolomorphicAt (endInChart V J x)
      (fieldInChart V (fun y => β y (v y)) x) (chartPoint V x)) :
    ∀ x : Y, covariantDerivative (G x) (fieldInChart V v x) = 0 := by
  intro x
  let b : ∀ y : Y, RTangent V y →L[ℝ] RTangent V y :=
    fun y => (β y).toContinuousLinearMap
  have hfield : fieldInChart V (fun y => β y (v y)) x =
      fun z => endInChart V b x z (fieldInChart V v x z) := by
    funext z
    let y := (chartAt V x).symm z
    let F := tangentFrame V x y
    change F (β y (v y)) = F (β y (F.symm (F (v y))))
    rw [F.symm_apply_apply]
  have hW := hw x
  rw [hfield] at hW
  let e := tangentFrame V x x
  refine vanishes_in_chart (G x) (J := endInChart V J x)
    (B := endInChart V b x) (X := fieldInChart V v x)
    (hJ x).2.2 (hβ x) ?_ ?_ ?_ (hv x) hW
  · intro a a' he
    simp only [endInChart_center] at he
    exact e.symm.injective ((β x).injective (e.injective he))
  · intro a
    simp only [endInChart_center, ContinuousLinearEquiv.symm_apply_apply]
    have ht := hinter x (e.symm a)
    change β x (e.symm (Complex.I • e (e.symm a))) =
      J x (β x (e.symm a)) at ht
    rw [e.apply_symm_apply] at ht
    exact congrArg (fun w => e w) ht
  · intro a
    obtain ⟨u, hu⟩ := (hinv x).2 (e.symm a)
    refine ⟨e u, ?_⟩
    change Complex.I • e u - endInChart V J x (chartPoint V x) (e u) = a
    rw [endInChart_center]
    change Complex.I • e u - e (J x (e.symm (e u))) = a
    rw [e.symm_apply_apply]
    have h := congrArg (fun w => e w) hu
    change e (e.symm (Complex.I • e u) - J x u) = e (e.symm a) at h
    simp only [map_sub, e.apply_symm_apply] at h
    exact h

end Geometry

end

end NzLean.VariationNonabelianHodgeStructure.Lemma611
