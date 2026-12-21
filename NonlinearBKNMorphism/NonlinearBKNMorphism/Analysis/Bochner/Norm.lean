import NonlinearBKNMorphism.Analysis.Bochner.Sections
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Positive energy densities

At each point a single complex basis suffices to test a pure-type form.
In particular the two nonnegative energy densities vanish precisely when
the associated covariant derivatives vanish on the entire tangent space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Complex

section Linear
variable {n : ℕ} {B V : Type*} [AddCommGroup B] [Module ℝ B] [Module ℂ B]
    [IsScalarTower ℝ ℂ B] [AddCommGroup V] [Module ℝ V]

private theorem map_ext_zero (e : Module.Basis (Fin n) ℂ B) (A : B →ₗ[ℝ] V)
    (h : ∀ i, A (e i) = 0) (hr : ∀ i, A (I • e i) = 0) (v : B) : A v = 0 := by
  have split (z : ℂ) (w : B) : z • w = z.re • w + z.im • (I • w) := by
    calc
      z • w = ((z.re : ℂ) + (z.im : ℂ) * I) • w := by rw [re_add_im]
      _ = _ := by rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ z.re,
        ← IsScalarTower.algebraMap_smul ℂ z.im]; rfl
  rw [← e.sum_repr v, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [split, map_add, map_smul, map_smul,
    h, hr, smul_zero, smul_zero, add_zero]

private theorem exchange (v : B) (r : ℝ) : I • r • v = r • I • v := by
  rw [← IsScalarTower.algebraMap_smul ℂ r, ← IsScalarTower.algebraMap_smul ℂ r,
      smul_comm]

omit [Module ℝ B] [IsScalarTower ℝ ℂ B] in
theorem normSq_nonneg (e : Module.Basis (Fin n) ℂ B)
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (A : B → V)
    (pos : ∀ a, a ≠ 0 → 0 < ω a (J a)) : 0 ≤ normSq e ω J A := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases h : A (e i) = 0
  · simp [h]
  · exact (pos _ h).le

theorem normSq_eq_zero_iff (e : Module.Basis (Fin n) ℂ B)
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (A : B →ₗ[ℝ] V)
    (pos : ∀ a, a ≠ 0 → 0 < ω a (J a))
    (rot : ∀ v, A v = 0 → A (I • v) = 0) :
    normSq e ω J A = 0 ↔ ∀ v, A v = 0 := by
  constructor
  · intro h
    have he (i : Fin n) : A (e i) = 0 := by
      by_contra ne
      have hpos : 0 < normSq e ω J A := by
        refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, pos _ ne⟩
        intro j _
        by_cases h₀ : A (e j) = 0
        · simp [h₀]
        · exact (pos _ h₀).le
      exact hpos.ne' h
    exact map_ext_zero e A he (fun i => rot _ (he i))
  · intro h
    simp [normSq, h]

/-- The two pure-type components are still real linear. -/
def linear10 (J : V →ₗ[ℝ] V) (D : B →ₗ[ℝ] V) : B →ₗ[ℝ] V where
  toFun := part10 J D
  map_add' x y := by simp only [part10, map_add, smul_add]; module
  map_smul' r x := by
    simp only [part10, RingHom.id_apply, exchange, map_smul, smul_sub]
    module

def linear01 (J : V →ₗ[ℝ] V) (D : B →ₗ[ℝ] V) : B →ₗ[ℝ] V where
  toFun := part01 J D
  map_add' x y := by simp only [part01, map_add, smul_add]; module
  map_smul' r x := by
    simp only [part01, RingHom.id_apply, exchange, map_smul, smul_add]
    module

end Linear

open MeasureTheory NonlinearBKNMorphism.Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)

variable (e : Module.Basis (Fin n) ℂ B) (s : S)

theorem partialSq_nonneg : 0 ≤ partialSq g u H e s :=
  normSq_nonneg e _ _ _ (g.kahler _ ⟨u.map s, rfl⟩).1

theorem dbarSq_nonneg : 0 ≤ dbarSq g u H e s :=
  normSq_nonneg e _ _ _ (g.kahler _ ⟨u.map s, rfl⟩).1

theorem partialSq_eq_zero_iff :
    partialSq g u H e s = 0 ↔ ∀ v, partialReal P u H s v = 0 := by
  refine normSq_eq_zero_iff e _ (P.J (u.map s))
    (linear10 (P.J (u.map s)) (realDerivative u H s)) (g.kahler _ ⟨u.map s, rfl⟩).1 ?_
  change ∀ v, partialReal P u H s v = 0 → partialReal P u H s (I • v) = 0
  intro v hv
  rw [partialReal_complex, hv, map_zero]

theorem dbarSq_eq_zero_iff :
    dbarSq g u H e s = 0 ↔ ∀ v, dbarReal P u H s v = 0 := by
  refine normSq_eq_zero_iff e _ (P.J (u.map s))
    (linear01 (P.J (u.map s)) (realDerivative u H s)) (g.kahler _ ⟨u.map s, rfl⟩).1 ?_
  change ∀ v, dbarReal P u H s v = 0 → dbarReal P u H s (I • v) = 0
  intro v hv
  rw [dbarReal_conjugate, hv, map_zero, neg_zero]

/-- The compact version uses continuity of the four scalar densities, so
no measurable choice of frames is needed. -/
theorem compact_energy_identity [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (hW : Induces g H W) (hn : 0 < n) (fr : S → Module.Basis (Fin n) ℂ B)
    (hp : Continuous (fun t => partialSq g u H (fr t) t))
    (hq : Continuous (fun t => dbarSq g u H (fr t) t))
    (hα : Continuous (fun t => contraction (fr t) (sectionForm u W t)))
    (hβ : Continuous (fun t => contraction (fr t) (horizontalForm u H W t))) :
    (∫ t, partialSq g u H (fr t) t ∂μ) - (∫ t, dbarSq g u H (fr t) t ∂μ) =
      (n : ℝ) * (degree μ fr (sectionForm u W) - degree μ fr (horizontalForm u H W)) :=
  section_energy_identity g u H W μ hW hn fr
    (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hα.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hβ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end NonlinearBKNMorphism.Bochner
