import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothLinearSystems
import Mathlib.RingTheory.Artinian.Module

/-!
# Detecting smoothness in a finite family of fields

A finite-dimensional family that is injective as a family of functions
can already be distinguished by finitely many of its evaluations. The
points at which to test need not be fixed globally.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open Filter
open scoped Manifold ContDiff Topology

variable {W F ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem finite_samples (A : ι → W →ₗ[ℝ] F)
    (h : ∀ v, (∀ i, A i v = 0) → v = 0) :
    ∃ I : Finset ι, ∀ v, (∀ i ∈ I, A i v = 0) → v = 0 := by
  classical
  let K (I : Finset ι) : Submodule ℝ W :=
    { carrier := {v | ∀ i ∈ I, A i v = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {_ _} hx hy i hi => by rw [map_add,hx i hi,hy i hi,zero_add]
      smul_mem' := fun a x hx i hi => by rw [map_smul,hx i hi,smul_zero] }
  obtain ⟨_,⟨I,rfl⟩,hI⟩ := wellFounded_lt.has_min (Set.range K) ⟨_,∅,rfl⟩
  refine ⟨I,fun v hv => h v ?_⟩
  intro i
  by_contra hne
  apply hI (K (insert i I)) (Set.mem_range_self _)
  refine lt_of_le_not_ge ?_ ?_
  · intro w hw j hj
    exact hw j (Finset.mem_insert_of_mem hj)
  · intro le
    exact hne (le (show v ∈ K I from hv) i (Finset.mem_insert_self _ _))

variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace M] [ChartedSpace D M] {y : M}

/-- The coefficients are smooth whenever each moving observation of
the combination is smooth. No pointwise injectivity is assumed. -/
theorem smooth_of_samples (A : ι → M → W →ₗ[ℝ] F) (v : M → W)
    (h : ∀ a, (∀ i, A i y a = 0) → a = 0)
    (hc : ∀ i a, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ (fun t => A i t a) y)
    (hv : ∀ i, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ (fun t => A i t (v t)) y) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ v y := by
  obtain ⟨I,hI⟩ := finite_samples (fun i => A i y) h
  let T (t : M) : W →ₗ[ℝ] (I → F) := LinearMap.pi fun i => A i.val t
  have hi : Function.Injective (T y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact hI a (fun i hi => congrFun ha ⟨i,hi⟩)
  have ht (a : W) : SmoothValueAt 𝓘(ℝ,D) (fun t => T t a) y :=
    contMDiffAt_pi_module_iff.mpr fun i => hc i.val a
  exact (smoothSystemAt T ht hi v).mp
    (contMDiffAt_pi_module_iff.mpr fun i => hv i.val)

end NonlinearBKNMorphism.Subfibrations.Cartesian
