import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

open scoped Manifold

namespace Distributional

abbrev OneForm (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] := Patch n Y → Coord n → Coord n →L[ℝ] ℝ

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

def ext (u : Coord n → Coord n →L[ℝ] ℝ) (v w : Coord n) (φ : Coord n → ℝ) :=
  (∫ z, (-(fderiv ℝ φ z v)) * u z w ∂chartLebesgue n) -
  (∫ z, (-(fderiv ℝ φ z w)) * u z v ∂chartLebesgue n)

def Test (c : Patch n Y) (φ : Coord n → ℝ) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ c.dom

def Closed (u : OneForm n Y) :=
  ∀ (c : Patch n Y) (φ : Coord n → ℝ), Test c φ →
    ∀ v w, ext (u c) v w φ = 0

/-- An adapted orthonormal frame in holomorphic coordinates. -/
def Adapted (A : Bilinear n) (e : Fin n → Coord n) :=
  (∀ i j, A (e i) (Complex.I • e j) = if i = j then (1 : ℝ) else 0) ∧
  (∀ i j, A (e i) (e j) = 0) ∧
  ∀ v, ∃ a b : Fin n → ℝ, v = ∑ i, (a i • e i + b i • (Complex.I • e i))

/-- Test Λdu=0 by writing the dual of a scalar test as a finite coordinate
bivector. The defining identity is pointwise and frame independent. -/
def Primitive (om : Forms n Y) (u : OneForm n Y) :=
  ∀ (c : Patch n Y) (ψ : Coord n → ℝ), Test c ψ →
    ∀ (m : ℕ) (v w : Fin m → Coord n) (φ : Fin m → Coord n → ℝ),
      (∀ k, Test c (φ k)) →
      (∀ z ∈ c.dom, ∀ e, Adapted (om c z) e → ∀ B : Bilinear n, (∀ a, B a a = 0) →
        (∑ k, φ k z * B (v k) (w k)) = ψ z * ∑ i, B (e i) (Complex.I • e i)) →
      (∑ k, ext (u c) (v k) (w k) (φ k)) = 0

private theorem pair_dimension_one {A B : Bilinear 1} {e : Fin 1 → Coord 1}
    (hA : ∀ a, A a a = 0) (hB : ∀ a, B a a = 0) (he : Adapted A e)
    (v w : Coord 1) :
    B v w = A v w * B (e 0) (Complex.I • e 0) := by
  obtain ⟨a,b,hv⟩ := he.2.2 v
  obtain ⟨c,d,hw⟩ := he.2.2 w
  have skew (C : Bilinear 1) (h : ∀ a, C a a = 0) (x y : Coord 1) :
      C y x = - C x y := by
    have hs := h (x + y)
    simp only [map_add, add_apply, h, zero_add, add_zero] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hAB : A (e 0) (Complex.I • e 0) = 1 := by simpa using he.1 0 0
  rw [hv, hw]
  simp only [Fin.sum_univ_one, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hA, hB, skew A hA (e 0) (Complex.I • e 0), skew B hB (e 0) (Complex.I • e 0), hAB]
  ring

private theorem Test.mul_form {c : Patch n Y} {φ : Coord n → ℝ} (hφ : Test c φ)
    {om : Forms n Y} (ho : Kahler om) (v w : Coord n) :
    Test c (fun z => φ z * om c z v w) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩
  intro z
  by_cases hz : z ∈ c.dom
  · exact hφ.1.contDiffAt.mul
      ((((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const)
  · have hz' : z ∉ tsupport φ := fun hx => hz (hφ.2.2 hx)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz'] with t ht
    simp [image_eq_zero_of_notMem_tsupport ht]

/-- In complex dimensions zero and one, a primitive distributional exterior
derivative vanishes. The result is local and requires no compactness
or type restriction. -/
theorem primitive_low_dimension {om : Forms n Y} (ho : Kahler om) (hn : n ≤ 1)
    {u : OneForm n Y} (h : Primitive om u) : Closed u := by
  intro c φ hφ v w
  interval_cases n
  · have he : v = w := Subsingleton.elim _ _
    rw [he, ext, sub_self]
  · have ht := h c _ (hφ.mul_form ho v w) 1 (fun _ => v) (fun _ => w) (fun _ => φ)
      (fun _ => hφ)
    simp only [Fin.sum_univ_one] at ht
    apply ht
    intro z hz e he B hB
    rw [pair_dimension_one ((ho.1 c).2.2 z hz).1 hB he v w, mul_assoc]
end Distributional

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

end
