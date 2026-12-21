import NonlinearBKNMorphism.Analysis.Integration.Balanced
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiation of a density along the compact fibers of a product chart

The horizontal block of a density-weighted inverse form is a density in
the fiber variable. Its coordinate representatives are smooth in both
variables. A fixed reference measure on the fiber is used only for
integration. Its Jacobians need no differentiability.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.VolumeAtlas

open MeasureTheory Filter
open scoped Topology

variable {F V : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [ChartedSpace V F]
    {μ : Measure F} {ν : Measure V} (A : VolumeAtlas μ ν)

/-- Integration of a density by the given partition of unity. -/
theorem density_integral (f : F → ℝ) (d : Fin A.count → V → ℝ)
    (hd : ∀ i z, z ∈ (A.patch i).chart.target → ContinuousAt (d i) z)
    (he : ∀ i x, x ∈ (A.patch i).chart.source →
      f x = (A.patch i).jac x * d i ((A.patch i).chart x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      ∑ i, ∫ z in tsupport (A.cutoff i), A.cutoff i z * d i z ∂ν := by
  let p (i : Fin A.count) (z : V) := A.cutoff i z * d i z
  have hs (i) : tsupport (p i) ⊆ tsupport (A.cutoff i) := tsupport_mul_subset_left
  have hc (i) : Continuous (p i) := by
    apply continuous_of_tsupport
    intro z hz
    exact (A.regular i).continuous.continuousAt.mul (hd i _ (A.inside i (hs i hz)))
  let r (i : Fin A.count) (x : F) := (A.patch i).jac x * p i ((A.patch i).chart x)
  have h (i) : Integrable (r i) μ ∧
      (∫ x, r i x ∂μ) = ∫ z in tsupport (A.cutoff i), p i z ∂ν := by
    have t := (A.patch i).transfer (p i) (hc i) (A.compact i).mul_right
      ((hs i).trans (A.inside i))
    refine ⟨t.1, t.2.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm⟩
    intro z hz
    by_contra hn
    exact hz (hs i (subset_tsupport _ hn))
  have eq : f = fun x => ∑ i, r i x := by
    funext x
    have hr (i) : r i x = A.weight i x * f x := by
      by_cases hx : x ∈ (A.patch i).chart.source
      · rw [he i x hx, A.represents i x hx]
        unfold r p
        ring
      · have hz : A.weight i x = 0 := by
          by_contra hn
          exact hx (A.subordinate i (subset_tsupport _ hn))
        simp [r, (A.patch i).outside x hx, hz]
    simp only [hr, ← Finset.sum_mul, A.partition, one_mul]
  rw [eq]
  exact ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    (integral_finsetSum _ (fun i _ => (h i).1)).trans
      (Finset.sum_congr rfl fun i _ => (h i).2)⟩

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set B} {b : B}

/-- Local horizontal coefficients on a trivialization, expressed as
densities relative to a fixed fiber measure and as ordinary coordinate
densities on the patches of the fiber. -/
structure FiberColumn (A : VolumeAtlas μ ν) (U : Set B) where
  value : B → F → ℝ
  coord : Fin A.count → B × V → ℝ
  smooth : ∀ i b, b ∈ U → ∀ z, z ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (coord i) (b,z)
  represents : ∀ i b, b ∈ U → ∀ x, x ∈ (A.patch i).chart.source →
    value b x = (A.patch i).jac x * coord i (b, (A.patch i).chart x)

namespace FiberColumn
variable {A} (C : FiberColumn A U)

def push (b : B) : ℝ := ∫ x, C.value b x ∂μ

def localValue (i : Fin A.count) (b : B) (z : V) := A.cutoff i z * C.coord i (b,z)

theorem value_integral (hb : b ∈ U) : Integrable (C.value b) μ ∧
    C.push b = ∑ i, ∫ z in tsupport (A.cutoff i), C.localValue i b z ∂ν := by
  exact A.density_integral (C.value b) (fun i z => C.coord i (b,z))
    (fun i z hz => (C.smooth i b hb z hz).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))
    (fun i => C.represents i b hb)

theorem local_smooth (i : Fin A.count) :
    ContDiffOn ℝ 1 (Function.uncurry (C.localValue i))
      (U ×ˢ tsupport (A.cutoff i)) := by
  rintro ⟨b,z⟩ ⟨hb,hz⟩
  exact (((A.regular i).contDiffAt.comp (b,z) contDiffAt_snd).mul
    (C.smooth i b hb z (A.inside i hz))).contDiffWithinAt

variable [BorelSpace V] [IsFiniteMeasureOnCompacts ν]

theorem push_smooth (ho : IsOpen U) (hb : b ∈ U) : ContDiffAt ℝ 1 C.push b := by
  have h : C.push =ᶠ[𝓝 b] fun y =>
      ∑ i, ∫ z in tsupport (A.cutoff i), C.localValue i y z ∂ν :=
    (ho.eventually_mem hb).mono fun _ hy => (C.value_integral hy).2
  apply ContDiffAt.congr_of_eventuallyEq _ h
  apply ContDiffAt.sum
  intro i _
  have hc : IsCompact (tsupport (A.cutoff i)) := A.compact i
  have hloc : ContDiffOn ℝ (↑(1 : ℕ∞)) (Function.uncurry (C.localValue i))
      (U ×ˢ tsupport (A.cutoff i)) := C.local_smooth i
  exact (hloc.parametric_integral (μ := ν) ho hc (Set.Subset.refl _)
    hc.measure_lt_top.ne).contDiffAt (ho.mem_nhds hb)

omit [BorelSpace V] [IsFiniteMeasureOnCompacts ν] in
theorem coordinate_derivative (ho : IsOpen U) (hb : b ∈ U)
    (i : Fin A.count) (x : F) (hx : x ∈ (A.patch i).chart.source) (u : B) :
    fderiv ℝ (fun a => C.value a x) b u =
      (A.patch i).jac x * fderiv ℝ (C.coord i) (b,(A.patch i).chart x) (u,0) := by
  let z := (A.patch i).chart x
  have h : (fun a => C.value a x) =ᶠ[𝓝 b] fun a => (A.patch i).jac x * C.coord i (a,z) :=
    (ho.eventually_mem hb).mono fun a ha => C.represents i a ha x hx
  have hd := ((C.smooth i b hb _ ((A.patch i).chart.map_source hx)).differentiableAt
    one_ne_zero).hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).prodMk
      (hasFDerivAt_const z b))
  have hh := (hd.const_mul ((A.patch i).jac x)).fderiv
  change fderiv ℝ (fun a => (A.patch i).jac x * C.coord i (a,z)) b = _ at hh
  rw [h.fderiv_eq, hh]
  simp

omit [BorelSpace V] [IsFiniteMeasureOnCompacts ν] in
private theorem slice_derivative (i : Fin A.count) (hb : b ∈ U)
    (z : V) (hz : z ∈ tsupport (A.cutoff i)) (u : B) :
    fderiv ℝ (fun a => C.localValue i a z) b u =
      A.cutoff i z * fderiv ℝ (C.coord i) (b,z) (u,0) := by
  have hd := ((C.smooth i b hb z (A.inside i hz)).differentiableAt
    one_ne_zero).hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).prodMk
      (hasFDerivAt_const z b))
  have hh := (hd.const_mul (A.cutoff i z)).fderiv
  change fderiv ℝ (fun a => C.localValue i a z) b = _ at hh
  rw [hh]
  simp

theorem push_derivative (ho : IsOpen U) (hb : b ∈ U) (u : B) :
    Integrable (fun x => fderiv ℝ (fun a => C.value a x) b u) μ ∧
    fderiv ℝ C.push b u = ∫ x, fderiv ℝ (fun a => C.value a x) b u ∂μ := by
  let d (i : Fin A.count) (z : V) := fderiv ℝ (C.coord i) (b,z) (u,0)
  have hc (i z) (hz : z ∈ (A.patch i).chart.target) : ContinuousAt (d i) z :=
    (((C.smooth i b hb z hz).continuousAt_fderiv one_ne_zero).comp
       (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
  obtain ⟨hi,he⟩ := A.density_integral (fun x => fderiv ℝ (fun a => C.value a x) b u) d hc
    (fun i x hx => C.coordinate_derivative ho hb i x hx u)
  refine ⟨hi, ?_⟩
  let D (i : Fin A.count) (z : V) := fderiv ℝ (fun a => C.localValue i a z) b
  have hk (i) : IsCompact (tsupport (A.cutoff i)) := A.compact i
  have h (i : Fin A.count) :
      HasFDerivAt (fun a => ∫ z in tsupport (A.cutoff i), C.localValue i a z ∂ν)
        (∫ z in tsupport (A.cutoff i), D i z ∂ν) b :=
    hasFDerivAt_integral_of_contDiffOn (ho.mem_nhds hb) (hk i)
      (hk i).measure_lt_top.ne (Set.Subset.refl _) (C.local_smooth i)
  have heq : C.push =ᶠ[𝓝 b] fun y =>
      ∑ i, ∫ z in tsupport (A.cutoff i), C.localValue i y z ∂ν :=
    (ho.eventually_mem hb).mono fun _ hy => (C.value_integral hy).2
  rw [((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).congr_of_eventuallyEq heq).fderiv,
    sum_apply, he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : ContinuousOn (D i) (tsupport (A.cutoff i)) :=
    ((C.local_smooth i).fderiv_left ho (n := 0)).continuousOn.comp
      (f := fun z : V => (b,z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hb,hz⟩)
  rw [ContinuousLinearMap.integral_apply (hd.integrableOn_compact (hk i))]
  exact setIntegral_congr_fun (hk i).measurableSet (fun z hz => C.slice_derivative i hb z hz u)

end FiberColumn
end NonlinearBKNMorphism.Bochner.VolumeAtlas
