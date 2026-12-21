import NonlinearBKNMorphism.Analysis.Integration.BalancedAtlas

/-!
# Smoothness in all orders for the pushforward metric

The cutoff is independent of the base parameter. Absorb it in the
fiber measure, so that C¹ regularity of the partition of unity never
limits the order of differentiation of the integrated coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Filter
open scoped Topology ContDiff

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace VolumeAtlas
variable (C : VolumeAtlas δ dV)

/-- The local cutoff takes values in the unit interval, including
outside its volume chart. -/
theorem cutoff_bounds (a : Fin C.count) (z : V) : C.cutoff a z ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hz : C.cutoff a z = 0
  · simp [hz]
  have h := C.inside a (subset_tsupport _ hz)
  have r := C.represents a _ ((C.patch a).chart.map_target h)
  rw [(C.patch a).chart.right_inv h] at r
  rw [← r]
  exact ⟨C.nonneg _ _, (Finset.single_le_sum
    (f := fun j => C.weight j ((C.patch a).chart.symm z))
    (fun j _ => C.nonneg j _) (Finset.mem_univ a)).trans_eq (C.partition _)⟩

def cutoffMeasure (a : Fin C.count) : Measure V :=
  dV.withDensity (fun z => ENNReal.ofReal (C.cutoff a z))

theorem cutoffMeasure_le (a : Fin C.count) : C.cutoffMeasure a ≤ dV := by
  calc
    _ ≤ dV.withDensity 1 := by
      apply withDensity_mono
      exact Eventually.of_forall fun z => ENNReal.ofReal_le_one.mpr (C.cutoff_bounds a z).2
    _ = _ := withDensity_one

variable [BorelSpace V]

theorem cutoff_integral (a : Fin C.count) (f : V → ℝ) :
    (∫ z in tsupport (C.cutoff a), f z ∂C.cutoffMeasure a) =
      ∫ z in tsupport (C.cutoff a), C.cutoff a z * f z ∂dV := by
  have m := (C.regular a).continuous.measurable.ennreal_ofReal
  rw [cutoffMeasure, restrict_withDensity (isClosed_tsupport _).measurableSet,
    integral_withDensity_eq_integral_toReal_smul m (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (C.cutoff_bounds a _).1, smul_eq_mul]

namespace FiberColumn
variable {C} {U : Set B} (K : FiberColumn C U) [IsFiniteMeasureOnCompacts dV]

omit [MeasurableSpace B] in
theorem push_regular {r : ℕ∞} (ho : IsOpen U) {b : B} (hb : b ∈ U)
    (h : ∀ a x, x ∈ U → ∀ z, z ∈ (C.patch a).chart.target →
      ContDiffAt ℝ r (K.coord a) (x,z)) : ContDiffAt ℝ r K.push b := by
  have eq : K.push =ᶠ[𝓝 b] fun y =>
      ∑ a, ∫ z in tsupport (C.cutoff a), K.coord a (y,z) ∂C.cutoffMeasure a := by
    filter_upwards [ho.mem_nhds hb] with y hy
    rw [(K.value_integral hy).2]
    exact Finset.sum_congr rfl fun a _ => (C.cutoff_integral a (fun z => K.coord a (y,z))).symm
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  apply ContDiffAt.sum
  intro a _
  have hc : IsCompact (tsupport (C.cutoff a)) := C.compact a
  have hfin := (C.cutoffMeasure_le a (tsupport (C.cutoff a))).trans_lt hc.measure_lt_top
  have hd : ContDiffOn ℝ r (Function.uncurry (fun x z => K.coord a (x,z)))
      (U ×ˢ tsupport (C.cutoff a)) := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    exact (h a x hx z (C.inside a hz)).contDiffWithinAt
  exact (hd.parametric_integral (μ := C.cutoffMeasure a) ho hc
    (Set.Subset.refl _) hfin.ne).contDiffAt (ho.mem_nhds hb)

end FiberColumn
end VolumeAtlas

namespace FiberBlocks
variable [BorelSpace V] [Measure.IsAddHaarMeasure dV]
    (P : FiberBlocks g A C π) {r : ℕ∞}

/-- Arbitrary orders of differentiability on the source coefficients
descend along the fiber. This includes infinite order. -/
theorem push_regular
    (h : ∀ p j l z, z ∈ (T.patch p).chart.target → ContDiffAt ℝ r (g.D p j l) z)
    (i : Fin A.count) (j l : Fin A.dim) (y : B) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ r (P.push i j l) y :=
  (P.column i j l).push_regular (A.patch i).chart.open_target hy fun a x hx z hz =>
    h _ _ _ _ (P.in_product i x hx a z hz)

namespace ComplexProjection
variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [Nonempty F]
    {P : FiberBlocks g A C π} (D : P.ComplexProjection) (O : P.Transitions) (hm : 2 < A.dim)

include O hm in
theorem regular_of_source
    (h : ∀ p j l z, z ∈ (T.patch p).chart.target → ContDiffAt ℝ r (g.D p j l) z)
    (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    (hJ : ContDiffAt ℝ r (fun z => D.J i ((A.patch i).chart.symm z)) y)
    {u v : B → B} (hu : ContDiffAt ℝ r u y) (hv : ContDiffAt ℝ r v y) :
    ContDiffAt ℝ r (D.volume i) y ∧
      ContDiffAt ℝ r (fun z => D.localMetric i z (u z) (v z)) y :=
  D.regular O hm i y hy (fun j l => P.push_regular h i j l y hy) hJ hu hv

include O hm in
/-- In complex coordinates the complex structure is constant. -/
theorem smooth_complex [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    (h : ∀ p j l z, z ∈ (T.patch p).chart.target → ContDiffAt ℝ ∞ (g.D p j l) z)
    (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    (hJ : ∀ s, s ∈ (A.patch i).chart.source → ∀ u, D.J i s u = Complex.I • u)
    {u v : B → B} (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y) :
    ContDiffAt ℝ ∞ (D.volume i) y ∧
      ContDiffAt ℝ ∞ (fun z => D.localMetric i z (u z) (v z)) y := by
  apply D.regular_of_source O hm (r := ⊤) h i y hy _ hu hv
  let c := (A.patch i).chart
  apply (contDiffAt_const (c := D.J i (c.symm y))).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  ext w
  rw [hJ _ (c.map_target hz), hJ _ (c.map_target hy)]

end ComplexProjection
end FiberBlocks
end NonlinearBKNMorphism.Bochner
