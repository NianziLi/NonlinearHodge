import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionChange

/-!
# Local integration of vertical top-degree coefficients

In each submersion chart the coefficient already includes the vertical
volume density. Integration uses the same compactly supported partition
as scalar pushforward. Only the part above the given base chart needs
to be smooth. No assumption on the shape of a chart domain is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)

/-- Vertical integration in a single chart, before summation. -/
def slice (ν : Measure V) (h : B × V → ℝ) (b : B) : ℝ :=
  ∫ z, h (b,z) ∂ν

/-- Coefficients supported inside their respective chart domains. -/
def Supported (g : Fin P.count → B × V → ℝ) : Prop :=
  ∀ i, HasCompactSupport (g i) ∧ tsupport (g i) ⊆ (P.patch i).chart.target

def SmoothAbove (g : Fin P.count → B × V → ℝ) : Prop :=
  ∀ i t, t.1 ∈ q.target → ContDiffAt ℝ ∞ (g i) t

def RegularCoeff (h : Fin P.count → B × V → ℝ) : Prop :=
  ∀ i t, t ∈ (P.patch i).chart.target → t.1 ∈ q.target → ContDiffAt ℝ ∞ (h i) t

def cutoff (i : Fin P.count) :=
  ChartCutoff.extend (P.patch i).chart (P.weight i)

def localize (h : Fin P.count → B × V → ℝ) (i : Fin P.count) (t : B × V) :=
  P.cutoff i t * h i t

def integrate (g : Fin P.count → B × V → ℝ) (b : B) :=
  ∑ i, slice ν (g i) b

def fiberIntegral (h : Fin P.count → B × V → ℝ) :=
  P.integrate (P.localize h)

theorem cutoff_supported : P.Supported P.cutoff :=
  fun i => ⟨ChartCutoff.compact _ _ (P.compact i) (P.support i),
    ChartCutoff.inside _ _ (P.compact i) (P.support i)⟩

theorem cutoff_smooth (i : Fin P.count) : ContDiff ℝ ∞ (P.cutoff i) :=
  ChartCutoff.smooth _ _
    (fun _ hy => (P.inverse i).contMDiffAt ((P.patch i).chart.open_target.mem_nhds hy))
    (P.compact i) (P.support i) (P.smooth i)

theorem cutoff_eq (i : Fin P.count) (x : X) (hx : x ∈ (P.patch i).chart.source) :
    P.cutoff i ((P.patch i).chart x) = P.weight i x :=
  ChartCutoff.read _ _ hx

theorem localize_supported (h : Fin P.count → B × V → ℝ) : P.Supported (P.localize h) :=
  fun i => ⟨(P.cutoff_supported i).1.mul_right,
    tsupport_mul_subset_left.trans (P.cutoff_supported i).2⟩

variable {P} {g h : Fin P.count → B × V → ℝ}

theorem RegularCoeff.localize (hh : P.RegularCoeff h) : P.SmoothAbove (P.localize h) := by
  intro i t ht
  by_cases hu : t ∈ (P.patch i).chart.target
  · exact (P.cutoff_smooth i).contDiffAt.mul (hh i t hu ht)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun he => hu ((P.localize_supported h i).2 he)))

theorem fiberIntegral_congr (b : B) (he : ∀ i z, (b,z) ∈ (P.patch i).chart.target →
    g i (b,z) = h i (b,z)) : P.fiberIntegral g b = P.fiberIntegral h b := by
  unfold fiberIntegral integrate slice
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : (b,z) ∈ (P.patch i).chart.target
  · simp only [localize, he i z hz]
  have hn : P.cutoff i (b,z) = 0 := by
    by_contra hn
    exact hz ((P.cutoff_supported i).2 (subset_tsupport _ hn))
  simp only [localize, hn, zero_mul]

theorem fiberIntegral_scale (r : ℝ) (b : B) :
    P.fiberIntegral (fun i t => r * h i t) b = r * P.fiberIntegral h b := by
  simp only [fiberIntegral, integrate, slice, localize,
    mul_left_comm _ r, integral_const_mul, Finset.mul_sum]

omit [NormedSpace ℝ B] [NormedSpace ℝ V] [MeasurableSpace B] [MeasurableSpace V] in
theorem slice_compact_of_compact {h : B × V → ℝ} (hc : HasCompactSupport h) (b : B) :
    HasCompactSupport (fun z => h (b,z)) := by
  have hk := hc.image continuous_snd
  exact hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun z hz => ⟨(b,z),subset_tsupport _ hz,rfl⟩) hk.isClosed)

variable [BorelSpace V] [ν.IsAddHaarMeasure]

omit [MeasurableSpace B] in
theorem slice_smooth {h : B × V → ℝ} (hc : HasCompactSupport h)
    {U : Set B} (ho : IsOpen U) (hr : ∀ t : B × V, t.1 ∈ U → ContDiffAt ℝ ∞ h t) :
    ContDiffOn ℝ ∞ (slice ν h) U := by
  let K := Prod.snd '' tsupport h
  have hk : IsCompact K := hc.image continuous_snd
  have he : slice ν h = fun b => ∫ z in K, h (b,z) ∂ν := by
    funext b
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      by_contra hn
      exact hz ⟨(b,z),subset_tsupport _ hn,rfl⟩)).symm
  have hs : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (Function.uncurry (fun (b : B) (z : V) => h (b,z))) (U ×ˢ K) :=
    fun t ht => (hr t ht.1).contDiffWithinAt
  rw [he]
  exact hs.parametric_integral (μ := ν) ho hk (Set.Subset.refl _) hk.measure_lt_top.ne

theorem Supported.integrable (hc : P.Supported g) (hs : P.SmoothAbove g)
    {b : B} (hb : b ∈ q.target) (i : Fin P.count) :
    Integrable (fun z => g i (b,z)) ν := by
  have h : Continuous (fun z => g i (b,z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hs i (b,z) hb).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  exact h.integrable_of_hasCompactSupport (slice_compact_of_compact (hc i).1 b)

theorem Supported.smooth (hc : P.Supported g) (hs : P.SmoothAbove g) :
    ContDiffOn ℝ ∞ (P.integrate g) q.target :=
  ContDiffOn.sum fun i _ => slice_smooth (hc i).1 q.open_target (hs i)

theorem RegularCoeff.smooth (hh : P.RegularCoeff h) :
    ContDiffOn ℝ ∞ (P.fiberIntegral h) q.target :=
  (P.localize_supported h).smooth hh.localize

theorem fiberIntegral_sub (hg : P.RegularCoeff g) (hh : P.RegularCoeff h)
    {b : B} (hb : b ∈ q.target) :
    P.fiberIntegral (fun i t => g i t - h i t) b = P.fiberIntegral g b - P.fiberIntegral h b := by
  unfold fiberIntegral integrate
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [localize, slice, mul_sub]
  exact integral_sub ((P.localize_supported g).integrable hg.localize hb i)
    ((P.localize_supported h).integrable hh.localize hb i)

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

