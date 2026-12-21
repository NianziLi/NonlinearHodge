import NonlinearBKNMorphism.Analysis.ChernLu.GreenFlux

/-!
# The Green formulas on a balanced base

The one-forms are given by their first-order values. The relation between
their exterior derivatives and the two mixed traces, the integrability of
the traces, and the vanishing of the boundary integrals are proved below.
-/
noncomputable section

open Complex Filter MeasureTheory Measure
open scoped Topology Manifold

namespace NonlinearBKNMorphism.ChernLu.Frame
open NonlinearBKNMorphism.Bochner

variable {E M T V : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace M] [ChartedSpace E M]
  {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
  (t : ∀ p, Frame B v p T)

/-- Local regularity and compatibility with the metric in the unitary
frames. The statements hold for nonholomorphic sections as well. -/
structure MetricFrames : Prop where
  smooth : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p)
  unitaryX : ∀ p i, UnitaryAt ((t p).P i + (t p).C i) (chartAt E p p)
  unitaryY : ∀ p i, UnitaryAt ((t p).Q i + (t p).D i) (chartAt E p p)

/-- k = −1 selects the (1,0) derivative and k = 1 the (0,1) derivative. -/
def traceFlux (k : ℝ) (p : M) : ℝ :=
  ∑ i, Flux.localTrace k ((t p).P i + (t p).C i) ((t p).Q i + (t p).D i)
    (t p).a (chartAt E p p) (B p i) (I • B p i)

theorem prime_flux (h : MetricFrames t) (p : M) :
    traceFlux t (-1) p = (t p).primeNorm - (t p).primeTrace := by
  unfold traceFlux primeNorm primeTrace
  dsimp only
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Flux.prime (h.unitaryX p i) (h.unitaryY p i)
    (h.smooth p) _ _

theorem bar_flux (h : MetricFrames t) (p : M) :
    traceFlux t 1 p = (t p).barNorm - (t p).barTrace := by
  unfold traceFlux barNorm barTrace
  dsimp only
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Flux.bar (h.unitaryX p i) (h.unitaryY p i)
    (h.smooth p) _ _

/-- Transition from the coordinates used for the connection to a chart
of the finite volume atlas. -/
def transition (c : OpenPartialHomeomorph M E) (p : M) :=
  c ∘ (chartAt E p).symm

omit [NormedSpace ℂ E] in
@[simp] theorem transition_center (c : OpenPartialHomeomorph M E) (p : M) :
    transition c p (chartAt E p p) = c p := by
  simp [transition, (chartAt E p).left_inv (mem_chart_source E p)]

/-- The supplied scalar one-form is the unitary-frame pairing
−Re ⟨D_{Jr} a − k i D_r a, a⟩ / 4 on the real coordinate axes.
The derivative of this pairing is not part of the input. -/
structure CurrentAt (k : ℝ) (c : OpenPartialHomeomorph M E) (p : M)
    (α : E → E →L[ℝ] ℝ) (r w : Fin n → E) : Prop where
  transition_smooth : ContDiffAt ℝ 2 (transition c p) (chartAt E p p)
  frameX : ∀ i, fderiv ℝ (transition c p) (chartAt E p p) (B p i) = r i
  frameY : ∀ i, fderiv ℝ (transition c p) (chartAt E p p) (I • B p i) = w i
  x : ∀ i, Flux.pullComponent α (transition c p) (B p i) =ᶠ[𝓝 (chartAt E p p)]
    (-(4 : ℝ)⁻¹) • Flux.component (-k) (t p).a ((t p).dy i (t p).a) ((t p).dx i (t p).a)
  y : ∀ i, Flux.pullComponent α (transition c p) (I • B p i) =ᶠ[𝓝 (chartAt E p p)]
    (4 : ℝ)⁻¹ • Flux.component k (t p).a ((t p).dx i (t p).a) ((t p).dy i (t p).a)

theorem CurrentAt.trace {k : ℝ} {c : OpenPartialHomeomorph M E} {p : M}
    {α : E → E →L[ℝ] ℝ} {r w : Fin n → E}
    (h : CurrentAt t k c p α r w) (hα : DifferentiableAt ℝ α (c p)) :
    traceFlux t k p = ∑ i, (fderiv ℝ α (c p) (r i) (w i) - fderiv ℝ α (c p) (w i) (r i)) := by
  apply Finset.sum_congr rfl
  intro i _
  have hv := Flux.alternating (X := (t p).P i + (t p).C i)
    (Y := (t p).Q i + (t p).D i) (a := (t p).a) (k := k) (α := α)
    (by rwa [transition_center]) h.transition_smooth (B p i) (I • B p i)
    (h.x i) (h.y i)
  rw [transition_center, h.frameX, h.frameY] at hv
  exact hv.symm

variable [MeasurableSpace E] [MeasurableSpace M]
  {μ : Measure M} {ν : Measure E} {A : VolumeAtlas μ ν} {g : Balanced A n}

/-- A global scalar one-form with the above values in each chart.
The primitive includes the vector field dual to these values with
respect to the inverse form, required by balanced integration. -/
def IsCurrent (k : ℝ) (a : Primitive g) : Prop :=
  ∀ i p, p ∈ (A.patch i).chart.source →
    CurrentAt t k (A.patch i).chart p (a.α i) (g.v i p) (g.w i p)

theorem current_localized {k : ℝ} {a : Primitive g} (h : IsCurrent t k a) :
    LocalizedDifferential μ ν (traceFlux t k) := by
  apply a.localized
  intro i p hp
  exact CurrentAt.trace _ (h i p hp)
    ((a.smooth i _ ((A.patch i).chart.map_source hp)).differentiableAt one_ne_zero)

omit [TopologicalSpace M] in
theorem green_step {f r b : M → ℝ} (hf : Integrable f μ) (hb : Integrable b μ)
    (h : Integrable (fun p => f p - r p + b p) μ ∧
      (∫ p, (f p - r p + b p) ∂μ) = 0) :
    Integrable r μ ∧ (∫ p, f p ∂μ) = (∫ p, r p ∂μ) - ∫ p, b p ∂μ := by
  have hr : Integrable r μ := by
    refine ((hf.add hb).sub h.1).congr (Eventually.of_forall ?_)
    intro p
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  obtain ⟨_, h⟩ := h
  rw [integral_add (f := fun p => f p - r p) (hf.sub hr) hb, integral_sub hf hr] at h
  exact ⟨hr, by linarith⟩

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsAddHaarMeasure ν]

/-- The two Green formulas, including integrability of each mixed trace. -/
theorem green_of_balanced (h : MetricFrames t)
    {a b : Primitive g} (ha : IsCurrent t (-1) a) (hb : IsCurrent t 1 b)
    (hprime : Integrable (fun p => (t p).primeNorm) μ)
    (hbar : Integrable (fun p => (t p).barNorm) μ) :
    Green μ t 0 0 := by
  have hp := localized_stokes μ ν (current_localized t ha)
  have hq := localized_stokes μ ν (current_localized t hb)
  rw [funext (prime_flux t h)] at hp
  rw [funext (bar_flux t h)] at hq
  have p := green_step (r := fun p => (t p).primeTrace) hprime (integrable_zero M ℝ μ)
    (by simpa using hp)
  have q := green_step (r := fun p => (t p).barTrace) hbar (integrable_zero M ℝ μ)
    (by simpa using hq)
  exact ⟨p.2, q.2, p.1, q.1, integrable_zero _ _ _, integrable_zero _ _ _⟩

theorem integrated_of_balanced (h : MetricFrames t)
    {a b : Primitive g} (ha : IsCurrent t (-1) a) (hb : IsCurrent t 1 b)
    (hprime : Integrable (fun p => (t p).primeNorm) μ)
    (hbar : Integrable (fun p => (t p).barNorm) μ) :
    (∫ p, (t p).barNorm ∂μ) = (∫ p, (t p).primeNorm ∂μ) +
      (1/2 : ℝ) * (∫ p, (t p).total ∂μ) := by
  have hG := green_of_balanced t h ha hb hprime hbar
  simpa using integrated μ t hG h.smooth (fun p => (t p).barNorm) (fun _ => rfl)

variable [IsManifold 𝓘(ℝ, E) 2 M] [CompactSpace M] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Corollary 3.15. Smoothness and the unitary connection laws now come
from the supplied gauges. The Green formulas are consequences of Stokes. -/
theorem gap_of_balanced {κ : Type*} [Fintype κ]
    (s : ∀ p, Frame B v p (E × V)) (u : ∀ p, GraphGauge (s p))
    {a b : Primitive g} (ha : IsCurrent s (-1) a) (hb : IsCurrent s 1 b)
    (hprime : Continuous (fun p => (s p).primeNorm))
    (hbar : Continuous (fun p => (s p).barNorm))
    (e : OrthonormalBasis κ ℂ V) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ p, ∃ K, (s p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (s p).GriffithsNonpositive) :
    ((∫ p, (s p).primeNorm ∂μ) + (c/2) * (∫ p, Schwarz.energy v p ∂μ) ≤
      ∫ p, (u p).gauge.defectNorm ∂μ) ∧
    ((∀ p j, DifferentiableAt ℂ ((u p).Γ j) (chartAt E p p, (u p).φ (chartAt E p p))) →
      ∀ p i, v p i = 0) := by
  have hm : MetricFrames s := ⟨fun p => (u p).gauge.smooth, fun p => (u p).gauge.unitaryX,
    fun p => (u p).gauge.unitaryY⟩
  exact gap_in_charts μ s u e
    (green_of_balanced s hm ha hb
      (hprime.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hbar.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
    hc hbase hcurv

end NonlinearBKNMorphism.ChernLu.Frame

