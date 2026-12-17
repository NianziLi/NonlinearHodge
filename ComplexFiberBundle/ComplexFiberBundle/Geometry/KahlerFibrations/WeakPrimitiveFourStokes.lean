import ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitiveFourPairing
import ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitiveLocalStokes

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- In a single Kähler chart the integral energy formula for an exact
two-form is independent of how an adapted frame varies with the point. -/
theorem localEnergyFour {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    (α : Coord n → Covector n) (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ c.dom) (e : Coord n → Fin n → Coord n)
    (he : ∀ z ∈ c.dom, Adapted (om c z) (e z)) :
    ∫ z, symplecticDensity (om c z) *
      ((∑ i, localExterior α z (e z i) (Complex.I • e z i)) ^ 2 -
        frameNormSq (e z) (localExterior α z) +
        2 * frameMinusSq (e z) (localExterior α z)) ∂chartLebesgue n = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (localStokesFour ho c α α hα hc hs hα.contDiffOn)
  filter_upwards with z
  by_cases hz : z ∈ c.dom
  · have ha (v : Coord n) : localExterior α z v v = 0 := by
      simp [localExterior, altJet]
    rw [pairFour_energy ho c hz _ ha (he z hz)]
  · have hn := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)
    have hf : fderiv ℝ α z = 0 := by
      rw [hn.fderiv_eq]
      change fderiv ℝ (fun _ : Coord n => (0 : Covector n)) z = 0
      rw [fderiv_fun_const]
      rfl
    simp [localExterior, altJet, hf, pairFour, frameNormSq, frameMinusSq]

/-- Pointwise Kähler energy, its change of coordinates, and the
divergence and integral identities of the same inverse-form pairing. -/
theorem pairFour_stokes {om : Forms n Y} (ho : Kahler om) (c : Patch n Y) :
    (∀ x ∈ c.dom, ∀ (T : Bilinear n), (∀ v, T v v = 0) →
      ∀ e : Fin n → Coord n, Adapted (om c x) e →
      pairFour (om c x) T T =
        (∑ i, T (e i) (Complex.I • e i)) ^ 2 - frameNormSq e T + 2 * frameMinusSq e T) ∧
    (∀ x ∈ c.dom, ∀ (d : Patch n Y) (y : Coord n), y ∈ d.dom →
      ∀ (D : Coord n →L[ℝ] Coord n), (∀ v, D (Complex.I • v) = Complex.I • D v) →
      (∀ v w, om c x v w = om d y (D v) (D w)) →
      ∀ S T S' T' : Bilinear n, (∀ v w, S v w = S' (D v) (D w)) →
      (∀ v w, T v w = T' (D v) (D w)) →
      (∀ v, S' v v = 0) → (∀ v, T' v v = 0) →
      pairFour (om c x) S T = pairFour (om d y) S' T') ∧
    (∀ x ∈ c.dom, ∀ j k l : Idx n,
      (∑ i, fderiv ℝ (fun z => weightedFour (om c z) i j k l) x (realFrame n i)) = 0) ∧
    (∀ α : Coord n → Covector n, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ c.dom →
      (∀ β : Coord n → Covector n, ContDiffOn ℝ ∞ β c.dom →
        ∫ z, symplecticDensity (om c z) * pairFour (om c z)
          (localExterior α z) (localExterior β z) ∂chartLebesgue n = 0) ∧
      (∀ e : Coord n → Fin n → Coord n, (∀ z ∈ c.dom, Adapted (om c z) (e z)) →
        ∫ z, symplecticDensity (om c z) *
          ((∑ i, localExterior α z (e z i) (Complex.I • e z i)) ^ 2 -
            frameNormSq (e z) (localExterior α z) +
            2 * frameMinusSq (e z) (localExterior α z)) ∂chartLebesgue n = 0)) := by
  exact ⟨fun _ hx => (pairFour_identity ho c hx).1, fun _ hx => (pairFour_identity ho c hx).2,
    fun _ hx => weightedFour_divergence ho c hx,
    fun α hα hc hs => ⟨fun β => localStokesFour ho c α β hα hc hs,
      localEnergyFour ho c α hα hc hs⟩⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
