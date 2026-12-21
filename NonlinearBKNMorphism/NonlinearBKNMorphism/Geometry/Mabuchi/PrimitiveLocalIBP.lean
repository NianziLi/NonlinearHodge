import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ}

private theorem primitive_component_ibp {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) {W : Coord n → Coord n}
    (hw : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ W x) (v : Coord n) (L : Coord n →L[ℝ] ℝ) :
    Integrable (fun z => fderiv ℝ f z v * L (W z)) (chartLebesgue n) ∧
    Integrable (fun z => f z * L (fderiv ℝ W z v)) (chartLebesgue n) ∧
    (∫ z, f z * L (fderiv ℝ W z v) ∂chartLebesgue n) =
      -(∫ z, fderiv ℝ f z v * L (W z) ∂chartLebesgue n) := by
  let g := fun z => L (W z)
  have hg (z) (hz : z ∈ tsupport f) : ContDiffAt ℝ ∞ g z :=
    L.contDiff.contDiffAt.comp z (hw z hz)
  have hc : ContinuousOn g (tsupport f) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hdf : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg : ContinuousOn (fun z => fderiv ℝ g z v) (tsupport f) :=
    fun z hz => (((hg z hz).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hi : Integrable (fun z => fderiv ℝ f z v * g z) (chartLebesgue n) := by
    apply ((hdf.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
    intro z hz
    have hn : z ∉ tsupport (fderiv ℝ f) := fun h => hz (tsupport_fderiv_subset ℝ h)
    simp [image_eq_zero_of_notMem_tsupport hn]
  have hj : Integrable (fun z => f z * fderiv ℝ g z v) (chartLebesgue n) :=
    ((hf.continuous.continuousOn.mul hdg).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have h0 : Integrable (fun z => f z * g z) (chartLebesgue n) :=
    ((hf.continuous.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have he : (fun z => f z * L (fderiv ℝ W z v)) = fun z => f z * fderiv ℝ g z v := by
    funext z
    by_cases hz : z ∈ tsupport f
    · have e : fderiv ℝ g z = L.comp (fderiv ℝ W z) :=
        (L.hasFDerivAt.comp z ((hw z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [e]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [he]
  exact ⟨hi,hj,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj h0
    (fun z _ => hf.differentiable (by simp) z) (fun z hz => (hg z hz).differentiableAt (by simp))⟩

/-- Coordinate integration by parts for a vector field smooth near the support
of a scalar test. The divergence uses the same real coordinates as chart Lebesgue measure. -/
theorem local_primitive_ibp {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) {W : Coord n → Coord n}
    (hw : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ W x) :
    (∫ z, fderiv ℝ f z (W z) ∂chartLebesgue n) =
      -(∫ z, f z * (∑ j : Fin n × Bool, (realFrame n).coord j
        (fderiv ℝ W z (realFrame n j))) ∂chartLebesgue n) := by
  let b := realFrame n
  let L := fun j => (b.coord j).toContinuousLinearMap
  have h (j : Fin n × Bool) := primitive_component_ibp hf hk hw (b j) (L j)
  have hsum : (fun z => fderiv ℝ f z (W z)) =
      fun z => ∑ j, fderiv ℝ f z (b j) * L j (W z) := by
    funext z
    calc
      _ = fderiv ℝ f z (∑ i, b.repr (W z) i • b i) :=
        congrArg (fderiv ℝ f z) (b.sum_repr (W z)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
        rfl
  rw [hsum]
  change _ = -(∫ z, f z * (∑ j, L j (fderiv ℝ W z (b j))) ∂chartLebesgue n)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (h i).1),
    integral_finsetSum _ (fun i _ => (h i).2.1)]
  simp only [fun i => (h i).2.2,Finset.sum_neg_distrib,neg_neg]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
