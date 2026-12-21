import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect
import NonlinearBKNMorphism.Geometry.KahlerFibrations.DistributionalKahlerTrace
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothAdaptedKahlerFrame

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}

private lemma inverse_apply_self (B : Bilinear n) (hb : B.IsInvertible) (x : Coord n) :
    ContinuousLinearMap.inverse B (B x) = x := by
  rcases hb with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

/-- Although the Hilbert-space construction only needs continuous fields, each
residual is smooth. Recover it by inverting the symplectic pairing on a chart. -/
theorem smooth_residual_on [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    (hA : Kahler A) (V : holomorphicFields n Y) (u : Scalar n Y)
    (c : Patch n Y) : ContDiffOn ℝ ∞ ((residual hA V u).val c) c.dom := by
  intro z hz
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A c z) :=
    (kahler_invertible hA c hz).contDiffAt_map_inverse
  have hp := (hi.comp z ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz))).clm_apply
    (smooth_defect hA V u c hz)
  apply ContDiffAt.contDiffWithinAt
  apply hp.congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with x hx
  rw [Function.comp_apply,defect_pair hA V u c x hx,inverse_apply_self _ (kahler_invertible hA c hx)]

private lemma exterior_test_integrable {c : Patch n Y} {ψ : Coord n → ℝ} (hψ : Test c ψ)
    {α : Coord n → Coord n →L[ℝ] ℝ} (hα : ContDiffOn ℝ ∞ α c.dom) (v w : Coord n) :
    Integrable (fun z => ψ z * exteriorOne α z v w) (chartLebesgue n) := by
  have hd : ContinuousOn (fderiv ℝ α) (tsupport ψ) := fun z hz =>
    ((hα.contDiffAt (c.openDom.mem_nhds (hψ.2.2 hz))).continuousAt_fderiv
      (by simp)).continuousWithinAt
  have he : ContinuousOn (fun z => exteriorOne α z v w) (tsupport ψ) :=
    ((hd.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hd.clm_apply continuousOn_const).clm_apply continuousOn_const)
  exact ((hψ.1.continuous.continuousOn.mul he).integrableOn_compact
    hψ.2.1).integrable_of_forall_notMem_eq_zero (fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz])

/-- A dual test in the sense of Primitive computes the scalar symplectic
trace on the exterior derivative of a smooth one-form. -/
theorem ext_sum_of_trace_test (A : Forms n Y) (c : Patch n Y) (ψ : Coord n → ℝ)
    (hψ : Test c ψ)
    (m : ℕ) (v w : Fin m → Coord n) (φ : Fin m → Coord n → ℝ)
    (hφ : ∀ k, Test c (φ k))
    (htr : ∀ z ∈ c.dom, ∀ e, Adapted (A c z) e → ∀ B : Bilinear n, (∀ a, B a a = 0) →
      (∑ k, φ k z * B (v k) (w k)) = ψ z * ∑ i, B (e i) (Complex.I • e i))
    (α : Coord n → Coord n →L[ℝ] ℝ) (hα : ContDiffOn ℝ ∞ α c.dom)
    (e : Coord n → Fin n → Coord n) (he : ∀ z ∈ c.dom, Adapted (A c z) (e z)) :
    (∑ k, ext α (v k) (w k) (φ k)) =
      ∫ z, ψ z * (∑ i, exteriorOne α z (e z i) (Complex.I • e z i)) ∂chartLebesgue n := by
  have h (k : Fin m) : ext α (v k) (w k) (φ k) =
      ∫ z, φ k z * exteriorOne α z (v k) (w k) ∂chartLebesgue n :=
    weakExterior_smooth (hφ k).1 (hφ k).2.1
      (fun z hz => hα.contDiffAt (c.openDom.mem_nhds ((hφ k).2.2 hz))) _ _
  simp_rw [h]
  rw [← integral_finsetSum _ (fun k _ => exterior_test_integrable (hφ k) hα (v k) (w k))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ c.dom
  · let B := fderiv ℝ α z - (fderiv ℝ α z).flip
    exact htr z hz (e z) (he z hz) B (fun a => sub_self _)
  · have ht (k : Fin m) : φ k z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz ((hφ k).2.2 h))
    have h0 : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hψ.2.2 h))
    simp [ht,h0]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The smooth chart test identities pass to the simultaneous distributional
limit, since only finitely many fixed-direction pairings occur. -/
theorem ext_sum_convergence (hA : Kahler A) {W : ℕ → poissonFields n Y} {β : OneForm n Y}
    (hr : Realizes A W β) (c : Patch n Y) (m : ℕ) (v w : Fin m → Coord n)
    (φ : Fin m → Coord n → ℝ) (hφ : ∀ k, Test c (φ k)) :
    Tendsto (fun i => ∑ k, ext (contractField A (W i) c) (v k) (w k) (φ k))
      atTop (𝓝 (∑ k, ext (β c) (v k) (w k) (φ k))) := by
  apply tendsto_finsetSum
  intro k _
  exact weakExterior_convergence hA hr c (hφ k).1 (hφ k).2.1 (hφ k).2.2 (v k) (w k)

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
