import NonlinearBKNMorphism.Analysis.Schwarz.ParallelFrame
import NonlinearBKNMorphism.Analysis.Schwarz.RawParallel

/-!
# The radial variation fields along a chart segment

Transport the prescribed terminal orthonormal vectors back along the
segment and multiply them by the time variable. The covariant derivative
of each of the resulting fields is the corresponding transported vector.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz

open ChernLu.Normal Complex Filter Set Bochner NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff

section Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {M : V → V →L[ℂ] V} {P c : ℝ → V} {t : ℝ}

theorem parallel_variation (hP : ContDiffAt ℝ ∞ P t)
    (hd : HasDerivAt P (-(chernSymbol M (c t) (deriv c t) (P t))) t) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (t:ℂ) • P t) t ∧
    deriv (fun t : ℝ => (t:ℂ) • P t) t +
      chernSymbol M (c t) (deriv c t) ((t:ℂ) • P t) = P t := by
  rw [map_smul]
  simp only [Complex.coe_smul]
  refine ⟨contDiffAt_id.smul hP, ?_⟩
  have he := ((hasDerivAt_id' t).smul hd).deriv
  rw [show deriv (fun s : ℝ => s • P s) t = _ from he, one_smul, smul_neg]
  abel

end Radial

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

theorem raw_parallel_frame (s : S) {c : ℝ → Model B} {a b : ℝ}
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t)
    (ht : ∀ t ∈ Icc a b, (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target)
    (hab : a ≤ b) (w : Index B → Model B)
    (hw : ∀ i j, inner ℂ (rawMetric Ω hΩ s (c b) (w i)) (w j) = if i = j then 1 else 0) :
    ∃ P : Index B → ℝ → Model B, (∀ i, P i b = w i) ∧
      (∀ i t, t ∈ Icc a b → ContDiffAt ℝ ∞ (P i) t ∧
        HasDerivAt (P i) (-(chernSymbol (rawMetric Ω hΩ s) (c t) (deriv c t) (P i t))) t) ∧
      ∀ i j t, t ∈ Icc a b → inner ℂ (rawMetric Ω hΩ s (c t) (P i t)) (P j t) =
        if i = j then 1 else 0 := by
  obtain ⟨P,hP,hd,hg⟩ := parallel_frame (M := rawMetric Ω hΩ s) hc
    (fun t h => rawMetric_smooth Ω hΩ s (ht t h))
    (fun t h => rawMetric_isUnit Ω hΩ s (ht t h))
    (fun _ _ => Eventually.of_forall (rawMetric_star Ω hΩ s)) (right_mem_Icc.mpr hab) w
  exact ⟨P,hP,hd,fun i j t h => (hg i j t h).trans (hw i j)⟩

end NonlinearBKNMorphism.Schwarz

