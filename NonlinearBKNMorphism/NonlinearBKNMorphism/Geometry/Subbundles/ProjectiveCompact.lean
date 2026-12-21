import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveBundle
import NonlinearBKNMorphism.Geometry.ParallelTransport.CompactFiberCompleteness

/-!
# Properness and compactness for a projective bundle

The Hopf map from the unit sphere is surjective in every dimension.
This supplies the compact fibres for the actual local trivializations
of the bundle of lines.
-/

noncomputable section
open scoped LinearAlgebra.Projectivization
open Set Metric
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
open Subbundles.Projective537

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hopf_surjective : Function.Surjective (hopf (E := E)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    let c : ℂ := ↑(‖v‖⁻¹)
    have hc : ‖c • v‖ = 1 := by
      rw [norm_smul,show ‖c‖ = ‖v‖⁻¹ from Complex.norm_real _ |>.trans
        (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    refine ⟨⟨c • v,mem_sphere_zero_iff_norm.mpr hc⟩,?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,rfl⟩

variable [FiniteDimensional ℂ E]

instance (priority := low) compact_lines : CompactSpace (ℙ ℂ E) := by
  let : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  exact isCompact_univ_iff.mp ((range_eq_univ.mpr (hopf_surjective (E := E))) ▸
    isCompact_range continuous_hopf)

variable {B S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [T2Space S]
    {m : ℕ} (D : ProjectiveData B S E ι m)

theorem proper_proj [LocallyCompactSpace S] : IsProperMap D.proj := by
  apply NonlinearHodge.PaperGeometry.ProperHorizontalLift.isProperMap_of_compactFiber
    (Y := ℙ ℂ E)
  exact fun s => ⟨D.core.localTriv (D.frames.indexAt s),D.frames.mem_baseSet_at s⟩

instance compact [CompactSpace S] : CompactSpace D.Space := by
  exact isCompact_univ_iff.mp (D.proper_proj.isCompact_preimage isCompact_univ)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

