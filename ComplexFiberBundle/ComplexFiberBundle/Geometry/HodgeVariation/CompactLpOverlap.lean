import ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.FlatSectionLimits

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open LinearizedHodge


variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L}

/-- If a family has all its coordinate L² norms bounded by the same constant on a finite
atlas of compact windows covering the curve by their interiors, then the
family is L² bounded on every compact subset in any other chart. -/
theorem compact_L2_change_bound {k : ℕ} (s : ℕ → Sec J) (i : Fin k → ι) (W : Fin k → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (C : ℝ) (hb : ∀ a l n, lpNorm (fun z => (Module.finBasis ℂ L).coord l ((s n).val (i a) z))
      2 (volume.restrict (W a)) ≤ C)
    (k₀ : ι) (D : Set ℂ) (hD : IsCompact D) (hi : D ⊆ (j.e k₀).target)
    (t : Fin (Module.finrank ℂ L)) :
    ∃ B : ℝ, ∀ n, lpNorm (fun z => (Module.finBasis ℂ L).coord t ((s n).val k₀ z))
      2 (volume.restrict D) ≤ B := by
  let e := Module.finBasis ℂ L
  have hs (n : ℕ) (a : ι) (l : Fin (Module.finrank ℂ L)) :
      ContinuousOn (fun z => e.coord l ((s n).val a z)) (j.e a).target :=
    fun z hz => ((s n).property.2.1 a z hz (e.coord l)).continuousAt.continuousWithinAt
  refine lp_compact_bound (fun n z => e.coord t ((s n).val k₀ z))
    (fun n => hs n k₀ t) hD ?_
  intro z hz
  obtain ⟨a,ha,ha'⟩ := hc ((j.e k₀).symm z)
  let T := CurveStokes.overlap j k₀ (i a)
  have hzT : z ∈ T.source := ⟨hi hz,ha⟩
  have hn : T.source ∩ T ⁻¹' W a ∈ 𝓝 z :=
    inter_mem (T.open_source.mem_nhds hzT)
      (T.continuousAt hzT (mem_interior_iff_mem_nhds.mp ha'))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let K := Metric.closedBall z r
  have hK : IsCompact K := isCompact_closedBall z r
  have hKi : K ⊆ (j.e k₀).target := fun _ hy => (hr' hy).1.1
  have hKa : ∀ y ∈ K, (j.e k₀).symm y ∈ (j.e (i a)).source :=
    fun _ hy => (hr' hy).1.2
  have hKT : T '' K ⊆ W a := image_subset_iff.mpr (fun _ hy => (hr' hy).2)
  obtain ⟨M,hC,h⟩ := local_L2_change_nonneg J k₀ (i a) K hK hKi hKa t
  refine ⟨K,Metric.closedBall_mem_nhds z hr,hK,hKi,
    M * ∑ _l : Fin (Module.finrank ℂ L), C,fun n => ?_⟩
  let F := fun y => J.g k₀ (i a) ((j.e k₀).symm y) ((s n).val (i a) (T y))
  have he : (fun y => e.coord t ((s n).val k₀ y)) =ᵐ[volume.restrict K]
      (fun y => e.coord t (F y)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have he := (s n).property.2.2 k₀ (i a) ((j.e k₀).symm y)
      ((j.e k₀).map_target (hKi hy)) (hKa y hy)
    rw [(j.e k₀).right_inv (hKi hy),one_smul] at he
    exact congrArg (e.coord t) he
  have hW' (l) := (hs n (i a) l).mono (hw a)
  calc
    _ = lpNorm (fun y => e.coord t (F y)) 2 (volume.restrict K) := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae he]
    _ ≤ M * ∑ l, lpNorm (fun y => e.coord l ((s n).val (i a) y)) 2
        (volume.restrict (T '' K)) := h ((s n).val (i a)) (fun l => (hW' l).mono hKT)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      (lp_subset (lp_compact (hW a) (hW' l)) hKT).trans (hb a l n)) hC

theorem compact_L2_change {k : ℕ} (s : ℕ → Sec J) (i : Fin k → ι) (W : Fin k → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hb : ∀ a l n, lpNorm (fun z => (Module.finBasis ℂ L).coord l ((s n).val (i a) z))
      2 (volume.restrict (W a)) ≤ 1)
    (k₀ : ι) (D : Set ℂ) (hD : IsCompact D) (hi : D ⊆ (j.e k₀).target)
    (t : Fin (Module.finrank ℂ L)) :
    ∃ C : ℝ, ∀ n, lpNorm (fun z => (Module.finBasis ℂ L).coord t ((s n).val k₀ z))
      2 (volume.restrict D) ≤ C := by
  exact compact_L2_change_bound s i W hW hw hc 1 hb k₀ D hD hi t

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
