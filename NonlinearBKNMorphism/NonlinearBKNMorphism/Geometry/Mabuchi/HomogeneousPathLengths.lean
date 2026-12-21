import NonlinearBKNMorphism.Geometry.Mabuchi.HomogeneousRiemannianDistance
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set MeasureTheory Filter Bundle Manifold
open scoped Manifold ContDiff ENNReal Topology
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem velocity_formula {γ : ℝ → M}
    (hc : ContMDiffOn J I 1 γ (Icc (0:ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (show E from mfderivWithin J I γ (Icc (0:ℝ) 1) t (1:ℝ)) =
      fderivWithin ℝ (fun s => chartAt E (γ t) (γ s)) (Icc (0:ℝ) 1) t 1 := by
  rw [((hc t ht).mdifferentiableWithinAt one_ne_zero).mfderivWithin_abuse]
  have hr : range J = Set.univ := Set.eq_univ_of_forall fun z => ⟨z,rfl⟩
  rw [hr,Set.inter_univ]
  rfl

/-- The velocity is continuous as a tangent-bundle valued map even
    though coordinates in the preferred chart may vary discontinuously. -/
private theorem speed_continuous (h : RiemannianMetrics E M) {γ : ℝ → M}
    (hc : ContMDiffOn J I 1 γ (Icc (0:ℝ) 1)) :
    ContinuousOn (curveSpeed E h γ) (Icc (0:ℝ) 1) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(continuousMetric h).toRiemannianMetric⟩
  let v := fun t => mfderivWithin J I γ (Icc (0:ℝ) 1) t (1:ℝ)
  have h₁ : Continuous (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle J ℝ)) :=
    (tangentBundleModelSpaceHomeomorph J).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht := hc.continuousOn_tangentMapWithin le_rfl
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one))
  have hv : ContinuousOn (fun t => (⟨γ t,v t⟩ : TangentBundle I M)) (Icc (0:ℝ) 1) :=
    ht.comp h₁.continuousOn (fun _ h => h)
  have hi := ContinuousOn.inner_bundle (F := E) (E := TangentSpace I)
    (b := γ) (v := v) (w := v) hv hv
  apply hi.sqrt.congr
  intro t ht
  change curveSpeed E h γ t = Real.sqrt (h.val (γ t) (v t) (v t))
  unfold curveSpeed
  dsimp only
  rw [← velocity_formula hc ht]

private theorem path_length (h : RiemannianMetrics E M) {γ : ℝ → M}
    (hc : ContMDiffOn J I 1 γ (Icc (0:ℝ) 1)) :
    letI := metricENorm h.val
    pathELength I γ 0 1 = ENNReal.ofReal (∫ s in Icc (0:ℝ) 1, curveSpeed E h γ s) := by
  let := metricENorm h.val
  have hi : IntegrableOn (curveSpeed E h γ) (Icc (0:ℝ) 1) volume :=
    (speed_continuous h hc).integrableOn_compact isCompact_Icc
  have hp : ∀ t, 0 ≤ curveSpeed E h γ t := fun _ => Real.sqrt_nonneg _
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  unfold curveSpeed
  dsimp only
  rw [← velocity_formula hc ht]
  rfl

/-- The infimum of the integrals in the preferred charts agrees with
    the distance defined using the extended Riemannian path lengths. -/
theorem lengthDistance_eq_dist (h : RiemannianMetrics E M)
    (hd : letI := metricENorm h.val
          ∀ x y : M, edist x y = riemannianEDist I x y) :
    lengthDistance E h = (dist : M → M → ℝ) := by
  let := metricENorm h.val
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := metricSMul h.val
  funext x y
  let L : Set ℝ := {r | ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
    ContMDiffOn J I 1 γ (Icc (0:ℝ) 1) ∧ r = ∫ t in Icc (0:ℝ) 1, curveSpeed E h γ t}
  have lo : ∀ r ∈ L, dist x y ≤ r := by
    rintro _ ⟨γ,hx,hy,hc,rfl⟩
    have hl := riemannianEDist_le_pathELength hc hx hy zero_le_one
    rw [← hd,edist_dist,path_length h hc] at hl
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg (fun _ => Real.sqrt_nonneg _))).mp hl
  have hi : ∀ ε : ℝ, 0 < ε → ∃ r ∈ L, r < dist x y + ε := by
    intro ε hε
    have hp := add_pos_of_nonneg_of_pos (dist_nonneg (x := x) (y := y)) hε
    have hl : riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
      rw [← hd,edist_dist,ENNReal.ofReal_lt_ofReal_iff hp]
      exact lt_add_of_pos_right _ hε
    obtain ⟨γ,hx,hy,hc,hγ⟩ := exists_lt_of_riemannianEDist_lt hl
    rw [path_length h hc, ENNReal.ofReal_lt_ofReal_iff hp] at hγ
    exact ⟨_,⟨γ,hx,hy,hc,rfl⟩,hγ⟩
  change sInf L = dist x y
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r,hr,hr'⟩ := hi ε hε
    have hb : BddBelow L := ⟨dist x y, fun _ hu => lo _ hu⟩
    exact (csInf_le hb hr).trans hr'.le
  · obtain ⟨r,hr,_⟩ := hi 1 zero_lt_one
    exact le_csInf ⟨r,hr⟩ lo

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
