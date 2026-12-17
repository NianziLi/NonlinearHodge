import ComplexFiberBundle.Geometry.HodgeVariation.PlanarRellich
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicApproximants
import ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Topology.Order.LiminfLimsup
import ComplexFiberBundle.Geometry.HodgeVariation.FlatSectionLimits

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem smooth_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (h : K ⊆ U) : ∃ (L D : Set ℂ) (φ : ℂ → ℂ),
      IsCompact L ∧ IsCompact D ∧ K ⊆ interior L ∧ L ⊆ D ∧ D ⊆ U ∧
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ D ∧ ∀ z ∈ L, φ z = 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU h
  obtain ⟨D,hD,hLD,hDU⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hL.isClosed hLD
  let φ : ℂ → ℂ := fun z => χ z
  refine ⟨L,D,φ,hL,hD,hKL,hLD.trans interior_subset,hDU,
    Complex.ofRealCLM.contDiff.comp hχ,?_,fun z hz => ?_⟩
  · apply closure_minimal _ hD.isClosed
    intro z hz
    apply interior_subset
    rw [← hs]
    exact fun h' => hz (by simp [φ,show χ z = 0 from h'])
  · simp [φ,(he z).mp hz]

private theorem lp_whole {D : Set ℂ} (hD : IsCompact D) {u : ℂ → ℂ}
    (hs : ∀ z ∉ D, u z = 0) :
    lpNorm u 2 volume = lpNorm u 2 (volume.restrict D) := by
  have e : D.indicator u = u := by
    funext z
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · exact (indicator_of_notMem hz _).trans (hs z hz).symm
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← eLpNorm_indicator_eq_eLpNorm_restrict
    hD.measurableSet.nullMeasurableSet,e]

private theorem lp_prod {D : Set ℂ} (hD : IsCompact D) {u v : ℂ → ℂ} {C : ℝ}
    (hu : ContinuousOn u D) (hv : ContinuousOn v D) (hc : 0 ≤ C)
    (h : ∀ z ∈ D, ‖u z‖ ≤ C) :
    lpNorm (u * v) 2 (volume.restrict D) ≤ C * lpNorm v 2 (volume.restrict D) := by
  have h₁ := lp_compact hD (hu.mul hv)
  have h₂ := lp_compact hD hv
  have h₃ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := u * v) (g := v) (c := C) h₁.aestronglyMeasurable
    ((ae_restrict_mem hD.measurableSet).mono fun z hz => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _)) 2
  have h₄ := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.eLpNorm_ne_top) h₃
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at h₄
  exact h₄

private theorem lp_congr {μ : Measure ℂ} {u v : ℂ → ℂ} (h : u =ᵐ[μ] v) :
    lpNorm u 2 μ = lpNorm v 2 μ := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae h]

private theorem lp_restrict_le {D : Set ℂ} {u : ℂ → ℂ} (h : MemLp u 2 volume) :
    lpNorm u 2 (volume.restrict D) ≤ lpNorm u 2 volume := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem cutoff_bounds {U D : Set ℂ} (hD : IsCompact D) (hDU : D ⊆ U)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ D)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hb : ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict D) ≤ C)
    (hd : Tendsto (fun n => lpNorm (dbar (f n)) 2 (volume.restrict D)) atTop (𝓝 0)) :
    let F := fun n => φ * f n
    (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, tsupport (F n) ⊆ D) ∧
      ∃ C : ℝ, ∀ n, lpNorm (F n) 2 volume ≤ C ∧ lpNorm (dbar (F n)) 2 volume ≤ C := by
  intro F
  have he (n : ℕ) (z : ℂ) (hz : z ∉ D) : F n =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)] with y hy
    exact show φ y * f n y = 0 from by rw [show φ y = 0 from hy,zero_mul]
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ D
    · exact hφ.contDiffAt.mul (hf n z (hDU hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (he n z hz)
  have hS (n : ℕ) : tsupport (F n) ⊆ D := by
    intro z hz
    exact by_contra fun h => notMem_tsupport_iff_eventuallyEq.mpr (he n z h) hz
  have hφ' : ContinuousOn (dbar φ) D := fun z _ =>
    (continuous_dbar (hφ.contDiffAt.of_le (by simp))).continuousWithinAt
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hφ'
  obtain ⟨M,hM⟩ := hb
  obtain ⟨N,hN⟩ := hd.bddAbove_range
  refine ⟨hF,hS,max (|A| * M) (|B| * M + |A| * N),fun n => ?_⟩
  have hf₀ : ContinuousOn (f n) D := fun z hz =>
    (hf n z (hDU hz)).continuousAt.continuousWithinAt
  have hf₁ : ContinuousOn (dbar (f n)) D := fun z hz =>
    (continuous_dbar ((hf n z (hDU hz)).of_le (by simp))).continuousWithinAt
  have hA' : ∀ z ∈ D, ‖φ z‖ ≤ |A| := fun z hz => (hA z hz).trans (le_abs_self _)
  have hB' : ∀ z ∈ D, ‖dbar φ z‖ ≤ |B| := fun z hz => (hB z hz).trans (le_abs_self _)
  constructor
  · rw [lp_whole (u := F n) hD (fun z hz => (he n z hz).self_of_nhds)]
    exact le_max_of_le_left ((lp_prod hD hφ.continuous.continuousOn hf₀ (abs_nonneg A) hA').trans
      (mul_le_mul_of_nonneg_left (hM n) (abs_nonneg A)))
  · have hz (z : ℂ) (hz : z ∉ D) : dbar (F n) z = 0 :=
      (dbar_congr (he n z hz)).trans (dbar_hol (differentiableAt_const _))
    have hg : dbar (F n) =ᵐ[volume.restrict D] dbar φ * f n + φ * dbar (f n) :=
      (ae_restrict_mem hD.measurableSet).mono fun z hz =>
        dbar_mul (hφ.differentiable (by simp) z) ((hf n z (hDU hz)).differentiableAt (by simp))
    rw [lp_whole hD hz,lp_congr hg]
    refine le_max_of_le_right ((lpNorm_add_le (lp_compact hD (hφ'.mul hf₀)) (by norm_num)).trans
      (add_le_add ?_ ?_))
    · exact (lp_prod hD hφ' hf₀ (abs_nonneg B) hB').trans
        (mul_le_mul_of_nonneg_left (hM n) (abs_nonneg B))
    · exact (lp_prod hD hφ.continuous.continuousOn hf₁ (abs_nonneg A) hA').trans
        (mul_le_mul_of_nonneg_left (hN ⟨n,rfl⟩) (abs_nonneg A))

/-- Local L² compactness and holomorphicity of the limit for smooth functions
whose antiholomorphic derivatives converge locally to zero in L². -/
theorem local_rellich (U K : Set ℂ) (hU : IsOpen U) (hK : IsCompact K)
    (hk : K ⊆ U) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hb : ∀ D, IsCompact D → D ⊆ U → ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict D) ≤ C)
    (hd : ∀ D, IsCompact D → D ⊆ U →
      Tendsto (fun n => lpNorm (dbar (f n)) 2 (volume.restrict D)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono σ ∧ (∀ z ∈ K, DifferentiableAt ℂ g z) ∧
      Tendsto (fun n => lpNorm (f (σ n) - g) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨L,D,φ,hL,hD,hKL,hLD,hDU,hφ,hs,he⟩ := smooth_cutoff hK hU hk
  let F := fun n => φ * f n
  obtain ⟨hF,hS,C,hC⟩ := cutoff_bounds hD hDU φ hφ hs f hf (hb D hD hDU) (hd D hD hDU)
  obtain ⟨σ,hσ,g,_,hg,hg'⟩ := planar_rellich F hF hD hS hC
  have hLU := hLD.trans hDU
  have hEq (n) (z) (hz : z ∈ interior L) : F n =ᶠ[𝓝 z] f n := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    exact show φ y * f n y = f n y from by rw [he y (interior_subset hy),one_mul]
  have hDlim : Tendsto (fun n => lpNorm (dbar (F (σ n))) 2 (volume.restrict (interior L)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) ((hd L hL hLU).comp hσ.tendsto_atTop)
    have he' : dbar (F (σ n)) =ᵐ[volume.restrict (interior L)] dbar (f (σ n)) :=
      (ae_restrict_mem isOpen_interior.measurableSet).mono fun z hz => dbar_congr (hEq _ z hz)
    have hf' : ContinuousOn (dbar (f (σ n))) L := fun z hz =>
      (continuous_dbar ((hf _ z (hLU hz)).of_le (by simp))).continuousWithinAt
    rw [lp_congr he']
    exact lp_subset (lp_compact hL hf') interior_subset
  obtain ⟨h,hh,e⟩ := holomorphic_of_approximants isOpen_interior hD (F ∘ σ)
    (fun n => hF (σ n)) (fun n => hS (σ n)) g hg hg' hDlim
  refine ⟨σ,h,hσ,fun z hz => hh.differentiableAt (isOpen_interior.mem_nhds (hKL hz)),?_⟩
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hg'
  have h₀ : h =ᵐ[volume.restrict K] g := e.filter_mono (ae_mono (Measure.restrict_mono_set _ hKL))
  have h₁ : f (σ n) - h =ᵐ[volume.restrict K] F (σ n) - g := by
    filter_upwards [h₀,ae_restrict_mem hK.measurableSet] with z hz hz'
    exact congrArg₂ (· - ·) (hEq (σ n) _ (hKL hz')).self_of_nhds.symm hz
  rw [lp_congr h₁]
  have hcs : HasCompactSupport (F (σ n)) :=
    hD.of_isClosed_subset (isClosed_tsupport _) (hS (σ n))
  exact lp_restrict_le (((hF (σ n)).continuous.memLp_of_hasCompactSupport hcs).sub hg)

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
