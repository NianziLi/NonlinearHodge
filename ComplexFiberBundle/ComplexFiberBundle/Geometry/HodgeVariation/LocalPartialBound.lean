import ComplexFiberBundle.Geometry.HodgeVariation.BarFourierSymmetry
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPlanarRellich
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open private smooth_cutoff lp_whole lp_prod lp_congr lp_restrict_le from ComplexFiberBundle.Geometry.HodgeVariation.LocalPlanarRellich

theorem local_pair_bound (U : Set ℂ) (hu : IsOpen U) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (K : Set ℂ) (hK : IsCompact K) (hsub : K ⊆ U) :
    ∃ (D : Set ℂ) (A B : ℝ), IsCompact D ∧ D ⊆ U ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ n,
      lpNorm (dbar (fun z => star (f n z))) 2 (volume.restrict K) ≤
        B * lpNorm (f n) 2 (volume.restrict D) + A * lpNorm (dbar (f n)) 2 (volume.restrict D) := by
  obtain ⟨L,D,φ,_,hD,hKL,_,hDU,hφ,hs,h1⟩ := smooth_cutoff hK hu hsub
  have hφt : BarTest U φ :=
    ⟨hφ,IsCompact.of_isClosed_subset hD (isClosed_tsupport _) hs,hs.trans hDU⟩
  have hφ' : ContinuousOn (dbar φ) D := hφt.bar.smooth.continuous.continuousOn
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hφ'
  have hA' : ∀ z ∈ D, ‖φ z‖ ≤ |A| := fun z hz => (hA z hz).trans (le_abs_self _)
  have hB' : ∀ z ∈ D, ‖dbar φ z‖ ≤ |B| := fun z hz => (hB z hz).trans (le_abs_self _)
  refine ⟨D,|A|,|B|,hD,hDU,abs_nonneg _,abs_nonneg _,?_⟩
  intro n
  let F := φ * f n
  have hF' := hφt.mul hu (g := f n) (fun z hz => (hf n z hz).contDiffWithinAt)
  have hF : BarTest univ F := ⟨hF'.smooth,hF'.compact,subset_univ _⟩
  have ha : (dbar (fun z => star (f n z))) =ᵐ[volume.restrict K]
      dbar (fun z => conj (F z)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    apply dbar_congr
    filter_upwards [mem_interior_iff_mem_nhds.mp (hKL hz)] with y hy
    change conj (f n y) = conj (φ y * f n y)
    rw [h1 y hy,one_mul]
  have hem (z) (hz : z ∉ D) : dbar F z = 0 := by
    have h : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)] with y hy
      exact show φ y * f n y = 0 from by rw [show φ y = 0 from hy,zero_mul]
    exact (dbar_congr h).trans (dbar_hol (differentiableAt_const _))
  have hg : dbar F =ᵐ[volume.restrict D] dbar φ * f n + φ * dbar (f n) :=
    (ae_restrict_mem hD.measurableSet).mono fun z hz =>
      dbar_mul (hφ.differentiable (by simp) z) ((hf n z (hDU hz)).differentiableAt (by simp))
  have hf₀ : ContinuousOn (f n) D := fun z hz =>
    (hf n z (hDU hz)).continuousAt.continuousWithinAt
  have hf₁ : ContinuousOn (dbar (f n)) D := fun z hz =>
    (continuous_dbar ((hf n z (hDU hz)).of_le (by simp))).continuousWithinAt
  rw [lp_congr ha]
  refine le_trans (lp_restrict_le (hF.conjugate.bar.smooth.continuous.memLp_of_hasCompactSupport
    hF.conjugate.bar.compact)) ?_
  rw [hF.norm_conjugate_bar,lp_whole hD hem,lp_congr hg]
  exact (lpNorm_add_le (lp_compact hD (hφ'.mul hf₀)) (by norm_num)).trans
    (add_le_add (lp_prod hD hφ' hf₀ (abs_nonneg B) hB')
      (lp_prod hD hφ.continuous.continuousOn hf₁ (abs_nonneg A) hA'))

/-- Local L² convergence to zero of functions and their antiholomorphic
derivatives implies local L² convergence of their holomorphic derivatives. -/
theorem local_partial_bound (U : Set ℂ) (hu : IsOpen U) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hc : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (f n) 2 (volume.restrict K)) atTop (𝓝 0))
    (hd : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (dbar (f n)) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (dbar (fun z => star (f n z))) 2 (volume.restrict K))
        atTop (𝓝 0) := by
  intro K hK hsub
  obtain ⟨D,A,B,hD,hDU,_,_,h⟩ := local_pair_bound U hu f hf K hK hsub
  have hlim := ((hc D hD hDU).const_mul B).add ((hd D hD hDU).const_mul A)
  simp only [mul_zero,add_zero] at hlim
  exact squeeze_zero (fun _ => lpNorm_nonneg) h hlim

/-- Apply the local estimate to a sequence with a prescribed smooth limit. -/
theorem local_partial_tendsto (U : Set ℂ) (hu : IsOpen U) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z)
    (hc : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (f n - g) 2 (volume.restrict K)) atTop (𝓝 0))
    (hd : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (dbar (f n) - dbar g) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => lpNorm (dbar (fun z => star (f n z)) - dbar (fun z => star (g z)))
        2 (volume.restrict K)) atTop (𝓝 0) := by
  have h₁ (K) (hK : IsCompact K) (hs : K ⊆ U) :
      Tendsto (fun n => lpNorm (dbar (f n - g)) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine (hd K hK hs).congr' (Eventually.of_forall fun n => lp_congr ?_)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact (dbar_sub ((hf n z (hs hz)).differentiableAt (by simp))
      ((hg z (hs hz)).differentiableAt (by simp))).symm
  intro K hK hs
  have h₂ := local_partial_bound U hu (fun n => f n - g)
    (fun n z hz => (hf n z hz).sub (hg z hz)) hc h₁ K hK hs
  refine h₂.congr' (Eventually.of_forall fun n => lp_congr ?_)
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hf' : DifferentiableAt ℝ (fun w => conj (f n w)) z :=
    Complex.conjCLE.differentiableAt.comp z ((hf n z (hs hz)).differentiableAt (by simp))
  have hg' : DifferentiableAt ℝ (fun w => conj (g w)) z :=
    Complex.conjCLE.differentiableAt.comp z ((hg z (hs hz)).differentiableAt (by simp))
  simpa only [Pi.sub_apply,star_sub] using! dbar_sub hf' hg'

private theorem directional_eq {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ u z v = conj v * dbar u z + v * conj (dbar (fun w => star (u w)) z) := by
  let A := fderiv ℝ u z
  have hv : v.re • (1 : ℂ) + v.im • I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have ha : A v = v.re • A 1 + v.im • A I := by
    rw [← map_smul,← map_smul,← map_add,hv]
  have hb (w) : fderiv ℝ (fun y => star (u y)) z w = conj (A w) := by
    exact DFunLike.congr_fun ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      hu.hasFDerivAt).fderiv) w
  simp only [dbar,smul_eq_mul,hb]
  change A v = conj v * ((2 : ℂ)⁻¹ * (A 1 + I * A I)) +
    v * conj ((2 : ℂ)⁻¹ * (conj (A 1) + I * conj (A I)))
  rw [ha]
  apply Complex.ext <;>
    norm_num [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im,
      Complex.normSq_apply] <;> ring

/-- Uniform local bounds for the real directional derivatives follow from
uniform local bounds for a function and its antiholomorphic derivative. -/
theorem local_fderiv_bounded (U : Set ℂ) (hu : IsOpen U) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hc : ∀ K, IsCompact K → K ⊆ U →
      ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C)
    (hd : ∀ K, IsCompact K → K ⊆ U →
      ∃ C : ℝ, ∀ n, lpNorm (dbar (f n)) 2 (volume.restrict K) ≤ C)
    (v : ℂ) : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n,
      lpNorm (fun z => fderiv ℝ (f n) z v) 2 (volume.restrict K) ≤ C := by
  intro K hK hs
  obtain ⟨D,A,B,hD,hDU,hA,hB,h⟩ := local_pair_bound U hu f hf K hK hs
  obtain ⟨C,hC⟩ := hc D hD hDU
  obtain ⟨M,hM⟩ := hd D hD hDU
  obtain ⟨N,hN⟩ := hd K hK hs
  refine ⟨‖v‖*N + ‖v‖*(B*C+A*M),fun n => ?_⟩
  let g := dbar (fun z => star (f n z))
  have hf₁ : ContinuousOn (dbar (f n)) K := fun z hz =>
    (continuous_dbar ((hf n z (hs hz)).of_le (by simp))).continuousWithinAt
  have hg : ContinuousOn g K := by
    intro z hz
    have hs' : ContDiffAt ℝ 1 (fun y => star (f n y)) z :=
      Complex.conjCLE.contDiff.contDiffAt.comp z ((hf n z (hs hz)).of_le (by simp))
    exact (continuous_dbar hs').continuousWithinAt
  have hcj : ContinuousOn (fun z => conj (g z)) K :=
    Complex.conjCLE.continuous.comp_continuousOn hg
  have he : (fun z => fderiv ℝ (f n) z v) =ᵐ[volume.restrict K]
      (conj v • dbar (f n)) + v • (fun z => conj (g z)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact directional_eq ((hf n z (hs hz)).differentiableAt (by simp)) v
  have he' : lpNorm (fun z => conj (g z)) 2 (volume.restrict K) =
      lpNorm g 2 (volume.restrict K) := by
    rw [← lpNorm_norm (lp_compact hK hcj).aestronglyMeasurable]
    simpa only [norm_conj] using lpNorm_norm (lp_compact hK hg).aestronglyMeasurable 2
  rw [lp_congr he]
  refine (lpNorm_add_le ((lp_compact hK hf₁).const_smul (conj v)) (by norm_num)).trans ?_
  rw [lpNorm_const_smul,lpNorm_const_smul,he']
  simp only [coe_nnNorm,norm_conj]
  exact add_le_add (mul_le_mul_of_nonneg_left (hN n) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((h n).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hC n) hB)
        (mul_le_mul_of_nonneg_left (hM n) hA))) (norm_nonneg _))

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
