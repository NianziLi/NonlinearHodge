import ComplexFiberBundle.Geometry.HodgeVariation.LocalPlanarRellich
import ComplexFiberBundle.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open NonlinearHodge.PaperGeometry
open private smooth_cutoff from ComplexFiberBundle.Geometry.HodgeVariation.LocalPlanarRellich

namespace TangentLimit

private theorem scalar_iff {f : ℂ → ℂ} {z b : ℂ} (hf : DifferentiableAt ℝ f z) :
    ScalarBar f z b ↔ dbar f z = b := by
  constructor
  · rintro ⟨D,hD,e⟩
    unfold dbar
    rw [hD.fderiv,e,smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.I_mul_I]
    ring
  · intro h
    refine ⟨_,hf.hasFDerivAt,?_⟩
    rw [← h]
    unfold dbar
    simp only [smul_eq_mul]
    linear_combination (fderiv ℝ f z Complex.I) * Complex.I_mul_I

/-- Solve the smooth scalar inhomogeneous equation simultaneously on
a neighborhood of an arbitrary compact window. -/
theorem chart_primitive {U K : Set ℂ} (ho : IsOpen U) (hK : IsCompact K) (hi : K ⊆ U)
    {m : ℂ → ℂ} (hm : ∀ z ∈ U, ContDiffAt ℝ ∞ m z) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ g : ℂ → ℂ,
      ContDiff ℝ ∞ g ∧ ∀ z ∈ V, dbar g z = m z := by
  obtain ⟨L,D,φ,_,hD,hKL,hLD,hDU,hφ,hs,he⟩ := smooth_cutoff hK ho hi
  let a : ℂ → ℂ := fun z => φ z * m z
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ D
    · exact hφ.contDiffAt.mul (hm z (hDU hz))
    · apply (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0:ℂ)) z from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)] with y hy
      simp [a,show φ y = 0 from hy]
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn (show ContinuousOn (fun z : ℂ => z) D from continuous_id.continuousOn)
  let R := 2*|M|+1
  refine ⟨interior L,isOpen_interior,hKL,(interior_subset.trans hLD).trans hDU,
    CauchyGreen.primitive a R,CauchyGreen.smooth_primitive ha R,?_⟩
  intro z hz
  have outer (θ : ℝ) : a (circleMap z R θ) = 0 := by
    have hd : circleMap z R θ ∉ D := by
      intro h
      have e : dist (circleMap z R θ) z = R :=
        circleMap_mem_sphere z (R := R) (by unfold R; positivity) θ
      have h₁ : ‖z‖ ≤ M := hM z (hLD (interior_subset hz))
      have h₂ : ‖circleMap z R θ‖ ≤ M := hM _ h
      rw [dist_eq_norm] at e
      unfold R at e
      linarith [norm_sub_le (circleMap z R θ) z,le_abs_self M]
    have e : φ (circleMap z R θ) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs _) hd)).self_of_nhds
    simp [a,e]
  have hp := CauchyGreen.dbar_primitive ha z (R := R) (by unfold R; positivity) outer
  simpa only [LocalDolbeault.dbar,LocalDolbeault.antiPart_apply,smul_eq_mul,mul_one,
    dbar,a,he z (interior_subset hz),one_mul] using hp

def Converges (K : Set ℂ) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  Tendsto (fun n => lpNorm (f n - g) 2 (volume.restrict K)) atTop (𝓝 0)

theorem Converges.comp {K : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : Converges K f g) {σ : ℕ → ℕ} (hs : StrictMono σ) : Converges K (f ∘ σ) g := by
  unfold Converges at h
  exact h.comp hs.tendsto_atTop

theorem Converges.restrict {K D : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : Converges D f g) (hD : IsCompact D) (hi : K ⊆ D)
    (hf : ∀ n, ContinuousOn (f n) D) (hg : ContinuousOn g D) : Converges K f g :=
  squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lp_subset (lp_compact hD ((hf n).sub hg)) hi) h

theorem compact_selection {U K : Set ℂ} (ho : IsOpen U) (hK : IsCompact K) (hi : K ⊆ U)
    (f m : ℕ → ℂ → ℂ) (μ : ℂ → ℂ)
    (hf : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (hμ : ∀ z ∈ U, ContDiffAt ℝ ∞ μ z)
    (hb : ∀ D, IsCompact D → D ⊆ U → ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict D) ≤ C)
    (hd : ∀ n z, z ∈ U → ScalarBar (f n) z (m n z))
    (hc : ∀ D, IsCompact D → D ⊆ U → Converges D m μ) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono σ ∧
      (∀ z ∈ K, ContDiffAt ℝ ∞ g z ∧ ScalarBar g z (μ z)) ∧ Converges K (f ∘ σ) g := by
  obtain ⟨D,hD,hKD,hDU⟩ := exists_compact_between hK ho hi
  obtain ⟨V,hV,hDV,hVU,g,hg,he⟩ := chart_primitive ho hD hDU hμ
  let F := fun n => f n - g
  have hF n z (hz : z ∈ V) : ContDiffAt ℝ ∞ (F n) z :=
    (hf n z (hVU hz)).sub hg.contDiffAt
  have hb' (S : Set ℂ) (hS : IsCompact S) (hs : S ⊆ V) :
      ∃ C : ℝ, ∀ n, lpNorm (F n) 2 (volume.restrict S) ≤ C := by
    obtain ⟨C,hC⟩ := hb S hS (hs.trans hVU)
    refine ⟨C + lpNorm g 2 (volume.restrict S),fun n =>
      (lpNorm_sub_le (lp_compact hS ?_) (by norm_num)).trans (add_le_add (hC n) le_rfl)⟩
    exact fun z hz => (hf n z (hVU (hs hz))).continuousAt.continuousWithinAt
  have hd' (S : Set ℂ) (hS : IsCompact S) (hs : S ⊆ V) :
      Tendsto (fun n => lpNorm (dbar (F n)) 2 (volume.restrict S)) atTop (𝓝 0) := by
    have c := hc S hS (hs.trans hVU)
    unfold Converges at c
    refine c.congr ?_
    intro n
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    have hn := (hf n z (hVU (hs hz))).differentiableAt (by simp)
    exact ((dbar_sub hn (hg.differentiable (by simp) _)).trans
      (congrArg₂ (· - ·) ((scalar_iff hn).mp (hd n z (hVU (hs hz)))) (he z (hs hz)))).symm
  obtain ⟨σ,w,hσ,hw,ht⟩ := local_rellich V D hV hD hDV F hF hb' hd'
  have hw' : DifferentiableOn ℂ w D := fun z hz => (hw z hz).differentiableWithinAt
  refine ⟨σ,w+g,hσ,?_,?_⟩
  · intro z hz
    have hzw := hw'.analyticAt (mem_interior_iff_mem_nhds.mp (hKD hz))
    have hzg := (scalar_iff (hg.differentiable (by simp) z)).mpr
      (he z (hDV (interior_subset (hKD hz))))
    exact ⟨(hzw.contDiffAt.restrict_scalars ℝ).add hg.contDiffAt,
      by have h := (ScalarBar.ofHol hzw.differentiableAt).add hzg
         rw [zero_add] at h
         exact h⟩
  · have hd₀ := Converges.restrict (f := F ∘ σ) (g := w) (D := D)
      ht hD (hKD.trans interior_subset)
      (fun n z hz => (hF _ _ (hDV hz)).continuousAt.continuousWithinAt) hw'.continuousOn
    unfold Converges at hd₀ ⊢
    refine Tendsto.congr ?_ hd₀
    intro n
    dsimp only [Function.comp_apply,F]
    rw [sub_sub,add_comm g w]

end TangentLimit

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
