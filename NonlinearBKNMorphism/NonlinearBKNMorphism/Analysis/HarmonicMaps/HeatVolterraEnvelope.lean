import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- Bounds for absolute integration in a translated spatial variable.
The time bound is uniform in the spatial center. -/
def Envelope (H : ℝ → E → ℝ) (P : ℝ → ℝ) : Prop :=
  (∀ {s : ℝ}, 0 < s → Integrable (H s)) ∧
    ∀ {T : ℝ}, 0 < T → IntegrableOn (fun s => ∫ z : E, H s z) (Ioo 0 T) ∧
      (∫ s in Ioo 0 T, ∫ z : E, H s z) ≤ P T

theorem gaussianEnvelope {L D : ℝ} (hL : 0 < L) :
    Envelope (fun s z => D * kernel (L^2*s) (z : E)) (fun T => D*T) := by
  constructor
  · intro t ht
    exact (kernel_integrable (show 0 < L^2*t by positivity)).const_mul D
  intro T hT
  have eq : (fun s => ∫ z : E, D * kernel (L^2*s) z) =ᵐ[volume.restrict (Ioo 0 T)]
      fun _ => D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hp := hs.1
    rw [integral_const_mul,kernel_mass (show 0 < L^2*s by positivity),mul_one]
  constructor
  · exact (integrableOn_const (C:=D) (by simp [Real.volume_Ioo] : volume (Ioo 0 T) ≠ ⊤)).congr eq.symm
  · rw [integral_congr_ae eq,setIntegral_const,Real.volume_real_Ioo,sub_zero,
      max_eq_left hT.le,smul_eq_mul,mul_comm]

theorem majorantEnvelope {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ Envelope (fun s z => D * majorant L s (z : E))
      (fun T => C * Real.sqrt T) := by
  have h : 0 ≤ majorantMass E L := by
    have h₁ := moment_nonneg (E := E) 1
    have h₃ := moment_nonneg (E := E) 3
    unfold majorantMass
    positivity
  let H := fun s z => D * majorant L s (z : E)
  refine ⟨2 * (D * majorantMass E L),by positivity,?_,?_⟩
  · intro s hs
    exact (majorant_integral hL hs).1.const_mul _
  intro T hT
  have hd (t : ℝ) (ht : 0 < t) (z : E) :
      ContinuousAt (fun p : ℝ × E => H p.1 p.2) (t,z) := by
    have hk := (kernel_smooth (show 0 < L^2*t by positivity) z).continuousAt.comp
      (f := fun p : ℝ × E => (p.2,L^2*p.1))
      ((continuous_snd.prodMk (continuous_const.mul continuous_fst)).continuousAt (x := (t,z)))
    unfold H majorant
    exact continuousAt_const.mul ((((continuousAt_snd.norm.pow 3).div
      (continuousAt_fst.pow 2) (pow_ne_zero _ ht.ne')).add
      (continuousAt_snd.norm.div continuousAt_fst ht.ne')).mul hk)
  have habs (s : ℝ) (hs : 0 < s) (z : E) : |H s z| = H s z :=
    abs_of_nonneg (mul_nonneg hD (majorant_nonneg L hs _))
  have hb (s : ℝ) (hs : 0 < s) :
      (∫ z : E, |H s z|) ≤ D * majorantMass E L / Real.sqrt s := by
    simp_rw [habs s hs]
    unfold H
    rw [integral_const_mul,(majorant_integral hL hs).2,mul_div_assoc]
  have hint := integrate_time_bound H hd (mul_nonneg hD h) hb hT
  have eq : (fun s => ∫ z, |H s z|) =ᵐ[volume.restrict (Ioo 0 T)] (fun s => ∫ z, H s z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp_rw [habs s hs.1]
  exact ⟨hint.1.congr eq,(integral_congr_ae eq).symm.trans_le hint.2⟩

/-- A common time interval on which the residual integral is a contraction. -/
theorem existsShortTime {C : ℝ} (hC : 0 ≤ C) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T ≤ T₀ → C * Real.sqrt T ≤ 1/2 := by
  let a := 1 / (2 * (C+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2, by positivity, fun T hT => ?_⟩
  have hs := Real.sqrt_le_sqrt hT
  rw [Real.sqrt_sq ha.le] at hs
  refine (mul_le_mul_of_nonneg_left hs hC).trans ?_
  unfold a
  rw [← mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
