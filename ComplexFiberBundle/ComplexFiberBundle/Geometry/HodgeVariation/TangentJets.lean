import ComplexFiberBundle.Geometry.HodgeVariation.TangentCompact
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetRaise
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault OrbitDefect.CompactJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

namespace TangentLimit

open private scaled scaledRep zeroRep from ComplexFiberBundle.Geometry.HodgeVariation.TangentCompact

/-- Local L² control of the right hand sides controls the fields
themselves when the holomorphic tangent kernel vanishes. -/
theorem tangent_order_zero [CompactSpace X]
    (hj : ∀ V : TangentField j, (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) →
      ∀ i z, z ∈ (j.e i).target → V.v i z = 0)
    (k : ℕ) (v : ℕ → TangentField j) (m : ℕ → BeltramiRep j)
    (hd : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (hm : ∀ i, JetBound (j.e i).target k (fun n => (m n).v i)) :
    ∀ i, JetBound (j.e i).target 0 (fun n => (v n).v i) := by
  intro i
  refine JetBound.of_order_zero (fun n z hz => (v n).smooth i z hz) ?_
  intro K hK hsub
  by_contra h
  push Not at h
  choose φ hφ using fun n : ℕ => h (n+1)
  let M := fun n => lpNorm ((v (φ n)).v i) 2 (volume.restrict K)
  have hM (n) : 0 < M n := lt_trans (by positivity) (hφ n)
  let c := fun n => (M n : ℂ)⁻¹
  have he (n) : ‖c n‖ = (M n)⁻¹ := by
    rw [show c n = (M n : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hM n)]
  have ht : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by
    simp only [he]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ M n from (le_add_of_nonneg_right zero_le_one).trans (hφ n).le)
      tendsto_natCast_atTop_atTop)
  let u := fun n => scaled (c n) (v (φ n))
  let μ := fun n => scaledRep (c n) (m (φ n))
  have hu (n) : lpNorm ((u n).v i) 2 (volume.restrict K) = 1 := by
    change lpNorm (c n • (v (φ n)).v i) 2 (volume.restrict K) = 1
    rw [lpNorm_const_smul]
    change ‖c n‖ * M n = 1
    rw [he]
    exact inv_mul_cancel₀ (hM n).ne'
  have hμ : Approx u μ (zeroRep j) := by
    refine ⟨fun n l z hz => (hd (φ n) l z hz).scale (c n),?_⟩
    intro l A hA ha
    obtain ⟨C,hC⟩ := (hm l).order_zero A hA ha
    have ht' := ht.mul_const C
    rw [zero_mul] at ht'
    refine squeeze_zero (fun _ => lpNorm_nonneg) ?_ ht'
    intro n
    change lpNorm (c n • (m (φ n)).v l - 0) 2 (volume.restrict A) ≤ _
    rw [sub_zero,lpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  obtain ⟨σ,V,_,hV,hl⟩ := tangent_compact hj u μ (zeroRep j) hμ.1 hμ.2
  have hv := hj V hV
  have hlim : Tendsto (fun n => lpNorm ((u (σ n)).v i) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine (hl i K hK hsub).congr ?_
    intro n
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [Pi.sub_apply,hv _ _ (hsub hz),sub_zero]
  obtain ⟨n,hn⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
  exact (hu (σ n)).not_lt hn

end TangentLimit

/-- Local Sobolev control gains one derivative for tangent fields with
prescribed Dolbeault derivatives. -/
theorem tangent_jets [CompactSpace X]
    (hj : ∀ V : TangentField j, (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) →
      ∀ i z, z ∈ (j.e i).target → V.v i z = 0)
    (k : ℕ) (v : ℕ → TangentField j) (m : ℕ → BeltramiRep j)
    (hd : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (hm : ∀ i, JetBound (j.e i).target k (fun n => (m n).v i)) :
    ∀ i, JetBound (j.e i).target (k+1) (fun n => (v n).v i) := by
  have hzero := TangentLimit.tangent_order_zero hj k v m hd hm
  intro i
  have hbar : JetBound (j.e i).target k (fun n => dbar ((v n).v i)) := by
    apply (hm i).congr (j.e i).open_target
    intro n z hz
    obtain ⟨D,hD,hI⟩ := hd n i z hz
    unfold dbar
    simp only [hD.fderiv,hI,smul_eq_mul]
    rw [← mul_assoc I I,I_mul_I]
    ring
  have h : ∀ a : ℕ, a ≤ k+1 → JetBound (j.e i).target a (fun n => (v n).v i) := by
    intro a
    induction a with
    | zero => exact fun _ => hzero i
    | succ a ih =>
      exact fun ha => JetBound.raise (j.e i).open_target (ih (Nat.le_of_succ_le ha))
        (hbar.mono (Nat.le_of_succ_le_succ ha))
  exact h _ le_rfl

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
