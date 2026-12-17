import ComplexFiberBundle.Geometry.HodgeVariation.LocalSquareDecay
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPartialBound
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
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

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


open PlanarDolbeault
open private correctionBar correctionBar_apply from
  ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

lemma lie_continuous {f g : ℂ → L} {K : Set ℂ}
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (f z)) K)
    (hg : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (g z)) K)
    (l : L →ₗ[ℂ] ℂ) : ContinuousOn (fun z => l ⁅f z,g z⁆) K := by
  let e := Module.finBasis ℂ L
  have he (z : ℂ) : l ⁅f z,g z⁆ = ∑ r, e.coord r (g z) * l ⁅f z,e r⁆ := by
    conv_lhs => rw [← e.sum_repr (g z)]
    change l (bracketLin L (f z) _) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [funext he]
  exact continuousOn_finsetSum _ fun r _ =>
    (hg _).mul (hf (l.comp ((bracketLin L).flip (e r))))

lemma scalar_value {u : ℂ → ℂ} {z c : ℂ} (h : ScalarBar u z c) :
    dbar u z = c := by
  obtain ⟨A,hA,eA⟩ := h
  simp only [dbar,hA.fderiv,eA,smul_eq_mul]
  rw [← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  ring

lemma lp_star {K : Set ℂ} {u : ℂ → ℂ} (hm : IsCompact K) (hu : ContinuousOn u K) :
    lpNorm (fun z => star (u z)) 2 (volume.restrict K) = lpNorm u 2 (volume.restrict K) := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (lp_compact hm hu.star).aestronglyMeasurable (lp_compact hm hu).aestronglyMeasurable
    (Eventually.of_forall fun z => norm_star (u z)))

variable {D : PrincipalJet J} (M : HitchinConnection P D)

include M in
theorem chern_limit (v : ℕ → TangentField j) (V : TangentField j)
    (m : ℕ → BeltramiRep j) (μ : BeltramiRep j)
    (hm : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (hμ : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z))
    (i : ι)
    (hv : ∀ K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((v n).v i - V.v i) 2 (volume.restrict K)) atTop (𝓝 0))
    (hd : ∀ K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((m n).v i - μ.v i) 2 (volume.restrict K)) atTop (𝓝 0))
    (p : ℕ → Hol J) (q : Hol J)
    (hp : ∀ n z, z ∈ (j.e i).target → ChernAt P i ((contraction P (v n)).val i) z ((p n).val i z))
    (hq : ∀ z, z ∈ (j.e i).target → ChernAt P i ((contraction P V).val i) z (q.val i z))
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ (j.e i).target)
    (l : L →ₗ[ℂ] ℂ) :
    Vanishing K (fun n z => l ((p n).val i z - q.val i z)) := by
  let w := fun n z => (v n).v i z - V.v i z
  let u := fun n z => l (w n z • higgsPart P i z)
  let a := fun z => l ⁅M.A i z,higgsPart P i z⁆
  let t := fun n z => l ((p n).val i z - q.val i z) - w n z * a z
  have hw (n z) (hz : z ∈ (j.e i).target) : ContDiffAt ℝ ∞ (w n) z :=
    ((v n).smooth i z hz).sub (V.smooth i z hz)
  have hu (n z) (hz : z ∈ (j.e i).target) : ContDiffAt ℝ ∞ (u n) z := by
    simp only [u,map_smul,smul_eq_mul]
    exact (hw n z hz).mul ((q_form P).2.1 i z hz l)
  have h₁ (D : Set ℂ) (hD : IsCompact D) (hi : D ⊆ (j.e i).target) :
      Vanishing D w :=
    ⟨fun n z hz => (hw n z (hi hz)).continuousAt.continuousWithinAt,hv D hD hi⟩
  have hf (D : Set ℂ) (hi : D ⊆ (j.e i).target) :
      ContinuousOn (fun z => l (higgsPart P i z)) D :=
    fun z hz => ((q_form P).2.1 i z (hi hz) l).continuousAt.continuousWithinAt
  have ht : Tendsto (fun n => lpNorm (dbar (fun z => star (u n z))) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    refine local_partial_bound _ (j.e i).open_target u hu ?_ ?_ K hK hk
    · intro D hD hi
      simp only [u,map_smul,smul_eq_mul]
      exact ((h₁ D hD hi).mul hD (hf D hi)).2
    · intro D hD hi
      have H : Vanishing D (fun n => (m n).v i - μ.v i) :=
        ⟨fun n z hz => (((m n).smooth i z (hi hz)).sub
          (μ.smooth i z (hi hz))).continuousAt.continuousWithinAt,hd D hD hi⟩
      refine (Vanishing.congr ((H.mul hD (hf D hi))) hD
        (g := fun n => dbar (u n)) ?_).2
      intro n z hz
      have hw' : ScalarBar (w n) z ((m n).v i z - μ.v i z) := by
        simpa only [w,neg_one_mul,sub_eq_add_neg] using
          (hm n i z (hi hz)).add ((hμ i z (hi hz)).scale (-1))
      have hbar := barTimesVector hw' (M.holomorphic i z (hi hz))
      rw [smul_zero,add_zero] at hbar
      have he := scalar_value (hbar l)
      rw [map_smul,smul_eq_mul] at he
      exact he.symm
  have ha : ContinuousOn a K :=
    lie_continuous (fun r z hz => (M.smooth i z (hk hz) r).continuousAt.continuousWithinAt)
      (fun r z hz => ((q_form P).2.1 i z (hk hz) r).continuousAt.continuousWithinAt) l
  have he (n z) (hz : z ∈ K) : dbar (fun w => star (u n w)) z = star (t n z) := by
    have hh := chernMinus (hp n z (hk hz)) (hq z (hk hz))
    change ChernAt P i (fun w => (v n).v i w • higgsPart P i w - V.v i w • higgsPart P i w)
      z ((p n).val i z - q.val i z) at hh
    simp only [← sub_smul] at hh
    have h := scalar_value (((chern_in_frame M i z (hk hz) _ _).mp hh) l)
    rw [lie_smul,map_sub,map_smul,smul_eq_mul] at h
    exact h
  have H : Vanishing K t := by
    have hc (n) : ContinuousOn (t n) K := by
      simp only [t,map_sub]
      exact ContinuousOn.sub (ContinuousOn.sub
        (fun z hz => ((p n).property.2.1 i z (hk hz) l).continuousAt.continuousWithinAt)
        (fun z hz => (q.property.2.1 i z (hk hz) l).continuousAt.continuousWithinAt))
        (((h₁ K hK hk).1 n).mul ha)
    refine ⟨hc,ht.congr' (Eventually.of_forall fun n => ?_)⟩
    change lpNorm (dbar (fun z => star (u n z))) 2 (volume.restrict K) =
      lpNorm (t n) 2 (volume.restrict K)
    rw [← lp_star hK (hc n),← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((ae_restrict_mem hK.measurableSet).mono fun z hz => he n z hz))
  exact (H.add ((h₁ K hK hk).mul hK ha) hK).congr hK (fun n z _ => sub_add_cancel _ _)

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
