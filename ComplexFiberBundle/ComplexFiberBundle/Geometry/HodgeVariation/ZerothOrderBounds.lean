import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicFirstOrder

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace FirstOrder

def CoeffContinuous (F : ℂ → L) (A : Set ℂ) : Prop :=
  ∀ ℓ : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => ℓ (F z)) A

variable {A : Set ℂ}

omit [FiniteDimensional ℂ L] in
theorem CoeffContinuous.mono {F : ℂ → L} {S : Set ℂ}
    (h : CoeffContinuous F A) (hs : S ⊆ A) : CoeffContinuous F S :=
  fun ℓ => (h ℓ).mono hs

omit [FiniteDimensional ℂ L] in
theorem CoeffContinuous.fixed {F : ℂ → L} (h : CoeffContinuous F A)
    (v : L) (ℓ : L →ₗ[ℂ] ℂ) : ContinuousOn (fun z => ℓ ⁅F z,v⁆) A := by
  have he := (h (ℓ.comp (LieAlgebra.ad ℂ L v))).neg
  have eq (z : ℂ) : ℓ ⁅F z,v⁆ = -(ℓ.comp (LieAlgebra.ad ℂ L v)) (F z) := by
    change ℓ ⁅F z,v⁆ = -ℓ ⁅v,F z⁆
    rw [← map_neg,lie_skew]
  exact he.congr (fun z _ => eq z)

theorem ad_expansion (u v : L) (ℓ : L →ₗ[ℂ] ℂ) :
    ℓ ⁅u,v⁆ = ∑ r, (Module.finBasis ℂ L).coord r v *
      ℓ ⁅u,(Module.finBasis ℂ L) r⁆ := by
  let e := Module.finBasis ℂ L
  change ℓ ((LieAlgebra.ad ℂ L u) v) = _
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem CoeffContinuous.bracket {F G : ℂ → L} (h : CoeffContinuous F A)
    (hg : CoeffContinuous G A) : CoeffContinuous (fun z => ⁅F z,G z⁆) A := by
  intro ℓ
  rw [funext fun z => ad_expansion (F z) (G z) ℓ]
  exact continuousOn_finsetSum _ fun r _ =>
    (hg ((Module.finBasis ℂ L).coord r)).mul (h.fixed _ ℓ)

theorem dag_expansion (P : HiggsData J) (k : ι) (z : ℂ) (v : L)
    (ℓ : L →ₗ[ℂ] ℂ) :
    ℓ (P.dag k z v) = ∑ r, star ((Module.finBasis ℂ L).coord r v) *
      ℓ (P.dag k z ((Module.finBasis ℂ L) r)) := by
  conv_lhs => rw [← (Module.finBasis ℂ L).sum_repr v]
  simp only [map_sum,map_smulₛₗ,smul_eq_mul]
  rfl

omit [FiniteDimensional ℂ L] in
theorem q_continuous (P : HiggsData J) (k : ι) :
    CoeffContinuous (higgsPart P k) (j.e k).target :=
  fun ℓ => (hol_higgs P k ℓ).continuousOn

variable (M : HitchinConnection P D)

include M in
theorem adjoint_continuous (k : ι) :
    CoeffContinuous (adjointPart P k) (j.e k).target := by
  intro ℓ
  unfold adjointPart
  rw [funext fun z => dag_expansion P k z (higgsPart P k z) ℓ]
  refine continuousOn_finsetSum _ fun r _ =>
    ((q_continuous P k ((Module.finBasis ℂ L).coord r)).star).mul ?_
  intro z hz
  obtain ⟨_,hd,_⟩ := M.metric k z hz ((Module.finBasis ℂ L) r) ℓ
  exact hd.continuousAt.continuousWithinAt

theorem connection_continuous (k : ι) : CoeffContinuous (M.A k) (j.e k).target :=
  fun ℓ z hz => (M.smooth k z hz ℓ).continuousAt.continuousWithinAt

theorem term_continuous {lam : ι → ℂ → ℂ} (k : ι)
    (h : ContinuousOn (lam k) (j.e k).target) (ℓ : L →ₗ[ℂ] ℂ) :
    ContinuousOn (baseTerm M lam k ℓ) (j.e k).target := by
  have ha := (hol_higgs P k ℓ).analyticOnNhd (j.e k).open_target
  exact (ha.deriv.continuousOn.add (h.mul (q_continuous P k ℓ))).add
    (((connection_continuous M k).bracket (q_continuous P k)) ℓ)

theorem compact_ad {F : ℂ → L} (h : CoeffContinuous F A) (ha : IsCompact A) (B : ℝ) :
    ∃ C : ℝ, ∀ z ∈ A, ∀ v : L, (∀ r, ‖(Module.finBasis ℂ L).coord r v‖ ≤ B) →
      ∀ l, ‖(Module.finBasis ℂ L).coord l ⁅F z,v⁆‖ ≤ C := by
  let e := Module.finBasis ℂ L
  let R (z : ℂ) := ∑ l, ∑ r, ‖e.coord l ⁅F z,e r⁆‖
  have hR : ContinuousOn R A :=
    continuousOn_finsetSum _ fun l _ =>
      continuousOn_finsetSum _ fun r _ => (h.fixed (e r) (e.coord l)).norm
  obtain ⟨N,hN⟩ := ha.bddAbove_image hR
  refine ⟨|B| * N,?_⟩
  intro z hz v hv l
  rw [ad_expansion]
  calc
    _ ≤ ∑ r, ‖e.coord r v * e.coord l ⁅F z,e r⁆‖ := norm_sum_le _ _
    _ ≤ ∑ r, |B| * ‖e.coord l ⁅F z,e r⁆‖ := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hv r).trans (le_abs_self _)) (norm_nonneg _)
    _ = |B| * ∑ r, ‖e.coord l ⁅F z,e r⁆‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ |B| * N := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine le_trans ?_ (hN (mem_image_of_mem R hz))
      exact Finset.single_le_sum (f := fun m => ∑ r, ‖e.coord m ⁅F z,e r⁆‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)

end FirstOrder

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
