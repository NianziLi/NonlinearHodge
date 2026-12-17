import ComplexFiberBundle.Geometry.WeilCriterion.CompactPatchIntegral
import ComplexFiberBundle.Geometry.WeilCriterion.SmoothingSeparation

/-! Integral-kernel representation of a separating functional. -/

noncomputable section
open Set MeasureTheory

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {ι E X Y : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [AddCommGroup Y] [Module ℂ Y]

theorem separation_by_integral_kernels
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i))
    (A : ι → ℂ → E →L[ℂ] X) (ha : ∀ i, ContinuousOn (A i) (K i))
    (v : X → ι → ℂ → E) (hv : ∀ x i, ContinuousOn (v x i) (K i))
    (hn : ∀ x i z, z ∈ K i → ‖v x i z‖ ≤ ‖x‖)
    (T : X →ₗ[ℂ] X) (he : ∀ x, T x = ∑ i, ∫ z in K i, A i z (v x i z))
    (P : Submodule ℂ Y) (R : X →ₗ[ℂ] Y) (hR : ∀ x, R x - R (T x) ∈ P)
    (y : Y) (hy : y ∉ P) :
    ∃ (f : Y →ₗ[ℂ] ℂ) (F : X →L[ℂ] ℂ),
      f y ≠ 0 ∧ P ≤ LinearMap.ker f ∧ (∀ x, F x = f (R x)) ∧
      (∀ x, F (T x) = F x) ∧
      (∀ x, F x = ∑ i, ∫ z in K i, F (A i z (v x i z))) ∧
      (∀ x, y - R x ∈ P → (∑ i, ∫ z in K i, F (A i z (v x i z))) ≠ 0) := by
  have ht : IsCompactOperator T := by
    rw [show ⇑T = _ from funext he]
    exact compact_patch_sum K hk A ha v hv hn
  let L : X →L[ℂ] X := ⟨T,ht.continuous⟩
  obtain ⟨f,F,hf,hp,hF⟩ := smoothing_separation P L ht R hR y hy
  have hfix (x : X) : F (T x) = F x := by
    have h : f (R x - R (T x)) = 0 := hp (hR x)
    rw [map_sub,sub_eq_zero] at h
    rw [hF,hF,h]
  have htest (x : X) : F x = ∑ i, ∫ z in K i, F (A i z (v x i z)) := by
    calc
      F x = F (T x) := (hfix x).symm
      _ = _ := by
        rw [he,map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        exact (F.integral_comp_comm
          (((ha i).clm_apply (hv x i)).integrableOn_compact (hk i))).symm
  refine ⟨f,F,hf,hp,hF,hfix,htest,?_⟩
  intro x hx
  have h : f (y - R x) = 0 := hp hx
  rw [map_sub,sub_eq_zero] at h
  rwa [← htest,hF,← h]

end ComplexFiberBundle.Cohomology.SerreDuality
end
