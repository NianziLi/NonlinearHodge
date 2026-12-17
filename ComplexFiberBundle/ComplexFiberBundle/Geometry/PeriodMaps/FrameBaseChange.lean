import ComplexFiberBundle.Geometry.PeriodMaps.LocallySplitDirectImage

noncomputable section
open scoped TensorProduct
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {A B M N : Type*} {I : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Fintype I]

def basisOfFrame (z : I → M)
    (hz : Function.Bijective (fun a : I → A => ∑ i, a i • z i)) : Module.Basis I A M :=
  (Pi.basisFun A I).map (LinearEquiv.ofBijective (MovingData.combineSection (R := A) z) hz)

theorem basisOfFrame_apply (z : I → M)
    (hz : Function.Bijective (fun a : I → A => ∑ i, a i • z i)) (i : I) :
    basisOfFrame z hz i = z i := by
  classical
  change (∑ j, Pi.basisFun A I i j • z j) = _
  simp [Pi.basisFun_apply,Pi.single_apply,ite_smul]

variable (p : M →ₛₗ[algebraMap A B] N) (z : I → M)
    (hz : Function.Bijective (fun a : I → A => ∑ i, a i • z i))
    (hp : Function.Bijective (fun b : I → B => ∑ i, b i • p (z i)))

def frameBaseChange : B ⊗[A] M ≃ₗ[B] N :=
  ((basisOfFrame z hz).baseChange B).equiv
    (basisOfFrame (fun i => p (z i)) hp) (Equiv.refl I)

theorem frameBaseChange_tmul (b : B) (x : M) :
    frameBaseChange p z hz hp (b ⊗ₜ[A] x) = b • p x := by
  have h (i : I) : frameBaseChange p z hz hp (1 ⊗ₜ[A] z i) = p (z i) := by
    have he := ((basisOfFrame z hz).baseChange B).equiv_apply i
      (basisOfFrame (fun i => p (z i)) hp) (Equiv.refl I)
    simpa only [frameBaseChange,Module.Basis.baseChange_apply,basisOfFrame_apply,
      Equiv.refl_apply] using he
  have he (c : B) (i : I) : frameBaseChange p z hz hp (c ⊗ₜ[A] z i) = c • p (z i) := by
    have hc : c ⊗ₜ[A] z i = c • (1 ⊗ₜ[A] z i) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hc,map_smul,h]
  obtain ⟨a,rfl⟩ := hz.surjective x
  rw [TensorProduct.tmul_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,he,
    map_smulₛₗ,mul_smul,smul_comm]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
