import ComplexFiberBundle.Geometry.HiggsBundles.SymmetricPowerBasis
import ComplexFiberBundle.Geometry.HiggsBundles.AdmissibleFlatMorphism
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
open Module TensorProduct
open NzLean.NonlinearHarmonicMetrics.Definition520
namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese
variable {m d : ℕ}

/-- Diagonal action on the permutation quotient, computed on arbitrary
mixed tensors as well as on the Veronese image. -/
def diagonal (g : Module.End ℂ (Vec m)) (d : ℕ) : Module.End ℂ (Power m d) :=
  descend ((SymmetricPower.mk ℂ (Fin d) (Vec m)).comp
    (PiTensorProduct.map (fun _ : Fin d => g))) (by
      intro e f
      rw [LinearMap.comp_apply,LinearMap.comp_apply,PiTensorProduct.map_tprod,
        PiTensorProduct.map_tprod]
      exact SymmetricPower.tprod_equiv e (fun i => g (f i)))

theorem diagonal_tprod (g : Module.End ℂ (Vec m)) (f : Fin d → Vec m) :
    diagonal g d (SymmetricPower.tprod ℂ f) =
      SymmetricPower.tprod ℂ (fun i => g (f i)) := by
  unfold diagonal SymmetricPower.tprod
  rw [LinearMap.compMultilinearMap_apply,descend_mk,LinearMap.comp_apply,
    PiTensorProduct.map_tprod]
  rfl

def symmetricEnd (m d : ℕ) : Module.End ℂ (Vec m) →* Module.End ℂ (Power m d) where
  toFun g := diagonal g d
  map_one' := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin d) (Vec m))
    intro v
    exact diagonal_tprod 1 v
  map_mul' g h := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin d) (Vec m))
    intro v
    rw [mul_apply_eq_comp,diagonal_tprod,diagonal_tprod,diagonal_tprod]
    rfl

def coords (m d : ℕ) : Power m d ≃ₗ[ℂ] Vec (size m d) :=
  (symBasis m d).equivFun

def symmetricGL (m d : ℕ) : LinearUnits m →* LinearUnits (size m d) :=
  Units.map ((coords m d).conjRingEquiv.toMonoidHom.comp (symmetricEnd m d))

lemma symmetricGL_apply (g : LinearUnits m) (x : Vec (size m d)) :
    (symmetricGL m d g).val x =
      coords m d (diagonal g.val d ((coords m d).symm x)) := rfl

def veronese (m d : ℕ) (v : Vec m) : Vec (size m d) :=
  coords m d (SymmetricPower.tprod ℂ (fun _ : Fin d => v))

theorem veronese_equivariant (g : LinearUnits m) (v : Vec m) :
    veronese m d (g.val v) = (symmetricGL m d g).val (veronese m d v) := by
  unfold veronese
  rw [symmetricGL_apply,LinearEquiv.symm_apply_apply,diagonal_tprod]

theorem veronese_smul (t : ℂ) (v : Vec m) :
    veronese m d (t • v) = t ^ d • veronese m d v := by
  have h := (SymmetricPower.tprod ℂ).map_smul_univ
    (fun _ : Fin d => t) (fun _ : Fin d => v)
  simpa only [veronese,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    RingHom.id_apply,map_smul] using congrArg (coords m d) h

/-- The d-th power of a single coordinate descends through the tensor quotient. -/
def powerTest (i : Fin m) (d : ℕ) : Power m d →ₗ[ℂ] ℂ :=
  let B := (MultilinearMap.mkPiAlgebra ℂ (Fin d) ℂ).compLinearMap
    (fun _ : Fin d => (LinearMap.proj i : Vec m →ₗ[ℂ] ℂ))
  descend (PiTensorProduct.lift B) (by
    intro e f
    rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    exact Equiv.prod_comp e (fun j => f j i))

lemma powerTest_apply (i : Fin m) (v : Vec m) :
    powerTest i d (SymmetricPower.tprod ℂ (fun _ : Fin d => v)) = (v i) ^ d := by
  unfold powerTest SymmetricPower.tprod
  simp only [LinearMap.compMultilinearMap_apply,descend_mk,PiTensorProduct.lift.tprod]
  change (∏ _ : Fin d, v i) = (v i)^d
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem veronese_ne_zero {v : Vec m} (hv : v ≠ 0) : veronese m d v ≠ 0 := by
  intro h
  have e := (coords m d).injective (h.trans (map_zero (coords m d)).symm)
  apply hv
  funext i
  by_contra hi
  have h' := powerTest_apply (d:=d) i v
  rw [e,map_zero] at h'
  exact pow_ne_zero d hi h'.symm

theorem veronese_nonlinear (hm : 1 ≤ m) (hd : 2 ≤ d) :
    ¬ ∃ A : Vec m →ₗ[ℂ] Vec (size m d), ∀ v, A v = veronese m d v := by
  let v : Vec m := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hm⟩)
  rintro ⟨A,h⟩
  have he := h ((2:ℂ) • v)
  rw [map_smul,h,veronese_smul] at he
  have he' : (2:ℂ) = 2^d := smul_left_injective ℂ (veronese_ne_zero (d:=d) hv) he
  have hlt := (pow_right_strictMono₀ (a:=(2:ℝ)) (by norm_num)) (show 1 < d from hd)
  have he'' : (2:ℝ) = 2^d := Complex.ofReal_injective (by simpa using he')
  exact (show (2:ℝ) < 2^d by simpa using hlt).ne he''

lemma spectrum_of_unipotent_image (g : LinearUnits m)
    (h : NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent (symmetricGL m d g))
    (z : ℂ) (hz : Module.End.HasEigenvalue g.val z) : z ^ d = 1 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  let w := veronese m d v
  have hw : w ≠ 0 := veronese_ne_zero hv.2
  have he : ((symmetricGL m d g).val - 1).HasEigenvector (z ^ d - 1) w := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hw⟩
    dsimp only [w]
    rw [LinearMap.sub_apply,one_apply_eq_self,← veronese_equivariant,
      hv.apply_eq_smul,veronese_smul,sub_smul,one_smul]
  have hh := he.pow_apply k
  rw [hk,LinearMap.zero_apply] at hh
  by_contra hne
  exact smul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hne)) hw hh.symm

lemma tensor_coeff (x : Fin d → Vec m) (w : Words m d) :
    (tBasis m d).repr (PiTensorProduct.tprod ℂ x) w = ∏ i : Fin d, x i (w i) := by
  rw [tBasis,Basis.piTensorProduct_repr_tprod_apply]
  simp only [std,Pi.basisFun_repr]

lemma tensor_expansion (x : Fin d → Vec m) :
    SymmetricPower.tprod ℂ x =
      ∑ w : Words m d, (∏ i : Fin d, x i (w i)) • pureBasis w := by
  have h := congrArg (SymmetricPower.mk ℂ (Fin d) (Vec m))
    ((tBasis m d).sum_repr (PiTensorProduct.tprod ℂ x))
  rw [map_sum] at h
  rw [SymmetricPower.tprod,LinearMap.compMultilinearMap_apply,← h]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul,tensor_coeff,tBasis,Basis.piTensorProduct_apply]
  rfl

theorem veronese_holomorphic (m d : ℕ) : Differentiable ℂ (veronese m d) := by
  have hp (w : Words m d) (s : Finset (Fin d)) :
      Differentiable ℂ (fun v : Vec m => ∏ i ∈ s, v (w i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | @insert i s h ih =>
      simp only [Finset.prod_insert h]
      exact (differentiable_apply (w i)).mul ih
  have he : veronese m d = fun v =>
      ∑ w : Words m d, (∏ i : Fin d, v (w i)) • coords m d (pureBasis w) := by
    funext v
    rw [veronese,tensor_expansion,map_sum]
    simp only [map_smul]
  rw [he]
  exact Differentiable.fun_sum fun i _ => (hp i _).smul (differentiable_const _)

lemma symBasis_pure (j : Fin (size m d)) : ∃ w : Words m d, symBasis m d j = pureBasis w := by
  obtain ⟨w,hw⟩ := content_surj ((enumeration m d).symm j)
  refine ⟨w,?_⟩
  rw [symBasis,Basis.reindex_apply,← hw,Module.Basis.coe_ofEquivFun]
  change unpack m d (Pi.single (content w) 1) = pureBasis w
  rw [← Pi.basisFun_apply ℂ (Types m d) (content w)]
  exact unpack_basis w

/-- Matrix and inverse-matrix entries have polynomial expressions in the
affine GL coordinates. The coefficients are fixed by the chosen basis. -/
theorem symmetricGL_regular (m d : ℕ) (i : Slot (size m d)) :
    ∃ P : MvPolynomial (Slot m) ℂ, ∀ g : LinearUnits m,
      entries (symmetricGL m d g) i = MvPolynomial.eval (entries g) P := by
  rcases i with ⟨b,r,j⟩
  obtain ⟨w,hw⟩ := symBasis_pure (m:=m) (d:=d) j
  refine ⟨∑ v : Words m d, (∏ a : Fin d,
    MvPolynomial.X (b,v a,w a)) * MvPolynomial.C (coords m d (pureBasis v) r),?_⟩
  intro g
  let h := if b then g else g⁻¹
  have h₁ (k l : Fin m) : entries g (b,k,l) = h.val (std m l) k := by
    have e : std m l = fun z => if z = l then 1 else 0 := by
      funext z
      rw [std,Pi.basisFun_apply,Pi.single_apply]
    rw [e]
    cases b <;> rfl
  have h₂ : entries (symmetricGL m d g) (b,r,j) =
      (symmetricGL m d h).val (Pi.single j 1) r := by
    have e : (Pi.single j 1 : Vec (size m d)) = fun z => if z = j then 1 else 0 := by
      funext z
      rw [Pi.single_apply]
    rw [e]
    dsimp only [h]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte,map_inv]; rfl
    · rfl
  rw [h₂,symmetricGL_apply]
  have hj : (coords m d).symm (Pi.single j 1) = pureBasis w := by
    rw [coords,Basis.equivFun_symm_single,hw]
  rw [hj,pureBasis,diagonal_tprod,tensor_expansion,map_sum,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul,MvPolynomial.eval_prod,MvPolynomial.eval_C,map_smul,Pi.smul_apply,smul_eq_mul]
  simp only [MvPolynomial.eval_X,h₁]

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end
