import NonlinearBKNMorphism.Algebra.LieTheory.FixedClassLift
import NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow

/-!
# A faithful matrix realization in exponential coordinates

The adjoint on an abstract complex Lie algebra here is the derivative
of conjugation in the very exponential chart used in the real-weight and
bounded-displacement steps of the proof of Li–Sheng, Theorem 5.16.
A faithful holomorphic matrix representation has injective derivative.
We prove this directly by differentiating its one-parameter subgroups.
The intertwining identity comes from the chain rule for group conjugation.
-/

noncomputable section

open Filter
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open private ExpChart.conjugation_diff from NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow

namespace ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {n : ℕ}
    (c : ExpChart G E) (ι : G →* LinearUnits n)

abbrev EndV (n : ℕ) := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)

def R (g : G) : EndV n := LinearMap.toContinuousLinearMap (ι g).val

omit [TopologicalSpace G] in
theorem R_mul (g h : G) : R ι (g*h) = R ι g * R ι h := by
  unfold R
  rw [map_mul]
  rfl

def localRep (x : E) : EndV n := R ι (c.exp x)

def tangentRep : E →ₗ[ℂ] Mat n where
  toFun X := (fderiv ℂ (localRep c ι) 0 X).toLinearMap
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

theorem tangent_injective
    (hinj : Function.Injective ι)
    (hol : DifferentiableAt ℂ (localRep c ι) 0) :
    Function.Injective (tangentRep c ι) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  let F := fun t : ℝ => R ι (c.exp (t • X))
  have hX : fderiv ℂ (localRep c ι) 0 X = 0 := by
    ext w i
    exact congrFun (LinearMap.congr_fun hx w) i
  have h₀ : HasDerivAt F 0 0 := by
    have hd := hol.hasFDerivAt.restrictScalars ℝ
    have ht : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const X
    have hh : HasFDerivAt (localRep c ι)
        ((fderiv ℂ (localRep c ι) 0).restrictScalars ℝ) ((0 : ℝ) • X) := by
      rw [zero_smul]
      exact hd
    rw [← hX]
    exact hh.comp_hasDerivAt (0 : ℝ) ht
  have h (t : ℝ) : HasDerivAt F 0 t := by
    let shift := fun s : ℝ => s - t
    have d : HasDerivAt F 0 (shift t) := by simp only [shift,sub_self]; exact h₀
    have hf : HasDerivAt (fun s => F t * F (s-t)) 0 t := by
      have ht : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
      simpa only [Function.comp_def,shift,one_smul,mul_zero] using
        (d.scomp t ht).const_mul (F t)
    apply hf.congr_of_eventuallyEq
    filter_upwards with s
    change R ι (c.exp (s • X)) = R ι (c.exp (t • X)) * R ι (c.exp ((s-t) • X))
    rw [← R_mul,← c.exp_add,add_comm t,sub_add_cancel]
  have e (t : ℝ) : c.exp (t • X) = c.exp 0 := by
    have ht : F t = F 0 :=
      is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
    unfold F at ht
    rw [zero_smul] at ht
    apply hinj
    apply Units.ext
    exact congrArg ContinuousLinearMap.toLinearMap ht
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t • X ∈ c.exp.source := by
    apply mem_nhdsWithin_of_mem_nhds
    have hc : ContinuousAt (fun t : ℝ => t • X) 0 :=
      continuousAt_id.smul continuousAt_const
    exact hc.preimage_mem_nhds (by simpa only [zero_smul] using c.exp.open_source.mem_nhds c.zero_mem)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,mem⟩ := (pos.and small).exists
  have eq := c.exp.injOn mem c.zero_mem (e t)
  exact (smul_eq_zero.mp eq).resolve_left (ne_of_gt ht)

variable [IsTopologicalGroup G]

omit [IsScalarTower ℝ ℂ E] in
/-- The differential intertwines the actual adjoint action and matrix
conjugation. We use the inverse of exp only near the group identity. -/
theorem tangent_ad (hol : DifferentiableAt ℂ (localRep c ι) 0)
    (g : G) (X : E) :
    tangentRep c ι (c.Ad g X) = conjugate (ι g) (tangentRep c ι X) := by
  have h1 : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hc : ContinuousAt (fun x : E => g * c.exp x * g⁻¹) 0 :=
    (continuousAt_const.mul (c.exp.continuousAt c.zero_mem)).mul continuousAt_const
  have hm : ∀ᶠ x in 𝓝 (0 : E), g * c.exp x * g⁻¹ ∈ c.exp.target :=
    hc.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero,mul_one,mul_inv_cancel] using h1))
  have hz : c.conjugation g 0 = 0 := by
    simp only [ExpChart.conjugation,c.exp_zero,mul_one,mul_inv_cancel]
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have hd : HasFDerivAt (localRep c ι) (fderiv ℂ (localRep c ι) 0) (c.conjugation g 0) := by
    rw [hz]
    exact hol.hasFDerivAt
  have left := hd.comp 0 (ExpChart.conjugation_diff c g).hasFDerivAt
  have right := (hol.hasFDerivAt.const_mul (R ι g)).mul_const' (R ι (g⁻¹))
  have hEq : localRep c ι ∘ c.conjugation g =ᶠ[𝓝 0]
      fun x => R ι g * localRep c ι x * R ι (g⁻¹) := by
    filter_upwards [hm] with x hx
    simp only [localRep,ExpChart.conjugation,Function.comp_apply,c.exp.right_inv hx,R_mul]
  have e := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq hEq)) X
  change fderiv ℂ (localRep c ι) 0 (c.Ad g X) =
    R ι g * fderiv ℂ (localRep c ι) 0 X * R ι (g⁻¹) at e
  have hi : R ι (g⁻¹) = LinearMap.toContinuousLinearMap ((ι g)⁻¹).val := by
    unfold R
    rw [map_inv]
  rw [hi] at e
  exact congrArg ContinuousLinearMap.toLinearMap e

end ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
end
