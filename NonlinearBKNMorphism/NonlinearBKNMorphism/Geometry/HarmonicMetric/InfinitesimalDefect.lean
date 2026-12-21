import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCalculus

/-!
# The imaginary derivative of the metric defect

For a family of holomorphic changes of variables, the logarithm of
the Jacobian contributes no Levi curvature. If the metric is fixed on
a real curve in parameter space, the derivative in the rotated
direction is a primitive of the mixed curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations
open scoped ContDiff Topology
open private derivative_fixed from NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedMixed

set_option maxHeartbeats 900000

variable {T E : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {p v : T} {z : E} {U : Set T}
    {m : E → ℝ} {d : T × E → ℂ} {φ : T × E → E} {f : T → E → ℝ}

theorem derivative_defect (hv : Through U p v)
    (hφ : ContDiffAt ℂ ∞ φ (p,z)) (hm : ContDiffAt ℝ ∞ m (φ (p,z)))
    (hd : ContDiffAt ℂ ∞ d (p,z)) (hn : d (p,z) ≠ 0)
    (he : ∀ᶠ u in 𝓝 (p,z),
      m (φ u) + Real.log (‖d u‖ ^ 2) = f u.1 u.2 + m u.2)
    (hi : ∀ x ∈ U, ∀ y, f x y = 0) :
    let s := fun y => fderiv ℝ (fun x => f x y) p (Complex.I • v)
    ContDiffAt ℝ ∞ s z ∧ ∀ w : E, fderiv ℝ s z w =
      levi m (φ (p,z)) ![fderiv ℝ φ (p,z) (v,0),fderiv ℝ φ (p,z) (0,w)] := by
  let k := fun u => m (φ u) + Real.log (‖d u‖ ^ 2)
  let b := fun y : E => (p,y)
  let s := fun y => fderiv ℝ (fun x => f x y) p (Complex.I • v)
  have hk : ContDiffAt ℝ ∞ k (p,z) :=
    (hm.comp (p,z) (hφ.restrict_scalars ℝ)).add (((hd.restrict_scalars ℝ).norm_sq ℂ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  have hb : ContDiffAt ℝ ∞ b z := contDiffAt_const.prodMk contDiffAt_id
  have hp : p ∈ U := by
    obtain ⟨c,ht,_,hu⟩ := hv
    exact ht ▸ hu.self_of_nhds
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp he
  have hn' : ∀ᶠ y in 𝓝 z, y ∈ W ∧ DifferentiableAt ℝ k (p,y) := by
    filter_upwards [hW,hb.continuousAt.eventually
      ((hk.of_le (m := 1) (by simp)).eventually (by simp))] with y hy h'
    exact ⟨hy,h'.differentiableAt (by simp)⟩
  have h₁ : ∀ᶠ y in 𝓝 z, fderiv ℝ k (p,y) (v,0) = fderiv ℝ k (p,z) (v,0) := by
    filter_upwards [hn'] with y hy
    apply derivative_fixed hv (hk.differentiableAt (by simp)) hy.2
    filter_upwards [hV] with x hx hu
    have g (x : T) (hx : x ∈ V) (hu : x ∈ U) (b : E) (ht : b ∈ W) : k (x,b) = m b :=
      (h (a := (x,b)) ⟨hx,ht⟩).trans (by rw [hi x hu,zero_add])
    rw [g x hx hu y hy.1,g x hx hu z (mem_of_mem_nhds hW),
      g p (mem_of_mem_nhds hV) hp y hy.1,g p (mem_of_mem_nhds hV) hp z (mem_of_mem_nhds hW)]
  have h₂ : s =ᶠ[𝓝 z] fun y => fderiv ℝ k (p,y) (Complex.I • (v,(0:E))) := by
    filter_upwards [hn'] with y hy
    have h' := (hy.2.hasFDerivAt.comp p
      ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) (x := p) y))).sub_const (m y)
    have ht : (fun x => f x y) =ᶠ[𝓝 p] fun x => k (x,y) - m y := by
      filter_upwards [hV] with x hx
      exact (eq_sub_iff_add_eq.mpr (h (a := (x,y)) ⟨hx,hy.1⟩).symm)
    have e := (h'.congr_of_eventuallyEq ht).fderiv
    unfold s
    rw [e,show Complex.I • ((v,0) : T × E) = (Complex.I • v,0) by simp]
    rfl
  let L := fderiv ℝ (fderiv ℝ k) (p,z)
  let j : E →L[ℝ] T × E := (0 : E →L[ℝ] T).prod (ContinuousLinearMap.id ℝ E)
  have db : HasFDerivAt b j z := (hasFDerivAt_const (𝕜 := ℝ) (x := z) p).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) z)
  have dk : HasFDerivAt (fderiv ℝ k ∘ b) (L.comp j) z :=
    ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp z db
  have dh := (hk.fderiv_right (m := ∞) (by simp)).comp z hb
  refine ⟨(dh.clm_apply (contDiffAt_const (c := Complex.I • (v,(0:E))))).congr_of_eventuallyEq h₂,?_⟩
  intro w
  have d₁ := (dk.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (x := z) (v,(0:E)))).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (x := z) (fderiv ℝ k (p,z) (v,0))).congr_of_eventuallyEq h₁)
  have d₂ := ((dk.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (x := z)
    (Complex.I • (v,(0:E))))).congr_of_eventuallyEq h₂).fderiv
  have ez : L (0,Complex.I • w) (v,0) = 0 := by
    have eq : fderiv ℝ k (p,z) 0 + L (0,Complex.I • w) (v,0) = 0 :=
      DFunLike.congr_fun d₁ (Complex.I • w)
    rwa [map_zero,zero_add] at eq
  have ee : fderiv ℝ s z w = L (0,w) (Complex.I • (v,(0:E))) := by
    have eq : fderiv ℝ s z w = fderiv ℝ k (p,z) 0 + L (0,w) (Complex.I • (v,(0:E))) :=
      DFunLike.congr_fun d₂ w
    rwa [map_zero,zero_add] at eq
  have e : fderiv ℝ s z w = levi k (p,z) ![(v,0),(0,w)] := by
    rw [levi_apply hk,hk.isSymmSndFDerivAt (by simp) (v,0) _,
      show Complex.I • ((0:T),w) = (0,Complex.I • w) by simp,ez,sub_zero,ee]
  have hq := Bochner.Line.Atlas.levi_root (f := k) (hd.inv hn) (inv_ne_zero hn)
    (hm.comp (p,z) (hφ.restrict_scalars ℝ)) 1 (by
      filter_upwards with u
      simp only [k,Function.comp_apply,Pi.inv_apply,norm_inv,inv_pow,Real.log_inv,sub_neg_eq_add,one_mul])
  rw [one_smul,levi_pull hm hφ] at hq
  rw [e,hq,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext t
  fin_cases t <;> rfl

end NonlinearBKNMorphism.Polarized.Principal
