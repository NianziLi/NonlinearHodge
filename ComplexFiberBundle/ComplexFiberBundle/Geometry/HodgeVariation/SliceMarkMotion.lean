import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Complex Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U X ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] {j : CurveAtlas X ι}

/-- A smooth change of the marking in fixed local coordinates, based at
the identity. No holomorphic dependence on the parameter is needed. -/
structure SliceMotion (j : CurveAtlas X ι) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  α : U → X → X
  init : ∀ x, α 0 x = x
  cont : ∀ x, ContinuousAt (fun t => α t x) 0
  sm : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞
    (fun p : U × ℂ => j.e i (α p.1 ((j.e i).symm p.2))) (0,z)

namespace SliceMotion
variable (M : SliceMotion j U)

def localMap (i : ι) (p : U × ℂ) : ℂ := j.e i (M.α p.1 ((j.e i).symm p.2))

theorem base (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    M.localMap i (0,z) = z := by
  rw [localMap,M.init,(j.e i).right_inv hz]

def spatial (i : ι) (p : U × ℂ) (d : ℂ) := fderiv ℝ (M.localMap i) p (0,d)

theorem spatial_base (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (d : ℂ) :
    M.spatial i (0,z) d = d := by
  have hm : HasFDerivAt (fun x : ℂ => ((0:U),x))
      (ContinuousLinearMap.inr ℝ U ℂ) z := hasFDerivAt_prodMk_right _ _
  have he : M.localMap i ∘ (fun x => (0,x)) =ᶠ[𝓝 z] id :=
    ((j.e i).open_target.eventually_mem hz).mono fun x hx => M.base i x hx
  have hd : DifferentiableAt ℝ (M.localMap i) (0,z) := (M.sm i z hz).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.comp z hm).unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h d

def velocity (a : U) : TangentField j where
  v i z := fderiv ℝ (M.localMap i) (0,z) (a,0)
  smooth i z hz := by
    have h : ContDiffAt ℝ ∞ (fderiv ℝ (M.localMap i)) (0,z) :=
      (M.sm i z hz).fderiv_right (by simp)
    exact (h.comp z (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  law i k x hi hk := by
    let F (l : ι) (t : U) := j.e l (M.α t x)
    have hF (l : ι) (hl : x ∈ (j.e l).source) :
        fderiv ℝ (F l) 0 a = fderiv ℝ (M.localMap l) (0,j.e l x) (a,0) ∧
          DifferentiableAt ℝ (F l) 0 := by
      let z := j.e l x
      have hd : DifferentiableAt ℝ (M.localMap l) (0,z) :=
        (M.sm l z ((j.e l).map_source hl)).differentiableAt (by simp)
      have hq : HasFDerivAt (fun t : U => (t,z)) (ContinuousLinearMap.inl ℝ U ℂ) 0 :=
        hasFDerivAt_prodMk_left _ _
      have he : M.localMap l ∘ (fun t => (t,z)) = F l := by
        ext t
        simp only [Function.comp_apply,localMap,z,(j.e l).left_inv hl,F]
      have hr := hd.hasFDerivAt.comp 0 hq
      rw [he] at hr
      exact ⟨DFunLike.congr_fun hr.fderiv a,hr.differentiableAt⟩
    let g := fun z => j.e k ((j.e i).symm z)
    have hg : HasDerivAt g (j.jac i k x) (F i 0) := by
      rw [show F i 0 = j.e i x from congrArg _ (M.init x)]
      exact (j.compatible i k x hi hk).hasDerivAt
    have he : F k =ᶠ[𝓝 0] g ∘ F i := by
      filter_upwards [(M.cont x).eventually
        ((j.e i).open_source.eventually_mem (show M.α 0 x ∈ _ by rw [M.init]; exact hi))] with t ht
      exact congrArg (j.e k) ((j.e i).left_inv ht).symm
    have hr := (((hg.hasFDerivAt.restrictScalars ℝ).comp 0
      (hF i hi).2.hasFDerivAt).congr_of_eventuallyEq he).fderiv
    rw [← (hF i hi).1,← (hF k hk).1,hr]
    change _ = fderiv ℝ (F i) 0 a * j.jac i k x
    exact mul_comm _ _

theorem spatial_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (d : ℂ) {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0) :
    HasDerivAt (fun t => M.spatial i (γ t,z) d)
      (fderiv ℝ ((M.velocity a).v i) z d) 0 := by
  let F := M.localMap i
  have hc : ContDiffAt ℝ ∞ F (0,z) := M.sm i z hz
  have dh : ContDiffAt ℝ ∞ (fderiv ℝ F) (0,z) := hc.fderiv_right (by simp)
  have hd := (dh.differentiableAt (by simp)).hasFDerivAt
  let H := fderiv ℝ (fderiv ℝ F) (0,z)
  have hx : fderiv ℝ ((M.velocity a).v i) z d = H (0,d) (a,0) := by
    have hm : HasFDerivAt (fun x : ℂ => ((0:U),x))
        (ContinuousLinearMap.inr ℝ U ℂ) z := hasFDerivAt_prodMk_right _ _
    have he := ((hd.comp z hm).clm_apply (hasFDerivAt_const (a,(0:ℂ)) z)).fderiv
    have he' := DFunLike.congr_fun he d
    simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at he'
    exact he'
  have hy : H (0,d) (a,0) = H (a,0) (0,d) := hc.isSymmSndFDerivAt (by simp) _ _
  rw [hx,hy]
  have hd' : HasFDerivAt (fderiv ℝ F) H (γ 0,z) := by rw [h₀]; exact hd
  simpa only [spatial,F,Function.comp_apply,map_zero,add_zero] using
    (hd'.comp_hasDerivAt (0:ℝ) (h.prodMk (hasDerivAt_const 0 z))).clm_apply
      (hasDerivAt_const 0 ((0:U),d))

end SliceMotion

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
