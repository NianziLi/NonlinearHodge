import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns
import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric

noncomputable section
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Set Filter
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open scoped Topology ContDiff Manifold
namespace NonlinearHodge.PaperGeometry.SuspendedMetric
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
universe u
variable {M : ComplexManifold.{u}} {ωM : Tensor M} (h : Kahler M ωM)

include h in
theorem Kahler.skew_im (y : M.carrier) (u v : M.model) :
    (ωM.eval (y,u,v)).im = -(ωM.eval (y,v,u)).im := by
  rw [h.hermitian y u v]
  exact Complex.conj_im _

private def imSecond (h : Kahler M ωM) (y : M.carrier) (u : M.model) : M.model →ₗ[ℝ] ℝ where
  toFun v := (ωM.eval (y,u,v)).im
  map_add' v w := by rw [h.add, Complex.add_im]
  map_smul' r v := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [← Complex.coe_smul, h.smul]
    simp

/-- Imaginary part of the Hermitian tensor in preferred tangent coordinates. -/
def Kahler.realForm (h : Kahler M ωM) (y : M.carrier) : Bil M.model :=
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u => (imSecond h y u).toContinuousLinearMap
       map_add' := by
         intro u v
         apply ContinuousLinearMap.ext
         intro w
         change (ωM.eval (y,u+v,w)).im = (ωM.eval (y,u,w)).im + (ωM.eval (y,v,w)).im
         rw [h.skew_im y (u+v) w, h.add, Complex.add_im,
           h.skew_im y u w, h.skew_im y v w, neg_add]
       map_smul' := by
         intro r u
         apply ContinuousLinearMap.ext
         intro w
         change (ωM.eval (y,r • u,w)).im = r * (ωM.eval (y,u,w)).im
         rw [h.skew_im y (r • u) w,h.skew_im y u w, ← Complex.coe_smul, h.smul]
         simp } : M.model →ₗ[ℝ] (M.model →L[ℝ] ℝ))

theorem Kahler.realForm_eval (y : M.carrier) (u v : M.model) :
    h.realForm y u v = (ωM.eval (y,u,v)).im := rfl

theorem Kahler.realForm_I (y : M.carrier) (u v : M.model) :
    h.realForm y u (Complex.I • v) = (ωM.eval (y,u,v)).re := by
  rw [h.realForm_eval,h.smul,Complex.I_mul_im]

theorem jac_chart_symm (b : M.carrier) {z : M.model} (hz : z ∈ (chartAt M.model b).target) :
    chartD b z =
      (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (chartAt M.model b).symm z :
        M.model →L[ℂ] M.model).restrictScalars ℝ := by
  let φ := (chartAt M.model b).symm
  have hd := ((mdifferentiable_chart (I := 𝓘(ℂ,M.model)) b).mdifferentiableAt_symm hz).hasMFDerivAt.2
  change HasFDerivWithinAt (fun x => chartAt M.model (φ z) (φ x))
    (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) φ z : M.model →L[ℂ] M.model)
    (range (id : M.model → M.model)) z at hd
  rw [Set.range_id] at hd
  exact ((hd.hasFDerivAt univ_mem).restrictScalars ℝ).fderiv

theorem Kahler.realForm_chart (b : M.carrier) (u v : M.model) {z : M.model}
    (hz : z ∈ (chartAt M.model b).target) :
    twoChart h.realForm b z u v =
      (coefficient M ωM (chartAt M.model b).symm u v z).im := by
  unfold twoChart
  rw [Definition515.reparam_eval, jac_chart_symm b hz]
  rfl

private theorem clm_eval_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → Bil V) (x : V) (hd : ContDiffAt ℝ ∞ A x)
    (u v t : V) :
    fderiv ℝ (fun z => A z u v) x t = fderiv ℝ A x t u v := by
  have d := (hd.differentiableAt (by simp)).hasFDerivAt
  have hu := d.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)
  have hv := hu.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  rw [hv.fderiv]
  simp

theorem Kahler.realForm_isKahler : IsKahler h.realForm := by
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model
  refine ⟨⟨h.skew_im,?_⟩,?_,?_⟩
  · intro b z hz
    let e := chartAt M.model b
    have he : MDifferentiableOn 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e.symm e.target :=
      fun _ hx => ((mdifferentiable_chart (I := 𝓘(ℂ,M.model)) b).mdifferentiableAt_symm
        hx).mdifferentiableWithinAt
    let R := twoChart h.realForm b
    have heq (v w : M.model) : (fun x => R x v w) =ᶠ[𝓝 z]
        (fun x => (coefficient M ωM e.symm v w x).im) :=
      (e.open_target.eventually_mem hz).mono fun _ hx => h.realForm_chart b v w hx
    have hs : ContDiffAt ℝ ∞ R z := by
      refine contDiffAt_clm_of_apply R z (fun u =>
        contDiffAt_clm_of_apply (fun x => R x u) z (fun v => ?_))
      have hu := (h.smooth e.open_target e.symm he u v).contDiffAt
        (e.open_target.mem_nhds hz)
      exact (Complex.imCLM.contDiff.contDiffAt.comp z hu).congr_of_eventuallyEq (heq u v)
    refine ⟨hs,?_⟩
    intro u v w
    have hd (a b c : M.model) : fderiv ℝ (fun x => (coefficient M ωM e.symm a b x).im) z c =
        fderiv ℝ R z c a b := by
      rw [← (heq a b).fderiv_eq]
      exact clm_eval_derivative R z hs a b c
    have hc := h.closed e.open_target e.symm he z hz u v w
    rw [hd,hd,hd] at hc
    have hsk : fderiv ℝ R z v w u = - fderiv ℝ R z v u w := by
      have he' : (fun q => R q w u) = -(fun q => R q u w) :=
        funext fun q => h.skew_im (e.symm q) (chartD b q w) (chartD b q u)
      rw [← clm_eval_derivative R z hs, ← clm_eval_derivative R z hs, he', fderiv_neg]
      rfl
    rw [hsk] at hc
    change fderiv ℝ R z u v w = fderiv ℝ R z v u w - fderiv ℝ R z w u v
    exact sub_eq_zero.mp (by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc]
      exact hc)
  · intro y u v
    rw [h.realForm_I,h.hermitian y (Complex.I • u) v, h.smul]
    simp [h.realForm_eval, h.skew_im y v u]
  · intro y v hv
    rw [h.realForm_I]
    exact h.positive y v hv

end NonlinearHodge.PaperGeometry.SuspendedMetric
end
