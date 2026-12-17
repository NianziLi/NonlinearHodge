import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem smoothLocalInverse (f : E → E) (h0 : f 0 = 0)
    (hf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x)
    (df : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ g : E → E, g 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y ∧ f (g y) = y) ∧
      ∀ᶠ x in 𝓝 0, g (f x) = x := by
  have df' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := df
  let e := hf.self_of_nhds.toOpenPartialHomeomorph f df' (by simp)
  have hs : (0:E) ∈ e.source := hf.self_of_nhds.mem_toOpenPartialHomeomorph_source df' (by simp)
  have hz : e 0 = 0 := h0
  have ht : (0:E) ∈ e.target := hz ▸ e.map_source hs
  have eq : e.symm 0 = 0 := by simpa only [hz] using e.left_inv hs
  refine ⟨e.symm,eq,?_,(e.open_source.eventually_mem hs).mono fun _ hx => e.left_inv hx⟩
  have hd : (fderiv ℝ f 0).IsInvertible := by
    rw [df'.fderiv]
    exact ⟨_,rfl⟩
  have he := (hf.self_of_nhds.continuousAt_fderiv (by simp)).eventually hd.eventually_nhds
  have te : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [eq] using (e.symm.continuousAt ht).tendsto
  filter_upwards [e.open_target.eventually_mem ht,te.eventually hf,te.eventually he] with y hy h hy'
  refine ⟨?_,e.right_inv hy⟩
  obtain ⟨L,hL⟩ := hy'
  have d : HasFDerivAt f (L : E →L[ℝ] E) (e.symm y) := by
    rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hy d h

abbrev Params (E : Type*) := (ℝ × ℂ) × E

/-- For small real scale r the equation u = v + r² N(r,t,u)
can be solved smoothly, including in the translation variable t.
The square on the scale makes the derivative at zero the identity. -/
theorem smallSolution (N : Params E → E) (h : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ N x) :
    ∃ U : Params E → E, U 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ U x ∧ U x = x.2 + x.1.1^2 • N (x.1,U x)) ∧
      ∀ᶠ x in 𝓝 0, U (x.1,x.2 - x.1.1^2 • N x) = x.2 := by
  let W := fun x : Params E => ((0 : ℝ × ℂ),N x)
  let f := fun x : Params E => x - x.1.1 • (x.1.1 • W x)
  have fst (x : Params E) : (f x).1 = x.1 := by simp [f,W]
  have snd (x : Params E) : (f x).2 = x.2 - x.1.1^2 • N x := by
    simp only [f,W,Prod.snd_sub,Prod.smul_snd,smul_smul,sq]
  have f0 : f 0 = 0 := by simp [f]
  have hf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x := by
    filter_upwards [h] with x hx
    have hw : ContDiffAt ℝ ∞ W x := contDiffAt_const.prodMk hx
    have hr : ContDiffAt ℝ ∞ (fun x : Params E => x.1.1) x := by fun_prop
    exact contDiffAt_id.sub (hr.smul (hr.smul hw))
  have dr := (show DifferentiableAt ℝ (fun x : Params E => x.1.1) 0 by fun_prop).hasFDerivAt
  have hw : ContDiffAt ℝ ∞ W 0 := contDiffAt_const.prodMk h.self_of_nhds
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ (Params E)) 0 := by
    have hh := (hasFDerivAt_id (𝕜:=ℝ) (0:Params E)).sub
      (dr.smul (dr.smul (hw.differentiableAt (by simp)).hasFDerivAt))
    simpa [f] using! hh
  obtain ⟨g,hg,h₁,h₂⟩ := smoothLocalInverse f f0 hf df
  refine ⟨fun x => (g x).2,by simp [hg],?_,?_⟩
  · filter_upwards [h₁] with x hx
    refine ⟨hx.1.snd,?_⟩
    have hp := (fst (g x)).symm.trans (congrArg Prod.fst hx.2)
    have hv := (snd (g x)).symm.trans (congrArg Prod.snd hx.2)
    have he : (x.1,(g x).2) = g x := by rw [← hp]
    rw [he,← hp]
    exact sub_eq_iff_eq_add.mp hv
  · filter_upwards [h₂] with x hx
    have e : (x.1,x.2 - x.1.1^2 • N x) = f x := Prod.ext (fst x).symm (snd x).symm
    rw [e,hx]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
