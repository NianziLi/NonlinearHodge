import NonlinearBKNMorphism.Geometry.HodgeVariation.SliceNijenhuis
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The mixed second derivatives cancel after applying the injective derivative of
a coordinate map. This calculation also applies to a normed source without a
chosen inner product. -/
theorem chart_nijenhuis_identity (A : V → V →L[ℝ] V) (x : V)
    (g : V → W) (I₀ : W →L[ℝ] W)
    (hg : ContDiffAt ℝ 2 g x) (hA : DifferentiableAt ℝ A x)
    (injective : Function.Injective (fderiv ℝ g x))
    (chart : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ g y (A y v) = I₀ (fderiv ℝ g y v)) (u v : V) :
    fderiv ℝ A x (A x u) v - fderiv ℝ A x (A x v) u =
      A x (fderiv ℝ A x u v - fderiv ℝ A x v u) := by
  let K := fderiv ℝ g x
  let D := fderiv ℝ A x
  let H := fderiv ℝ (fderiv ℝ g) x
  have dg : HasFDerivAt (fderiv ℝ g) H x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have dA : HasFDerivAt A D x := hA.hasFDerivAt
  have rate (a b : V) : K (D a b) + H a (A x b) = I₀ (H a b) := by
    have left := dg.clm_apply (dA.clm_apply (hasFDerivAt_const b x))
    have right := I₀.hasFDerivAt.comp x (dg.clm_apply (hasFDerivAt_const b x))
    have germ : (fun y => fderiv ℝ g y (A y b)) =ᶠ[𝓝 x] fun y => I₀ (fderiv ℝ g y b) :=
      chart.mono fun _ h => h b
    have eq := left.fderiv.symm.trans (germ.fderiv_eq.trans right.fderiv)
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add]
      using congrArg (fun L : V →L[ℝ] W => L a) eq
  have pull (a b : V) : K (D a b) = I₀ (H a b) - H a (A x b) :=
    (eq_sub_iff_add_eq.mpr (rate a b))
  have symm (a b : V) : H a b = H b a := (hg.isSymmSndFDerivAt (by simp)).eq a b
  have comm (a : V) : K (A x a) = I₀ (K a) := Filter.Eventually.self_of_nhds chart a
  apply injective
  change K (D (A x u) v - D (A x v) u) = K (A x (D u v - D v u))
  simp only [comm,map_sub,pull]
  rw [symm (A x u) (A x v),symm u v,symm u (A x v),symm v (A x u)]
  abel

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Complex coordinates annihilate the Nijenhuis tensor on each fiber. -/
theorem nijenhuis_of_chart {J : E → E →L[ℝ] E} {x : E}
    (hJ : DifferentiableAt ℝ J x) (C : OpenPartialHomeomorph E F)
    (hx : x ∈ C.source)
    (hc : ∀ y ∈ C.source, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ C.symm (C y) ∧
      ∀ v, fderiv ℝ C y (J y v) = Complex.I • fderiv ℝ C y v)
    (v w : E) : nijenhuis J x v w = 0 := by
  have hg := ((hc x hx).2.1.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hc x hx).1.differentiableAt (by simp)).hasFDerivAt
  have germ : (C.symm ∘ C) =ᶠ[𝓝 x] id :=
    (C.open_source.eventually_mem hx).mono fun _ hy => C.left_inv hy
  have he := hg.fderiv.symm.trans
    (germ.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℝ) x).fderiv)
  have hleft : Function.LeftInverse (fderiv ℝ C.symm (C x)) (fderiv ℝ C x) :=
    fun v => congrArg (fun T : E →L[ℝ] E => T v) he
  have hh := chart_nijenhuis_identity J x C (Complex.I • ContinuousLinearMap.id ℝ F)
    ((hc x hx).1.of_le (by simp)) hJ hleft.injective
    ((C.open_source.eventually_mem hx).mono fun y hy a => (hc y hy).2.2 a) v w
  unfold nijenhuis
  dsimp only
  rw [hh, map_sub, map_sub]
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
