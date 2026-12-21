import NonlinearBKNMorphism.Cohomology.Transgression.ClassOperations
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneMetric

/-!
# Hyperplane curvature from the Hermitian norm on homogeneous coordinates

The imaginary part of the antisymmetrized line connection is minus
one half of the real Levi form in the order used for Hamiltonians.
Thus the global real form is 2π times the first Chern form. To compute
it at an arbitrary nonzero linear denominator, take that denominator
as the local frame at the point and use invariance under frame changes.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

section Euclidean

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T] {φ : T → ℝ} {x : T}

theorem lineForm_levi (h : ContDiffAt ℝ ∞ φ x) (u w : T) :
    (fderiv ℝ (lineForm φ) x w) u - (fderiv ℝ (lineForm φ) x u) w =
      Complex.I * ((-(levi φ x ![u,w] / 2) : ℝ) : ℂ) := by
  have h₂ := h.of_le (m := 2) (by simp)
  have im (v z : T) : (fderiv ℝ (lineForm φ) x v z).im =
      -(fderiv ℝ (fderiv ℝ φ) x v (Complex.I • z) / 2) := by
    let l : (T →L[ℂ] ℂ) →L[ℝ] ℝ :=
      Complex.imCLM.comp ((ContinuousLinearMap.apply ℂ ℂ z).restrictScalars ℝ)
    let r : (T →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (-(2 : ℝ)⁻¹) • ContinuousLinearMap.apply ℝ ℝ (Complex.I • z)
    have eq : l ∘ lineForm φ = r ∘ fderiv ℝ φ := by
      funext p
      change (lineForm φ p z).im = -(2:ℝ)⁻¹ * (fderiv ℝ φ p (Complex.I • z))
      rw [lineForm_im,div_eq_inv_mul,neg_mul]
    have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have he := (l.hasFDerivAt.comp x (lineForm_diff h₂).hasFDerivAt).fderiv
    rw [eq,(r.hasFDerivAt.comp x hd.hasFDerivAt).fderiv] at he
    rw [div_eq_inv_mul,← neg_mul]
    exact DFunLike.congr_fun he.symm v
  apply Complex.ext
  · rw [lineForm_closed_re h₂]
    simp
  · rw [Complex.sub_im,im,im,Complex.I_mul_im,Complex.ofReal_re,levi_apply h]
    ring

end Euclidean

variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)

local notation "F" => (V I →L[ℂ] ℂ)
local notation "Y" => L.Y.carrier
local notation "E" => L.Y.model
local notation "RI" => 𝓘(ℝ,E)
local notation "CI" => 𝓘(ℂ,E)

def hyperplaneForm : Subfibrations.TwoForm E Y := (2 * Real.pi) • c.hyperplaneLine.c₁

private theorem log_eq (U : F) {y : Y} (hy : U (c.lift y) ≠ 0) :
    logNorm c c.hyperplaneLog U y = Real.log (c.hyperplaneNorm U y) := by
  rw [logNorm,Coordinates.hyperplaneLog,Coordinates.hyperplaneNorm,
    Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (c.nonzero y)))]
  ring

theorem hyperplane_weight (p : Y) (U : F) (x : E) (hx : x ∈ (chartAt E p).target)
    (hu : U (c.lift ((chartAt E p).symm x)) ≠ 0) :
    ContDiffAt ℝ ∞ (weight c c.hyperplaneLog U p) x := by
  let d := chartAt E p
  have hs : ContMDiffAt RI RI ∞ d.symm x :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds hx)
  have h := ((c.hyperplaneNorm_smooth U _ hu).comp x hs).contDiffAt
  refine (h.log (c.hyperplaneNorm_pos U _ hu).ne').congr_of_eventuallyEq ?_
  filter_upwards [(d.symm.continuousAt hx).eventually ((c.open_nonzero U).eventually_mem hu)]
    with y hy
  exact log_eq L c U hy

private theorem forward_back (p : Y) (x : E) (hx : x ∈ (chartAt E p).target) (u : E) :
    D E E (chartAt E p) ((chartAt E p).symm x)
      (D E E (chartAt E p).symm x u) = u := by
  let d := chartAt E p
  have he : d ∘ d.symm =ᶠ[𝓝 x] id := by
    filter_upwards [d.open_target.eventually_mem hx] with y hy using d.right_inv hy
  have hh := mfderiv_comp x ((mdifferentiable_chart (I := RI) p).mdifferentiableAt
    (d.map_target hx)) ((mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx)
  rw [he.mfderiv_eq,mfderiv_id] at hh
  exact DFunLike.congr_fun hh.symm u

set_option maxHeartbeats 1200000 in
theorem hyperplane_plot (p : Y) (U : F) (x : E) (hx : x ∈ (chartAt E p).target)
    (hu : U (c.lift ((chartAt E p).symm x)) ≠ 0) (v w : E) :
    plot (hyperplaneForm L c) (chartAt E p).symm x ![v,w] =
      -(levi (weight c c.hyperplaneLog U p) x ![v,w] / 2) := by
  classical
  let d := chartAt E p
  let y := d.symm x
  have hy : y ∈ d.source := d.map_target hx
  have hxy : d y = x := d.right_inv hx
  let a : Y → F := fun z => if U (c.lift z) ≠ 0 then U else c.hyperplaneFrame z
  have ha (z : Y) : a z (c.lift z) ≠ 0 := by
    dsimp only [a]
    split
    · assumption
    · exact c.hyperplaneFrame_ne z
  let J := c.hyperplaneAtlas a ha
  have he : c.hyperplaneLine.c₁ = J.c₁ :=
    c.hyperplane_c₁_eq c.hyperplaneFrame a c.hyperplaneFrame_ne ha
  have ha' : a y = U := ite_eq_left hu
  have hlog : J.logWeight y =ᶠ[𝓝 y] weight c c.hyperplaneLog U p ∘ d := by
    filter_upwards [d.open_source.eventually_mem hy,(c.open_nonzero U).eventually_mem hu]
      with t ht hm
    change Real.log (c.hyperplaneNorm (a y) t) = logNorm c c.hyperplaneLog U (d.symm (d t))
    rw [ha',d.left_inv ht,log_eq L c U hm]
  have dk : ContDiffAt ℝ ∞ (weight c c.hyperplaneLog U p) (d y) := by
    rw [hxy]
    exact hyperplane_weight L c p U x hx hu
  have hc : ContMDiffAt CI CI ∞ d y := contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  have hd := ddc_local hlog dk hc (smoothAt_of_complex hc)
  rw [plot_eval,hyperplaneForm,he]
  change (2 * Real.pi) * J.c₁ y ![D E E d.symm x v,D E E d.symm x w] = _
  rw [J.c₁_eq_ddc (J.center y)]
  change (2 * Real.pi) * (-(4 * Real.pi)⁻¹ * (show E [⋀^Fin 2]→L[ℝ] ℝ from
    ddc E (J.logWeight y) y) ![D E E d.symm x v,D E E d.symm x w]) = _
  rw [hd,ContinuousAlternatingMap.compContinuousLinearMap_apply,hxy]
  have e' : (fun i => D E E d y (![D E E d.symm x v,D E E d.symm x w] i)) = ![v,w] := by
    funext i
    fin_cases i
    · exact forward_back L p x hx v
    · exact forward_back L p x hx w
  change 2 * Real.pi * (-(4 * Real.pi)⁻¹ * levi (weight c c.hyperplaneLog U p) x
    (fun i => D E E d y (![D E E d.symm x v,D E E d.symm x w] i))) = _
  rw [e']
  field_simp
  ring

theorem hyperplane_curvature :
    HyperplaneCurvature L c c.hyperplaneLog (hyperplaneForm L c) where
  smooth := fun q V ho hp => (c.hyperplaneLine.smooth_c₁ q V ho hp).const_smul (2 * Real.pi)
  closed := closed_smul c.hyperplaneLine.closed_c₁ _
  regular := hyperplane_weight L c
  curvature p U x hx hu v w := by
    rw [hyperplane_plot L c p U x hx hu v w]
    exact lineForm_levi (hyperplane_weight L c p U x hx hu) v w

theorem exists_hyperplaneCurvature :
    ∃ ρ Ω, HyperplaneCurvature L c ρ Ω :=
  ⟨_,_,hyperplane_curvature L c⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
