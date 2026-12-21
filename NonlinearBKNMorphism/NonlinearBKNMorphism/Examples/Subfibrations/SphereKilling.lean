import NonlinearBKNMorphism.Examples.Subfibrations.SphereAdapted
import NonlinearBKNMorphism.Geometry.Products.KillingNaturality
import NonlinearBKNMorphism.Geometry.Correspondence.KillingPullback

/-!
# The real form in Remark 5.24 consists of Killing fields

We verify the infinitesimal isometry equation in an affine chart, then
transport it to arbitrary smooth fiber parameters with invertible
complex-linear derivative.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff ComplexConjugate NonlinearBKNMorphism.Subexamples.Conic.Elliptic

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)

set_option maxHeartbeats 1000000

open HarmonicMetric VectorField
open private reflected from NonlinearBKNMorphism.Geometry.Products.KillingNaturality
open private differential_snd from NonlinearBKNMorphism.Examples.Morphisms.NoncompactTarget

def metric (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fs z • innerSL ℝ

theorem metric_apply (z u v : ℂ) :
    metric z u v = fs z * (u.re * v.re + u.im * v.im) := by
  change fs z * inner ℝ u v = _
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  change fs z * (conj u * v).re = _
  simp

private theorem scalar_metric_diff {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z : ℂ) (H : Z) : DifferentiableAt ℝ (fun x => fs x • H) z := by
  have h : ContDiff ℝ ∞ fs :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℂ)).pow 2)
      (fun z : ℂ => by positivity)
  exact (h.differentiable (by simp) z).smul_const H

theorem metric_diff (z : ℂ) : DifferentiableAt ℝ metric z := by
  exact scalar_metric_diff (Z := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) z (innerSL ℝ)

theorem metric_deriv (z w u v : ℂ) :
    fderiv ℝ (fun t => metric t u v) z w =
      -(4 * (z.re * w.re + z.im * w.im)) * (u.re * v.re + u.im * v.im) /
      (1 + ‖z‖^2)^3 := by
  let q (t : ℝ) := z + t • w
  have hq : HasDerivAt q w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have hn : HasDerivAt (fun t => ‖q t‖^2) (2 * inner ℝ z w) 0 := by simpa [q] using hq.norm_sq
  have hd := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div ((hn.const_add 1).pow 2)
    (by dsimp; positivity)).mul_const (u.re * v.re + u.im * v.im)
  have hq₀ : q 0 = z := by simp [q]
  have hf : DifferentiableAt ℝ (fun t => metric t u v) (q 0) :=
    ((metric_diff _).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have hg := hf.hasFDerivAt.comp_hasDerivAt 0 hq
  rw [hq₀] at hg
  have he : (fun t => metric t u v) ∘ q =
      fun t => 1 / (1 + ‖q t‖^2)^2 * (u.re * v.re + u.im * v.im) := by
    funext t
    exact metric_apply _ _ _
  rw [he] at hg
  rw [hg.unique hd]
  have hin : inner ℝ z w = z.re * w.re + z.im * w.im := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    change (conj z * w).re = _
    simp
  simp only [Pi.pow_apply,hq₀,hin]
  field_simp
  ring

theorem velocity_deriv (a z : ℂ) :
    HasDerivAt (velocity a) (conj a * (2*z)) z := by
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] using! (((hasDerivAt_id' z).pow 2).const_mul (conj a)).const_add a

theorem killing_local (a z u v : ℂ) :
    metricLieReal (fun t x y => metric t x y) (velocity a) z u v = 0 := by
  have he (b : ℂ) : lieBracket ℝ (velocity a) (fun _ => b) z = -(b*(conj a*(2*z))) := by
    unfold lieBracket
    rw [fderiv_fun_const,((velocity_deriv a z).hasFDerivAt.restrictScalars ℝ).fderiv]
    exact zero_sub _
  rw [metricLieReal,metric_deriv,he,he,metric_apply,metric_apply]
  simp only [velocity,fs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq z,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
  field_simp
  ring

theorem rotation_chart (a : ℂ) (i : Sphere) (x : Target) (s : Torus) (hs : targetBundle.f x = s)
    (hx : x.2 ∈ (chartAt ℂ i).source) :
    let v : ℂ × ℂ := (Bochner.realRepresentative x (rotation s a ⟨x,hs⟩)).val
    D ℂ ℂ (chartAt ℂ i) x.2 v.2 = velocity (parameter a i) (chartAt ℂ i x.2) := by
  subst s
  rw [← realVertical_eq]
  change D ℂ ℂ (chartAt ℂ i) x.2
    (verticalFrame x (rotation x.1 a ⟨x,rfl⟩)) = _
  rw [← rotor_eq]
  refine (root_chart i x.2 hx a (-conj a)).trans ?_
  induction i using OnePoint.rec with
  | coe w =>
    let z := affineChart x.2
    change a * 1 + -conj a * -(z^2) = velocity a z
    simp [velocity]
  | infty =>
    let z := inftyChart x.2
    change a * -(z^2) + -conj a * 1 = velocity (-conj a) z
    simp [velocity]
    ring

theorem metric_chart (i : Sphere) (x : Target) (hx : x.2 ∈ (chartAt ℂ i).source)
    (v w : verticalSpace ℂ ℂ targetBundle.f x) :
    targetFiberMetric.omegaRel.form x v (targetBundle.J x w) =
      metric (chartAt ℂ i x.2) (D ℂ ℂ (chartAt ℂ i) x.2 v.val.2)
        (D ℂ ℂ (chartAt ℂ i) x.2 w.val.2) := by
  let c := chartAt ℂ i
  let u : ℂ × ℂ := v.val
  let t : ℂ × ℂ := w.val
  let d := D ℂ ℂ c x.2
  change targetForm x ![u,I • t] = _
  rw [target_eval]
  have he := sphereFS_chart i x.2 hx
  have hr : MDifferentiableAt R₁ R₁ c x.2 :=
    ((contMDiffOn_chart (I := R₁) (x := i) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt C₁ C₁ c x.2 := (mdifferentiable_chart i).mdifferentiableAt hx
  have hi : d (I • t.2) = I • d t.2 := (Suspension.complex_iff _ hr).mp hc t.2
  refine (congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![u.2,I • t.2]) he.symm).trans ?_
  have h : (fun j => d (![u.2,I • t.2] j)) = ![d u.2,I • d t.2] := by
    funext j
    fin_cases j
    · rfl
    · exact hi
  change localFS (c x.2) (fun j => d (![u.2,I • t.2] j)) = metric (c x.2) (d u.2) (d t.2)
  rw [h,localFS_apply,metric_apply]
  change fs (c x.2) * ((d u.2).re * (I * d t.2).im - (d u.2).im * (I * d t.2).re) = _
  simp

theorem scalar_coord (i : Sphere) (p : ℂ → Target) (y : ℂ)
    (hp : ContMDiffAt R₁ R₂ ∞ p y) (hi : (p y).2 ∈ (chartAt ℂ i).source) :
    let f := fun z => chartAt ℂ i (p z).2
    ContDiffAt ℝ 2 f y ∧ ∀ a : ℂ, fderiv ℝ f y a =
      D ℂ ℂ (chartAt ℂ i) (p y).2 (D ℂ (ℂ × ℂ) p y a).2 := by
  have hs : ContMDiff R₂ R₁ ∞ (@Prod.snd Torus Sphere) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hc : ContMDiffAt R₁ R₁ ∞ (chartAt ℂ i) (p y).2 :=
    contMDiffOn_chart.contMDiffAt ((chartAt ℂ i).open_source.mem_nhds hi)
  have hg := (hs (p y)).comp y hp
  refine ⟨(contMDiffAt_iff_contDiffAt.mp (hc.comp y hg)).of_le (by simp),?_⟩
  intro a
  have he := mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,mfderiv_comp y ((hs (p y)).mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))] at he
  refine (DFunLike.congr_fun he a).trans ?_
  exact congrArg (D ℂ ℂ (chartAt ℂ i) (p y).2) (DFunLike.congr_fun
    (differential_snd (p y)) (D ℂ (ℂ × ℂ) p y a))

theorem killing (s : Torus) (Z : AdaptedCoordinates.FiberSections targetBundle s)
    (hZ : Z ∈ realForm.k s) : FiberKilling targetFiberMetric s Z := by
  obtain ⟨a,rfl⟩ := hZ
  intro p z W k h u v
  let i := (p z).2
  let f := fun y => chartAt ℂ i (p y).2
  let X := velocity (parameter a i)
  have hi : ∀ᶠ y in 𝓝 z, (p y).2 ∈ (chartAt ℂ i).source :=
    h.self_of_nhds.1.continuousAt.snd.eventually
      ((chartAt ℂ i).open_source.eventually_mem (mem_chart_source _ _))
  have hf : ContDiffAt ℝ 2 f z :=
    (scalar_coord i p z h.self_of_nhds.1 hi.self_of_nhds).1
  have hcx : DifferentiableAt ℝ X (f z) :=
    (velocity_deriv _ _).differentiableAt.restrictScalars ℝ
  have he : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (W y) = X (f y) ∧
      ∀ b c, k y b c = pulledMetric metric f y b c := by
    filter_upwards [h,hi] with y hy hcy
    obtain ⟨hp,hs,e,hd,_,hw,hk⟩ := hy
    have hr (b : ℂ) : fderiv ℝ f y b =
        D ℂ ℂ (chartAt ℂ i) (p y).2 (e b).val.2 := by
      rw [hd]
      exact (scalar_coord i p y hp hcy).2 b
    constructor
    · rw [hr,hw]
      exact rotation_chart a i (p y) s hs hcy
    · intro b c
      rw [hk,pulledMetric,hr,hr]
      exact metric_chart i (p y) hcy (e b) (e c)
  have hi' : Function.Injective (fderiv ℝ f z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨_,_,e,_,_,_,hk⟩ := h.self_of_nhds
    by_contra hn
    have h₀ := target_vertical_positive (p z) (e b).val (e b).property
      (fun h₁ => hn (e.injective (Subtype.ext (h₁.trans ((congrArg Subtype.val (e.map_zero))).symm))))
    have h₁ := he.self_of_nhds.2 b b
    rw [hk,pulledMetric,hb,map_zero] at h₁
    exact h₀.ne' h₁
  have d := hf.differentiableAt (by simp)
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have eq : (fun y => fderiv ℝ f y (W y)) =ᶠ[𝓝 z] X ∘ f := he.mono fun _ h => h.1
  have hW : DifferentiableAt ℝ W z :=
    reflected hd hi' ((hcx.comp z d).congr_of_eventuallyEq eq)
  have h₁ : metricLieReal k W z u v = metricLieReal (pulledMetric metric f) W z u v := by
    have hh : (fun y => k y u v) =ᶠ[𝓝 z] fun y => pulledMetric metric f y u v :=
      he.mono fun _ h => h.2 u v
    rw [metricLieReal,metricLieReal,hh.fderiv_eq,he.self_of_nhds.2,he.self_of_nhds.2]
  rw [← metricLieReal_eq,h₁,metricLieReal_pull metric f X W z (metric_diff _) hf hcx hW
    (he.mono fun _ h => h.1)]
  exact killing_local _ _ _ _

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
