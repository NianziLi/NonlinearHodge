import NonlinearBKNMorphism.Algebra.LieTheory.InvariantIntegralCurve
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Group

/-! Identity coordinates of a real Lie group. The bracket convention is
the differential of the adjoint action, as in the associated-bundle
argument of Li–Sheng, Definition 2.34. -/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter

structure Frame (K E : Type*) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : K → E
  pt : E → K
  read_one : read 1 = 0
  pt_zero : pt 0 = 1
  read_lim : Tendsto read (𝓝 1) (𝓝 0)
  pt_lim : Tendsto pt (𝓝 0) (𝓝 1)
  read_pt : ∀ᶠ x in 𝓝 0, read (pt x) = x
  pt_read : ∀ᶠ g in 𝓝 1, pt (read g) = g
  smooth_mul : ∀ᶠ p : E × E in 𝓝 (0,0),
    ContDiffAt ℝ ∞ (fun q : E × E => read (pt q.1 * pt q.2)) p
  smooth_inv : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (fun y => read (pt y)⁻¹) x

/-- Center the actual manifold chart at the identity. -/
def realFrame (E K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [ChartedSpace E K] [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K] : Frame K E := by
  let c := chartAt E (1 : K)
  let b := c 1
  let r : K → E := fun g => c g - b
  let p : E → K := fun x => c.symm (x+b)
  have hs : (1 : K) ∈ c.source := mem_chart_source E 1
  have ht : b ∈ c.target := c.map_source hs
  have r1 : r 1 = 0 := sub_self _
  have p0 : p 0 = 1 := by simp only [p,zero_add,b,c.left_inv hs]
  have ca : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := by
    apply contMDiffOn_chart
  have cb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := by
    apply contMDiffOn_chart_symm
  have ra : ∀ᶠ g in 𝓝 (1 : K), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r g := by
    filter_upwards [c.open_source.mem_nhds hs] with g hg
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : E => x-b) (c g) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    exact h.comp g (ca.contMDiffAt (c.open_source.mem_nhds hg))
  have tb : Tendsto (fun x : E => x+b) (𝓝 0) (𝓝 b) := by
    simpa only [zero_add] using (continuous_id.add continuous_const).tendsto (0 : E)
      (f := fun x => x+b)
  have pa : ∀ᶠ x in 𝓝 (0 : E), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p x := by
    filter_upwards [tb (c.open_target.mem_nhds ht)] with x hx
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : E => y+b) x :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    exact (cb.contMDiffAt (c.open_target.mem_nhds hx)).comp x h
  have tr : Tendsto r (𝓝 1) (𝓝 0) := by
    simpa only [r1] using ra.self_of_nhds.continuousAt.tendsto
  have tp : Tendsto p (𝓝 0) (𝓝 1) := by
    simpa only [p0] using pa.self_of_nhds.continuousAt.tendsto
  refine ⟨r,p,r1,p0,tr,tp,?_,?_,?_,?_⟩
  · filter_upwards [tb (c.open_target.mem_nhds ht)] with x hx
    simp only [r,p,c.right_inv hx,add_sub_cancel_right]
  · filter_upwards [c.open_source.mem_nhds hs] with g hg
    simp only [p,r,sub_add_cancel,c.left_inv hg]
  · have tf : Tendsto Prod.fst (𝓝 ((0,0) : E × E)) (𝓝 0) := continuous_fst.tendsto _
    have ts : Tendsto Prod.snd (𝓝 ((0,0) : E × E)) (𝓝 0) := continuous_snd.tendsto _
    have tm : Tendsto (fun q : E × E => p q.1 * p q.2) (𝓝 (0,0)) (𝓝 1) := by
      simpa only [Function.comp_def,one_mul] using (tp.comp tf).mul (tp.comp ts)
    filter_upwards [tf.eventually pa,ts.eventually pa,tm.eventually ra] with q h1 h2 h3
    have d1 : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.fst q :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have d2 : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.snd q :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp q ((h1.comp q d1).mul (h2.comp q d2)))
  · have ti : Tendsto (fun x => (p x)⁻¹) (𝓝 0) (𝓝 1) := by
      simpa only [inv_one] using tp.inv
    filter_upwards [pa,ti.eventually ra] with x h1 h2
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp x h1.inv)

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma chain {f : E → V} {g : V → W} {A : E →L[ℝ] V} {B : V →L[ℝ] W}
    {x : E} {y : V} (hg : HasFDerivAt g B y) (hf : HasFDerivAt f A x) (h : f x = y) :
    HasFDerivAt (fun z => g (f z)) (B.comp A) x := by
  subst y
  exact hg.comp x hf

lemma smoothChain {f : E → V} {g : V → W} {x : E} {y : V}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f x) (h : f x = y) :
    ContDiffAt ℝ ∞ (fun z => g (f z)) x := by
  subst y
  simpa only [Function.comp_def] using hg.comp x hf

lemma partialSmooth (f : E × E → E)
    (hf : ∀ᶠ p in 𝓝 ((0,0) : E × E), ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun y => f (x,y)) 0) 0 ∧
    ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt (fun y => f (x,y))
      (fderiv ℝ (fun y => f (x,y)) 0) 0 := by
  let j := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  have ht : Tendsto (fun x : E => (x,(0 : E))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have d : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt (fun y => f (x,y))
      ((fderiv ℝ f (x,0)).comp j) 0 := by
    filter_upwards [ht.eventually hf] with x hx
    have h0 : HasFDerivAt (fun _ : E => x) (0 : E →L[ℝ] E) 0 := hasFDerivAt_const ..
    have h1 : HasFDerivAt (fun y : E => (x,y)) j 0 := h0.prodMk (hasFDerivAt_id _)
    exact (hx.differentiableAt (by simp)).hasFDerivAt.comp 0 h1
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (0,0) :=
    hf.self_of_nhds.fderiv_right (by simp)
  have hi : ContDiffAt ℝ ∞ (fun x : E => (x,(0 : E))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hj : ContDiffAt ℝ ∞ (fun _ : E => j) 0 := contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun x : E => (fderiv ℝ f (x,0)).comp j) 0 :=
    (smoothChain hd hi rfl).clm_comp hj
  exact ⟨hs.congr_of_eventuallyEq (d.mono fun _ h => h.fderiv),
    d.mono fun _ h => h.differentiableAt.hasFDerivAt⟩

lemma inverseAtZero [FiniteDimensional ℝ E] {f : E → E}
    (h0 : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ g : E → E, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ x in 𝓝 0, g (f x) = x) ∧ (∀ᶠ y in 𝓝 0, f (g y) = y) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := ContinuousLinearEquiv.refl ℝ E
  have h : HasStrictFDerivAt f (e : E →L[ℝ] E) 0 :=
    hf.hasStrictFDerivAt hd (by simp)
  let H := h.toOpenPartialHomeomorph f
  have hs : (0 : E) ∈ H.source := h.mem_toOpenPartialHomeomorph_source
  have ht : (0 : E) ∈ H.target := by
    have hm : f 0 ∈ H.target := H.map_source hs
    rwa [h0] at hm
  have hl : H.symm (f 0) = 0 := H.left_inv hs
  have hc : ContDiffAt ℝ ∞ H.symm (f 0) := by
    exact hf.to_localInverse (f' := e) hd (by simp)
  rw [h0] at hl hc
  refine ⟨H.symm,hl,hc,?_,?_⟩
  · filter_upwards [H.open_source.mem_nhds hs] with x hx
    exact H.left_inv hx
  · filter_upwards [H.open_target.mem_nhds ht] with y hy
    exact H.right_inv hy

lemma splitLinear [FiniteDimensional ℝ W] (j : V →L[ℝ] W) (hj : Function.Injective j) :
    ∃ p : W →L[ℝ] V, ∀ x, p (j x) = x := by
  have hk : LinearMap.ker j.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hj
  obtain ⟨p,hp⟩ := j.toLinearMap.exists_leftInverse_of_injective hk
  refine ⟨p.toContinuousLinearMap,fun x => ?_⟩
  first | exact DFunLike.congr_fun hp x | exact hp x

namespace Frame

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (C : Frame K E)

def mulC (p : E × E) := C.read (C.pt p.1 * C.pt p.2)
def ratio (p : E × E) := C.read (C.pt p.1 * (C.pt p.2)⁻¹)
def action (g : K) (x : E) := C.read (g * C.pt x * g⁻¹)
def conjugation (p : E × E) := C.action (C.pt p.1) p.2
def Ad (g : K) := fderiv ℝ (C.action g) 0
def ad := fderiv ℝ (fun x => C.Ad (C.pt x)) 0

/-- The center in tangent coordinates, with bracket obtained from Ad. -/
def center : Submodule ℝ E := LinearMap.ker C.ad.toLinearMap

theorem mem_center (v : E) : v ∈ C.center ↔ ∀ w, C.ad v w = 0 := by
  change C.ad v = 0 ↔ _
  constructor
  · intro h w; rw [h]; rfl
  · intro h; exact ContinuousLinearMap.ext h

def Regular (f : V → K) : Prop := Tendsto f (𝓝 0) (𝓝 1) ∧
  ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (fun y => C.read (f y)) x

lemma regPt (q : V → E) (h0 : q 0 = 0) (hq : ContDiff ℝ ∞ q) :
    C.Regular (fun x => C.pt (q x)) := by
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h0] using hq.continuous.tendsto 0
  refine ⟨C.pt_lim.comp ht,?_⟩
  filter_upwards [near (ht.eventually C.read_pt)] with x hx
  exact hq.contDiffAt.congr_of_eventuallyEq hx

lemma regMul {f g : V → K} (hf : C.Regular f) (hg : C.Regular g) :
    C.Regular (fun x => f x * g x) := by
  have ht := (C.read_lim.comp hf.1).prodMk_nhds (C.read_lim.comp hg.1)
  have e : (fun x => C.read (f x * g x)) =ᶠ[𝓝 0]
      (fun x => C.mulC (C.read (f x),C.read (g x))) := by
    filter_upwards [hf.1.eventually C.pt_read,hg.1.eventually C.pt_read] with x hx hy
    simp only [mulC,hx,hy]
  refine ⟨by simpa only [one_mul] using hf.1.mul hg.1,?_⟩
  filter_upwards [hf.2,hg.2,ht.eventually C.smooth_mul,near e] with x hx hy hm he
  have hm' : ContDiffAt ℝ ∞ C.mulC (C.read (f x),C.read (g x)) := hm
  have hc : ContDiffAt ℝ ∞ (fun y => C.mulC (C.read (f y),C.read (g y))) x :=
    smoothChain hm' (hx.prodMk hy) rfl
  exact hc.congr_of_eventuallyEq he

lemma regInv {f : V → K} (hf : C.Regular f) : C.Regular (fun x => (f x)⁻¹) := by
  have e : (fun x => C.read (f x)⁻¹) =ᶠ[𝓝 0]
      (fun x => C.read (C.pt (C.read (f x)))⁻¹) := by
    filter_upwards [hf.1.eventually C.pt_read] with x hx
    rw [hx]
  refine ⟨by simpa only [inv_one] using hf.1.inv,?_⟩
  filter_upwards [hf.2,(C.read_lim.comp hf.1).eventually C.smooth_inv,near e] with x hx hi he
  exact (hi.comp x hx).congr_of_eventuallyEq he

lemma ratio_smooth : ∀ᶠ p in 𝓝 ((0,0) : E × E), ContDiffAt ℝ ∞ C.ratio p := by
  have h1 := C.regPt (fun p : E × E => p.1) rfl contDiff_fst
  have h2 := C.regPt (fun p : E × E => p.2) rfl contDiff_snd
  exact (C.regMul h1 (C.regInv h2)).2

lemma conjugation_smooth : ∀ᶠ p in 𝓝 ((0,0) : E × E),
    ContDiffAt ℝ ∞ C.conjugation p := by
  have h1 := C.regPt (fun p : E × E => p.1) rfl contDiff_fst
  have h2 := C.regPt (fun p : E × E => p.2) rfl contDiff_snd
  exact (C.regMul (C.regMul h1 h2) (C.regInv h1)).2

lemma ad_smooth : ContDiffAt ℝ ∞ (fun x => C.Ad (C.pt x)) 0 :=
  (partialSmooth C.conjugation C.conjugation_smooth).1

lemma action_near : ∀ᶠ g in 𝓝 (1 : K), HasFDerivAt (C.action g) (C.Ad g) 0 := by
  have h := (partialSmooth C.conjugation C.conjugation_smooth).2
  filter_upwards [C.read_lim.eventually h,C.pt_read] with g hg he
  change HasFDerivAt (C.action (C.pt (C.read g))) (C.Ad (C.pt (C.read g))) 0 at hg
  rwa [he] at hg

lemma Ad_mul {g h : K} (hg : HasFDerivAt (C.action g) (C.Ad g) 0)
    (hh : HasFDerivAt (C.action h) (C.Ad h) 0) :
    C.Ad (g*h) = (C.Ad g).comp (C.Ad h) := by
  have h0 : C.action h 0 = 0 := by simp only [action,C.pt_zero,mul_one,mul_inv_cancel,C.read_one]
  have ht : Tendsto (fun x => h * C.pt x * h⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [mul_one,mul_inv_cancel] using
      ((tendsto_const_nhds (x := h)).mul C.pt_lim).mul_const h⁻¹
  have e : C.action (g*h) =ᶠ[𝓝 0] (fun x => C.action g (C.action h x)) := by
    filter_upwards [ht.eventually C.pt_read] with x hx
    simp only [action,hx]
    simp only [mul_inv_rev,mul_assoc]
  exact ((chain hg hh h0).congr_of_eventuallyEq e).fderiv

lemma Ad_center {g : K} (hg : g ∈ Subgroup.center K) : C.Ad g = ContinuousLinearMap.id ℝ E := by
  have e : C.action g =ᶠ[𝓝 0] id := by
    filter_upwards [C.read_pt] with x hx
    change C.read (g * C.pt x * g⁻¹) = x
    rw [← Subgroup.mem_center_iff.mp hg (C.pt x),mul_inv_cancel_right,hx]
  exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq e).fderiv

lemma ad_curve {f : ℝ → K} {v : E} (h0 : f 0 = 1)
    (ht : Tendsto f (𝓝 0) (𝓝 1)) (hd : HasDerivAt (fun s => C.read (f s)) v 0) :
    HasDerivAt (fun s => C.Ad (f s)) (C.ad v) 0 := by
  have d := along (C.ad_smooth.differentiableAt (by simp)).hasFDerivAt hd
    (by rw [h0,C.read_one])
  apply d.congr_of_eventuallyEq
  filter_upwards [ht.eventually C.pt_read] with t ht'
  rw [ht']

end Frame
end ComplexFiberBundle.Algebra.LieGroups.RealCenter
end
