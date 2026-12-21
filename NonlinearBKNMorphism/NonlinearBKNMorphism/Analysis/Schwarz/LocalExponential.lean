import NonlinearBKNMorphism.Analysis.HarmonicMaps.GeodesicVariationComparison
import NonlinearBKNMorphism.Analysis.ODE.SmoothLocalFlowInRealCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import NonlinearBKNMorphism.Analysis.Schwarz.WeakGradientDistance

/-!
# A local geodesic chart with a sharp radial energy inequality

The geodesic spray is used only on an open time interval around zero.
The first variation on this interval gives Gauss' identity, without a
curvature bound or any global continuation of geodesics.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz.LocalExponential

open Set Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {p : E}

structure ChartMetric (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ G x
  symm : ∀ x ∈ U, ∀ u v, G x u v = G x v u
  pos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < G x v v

namespace ChartMetric

variable (h : ChartMetric G U) {x : E}

include h in
theorem injective (hx : x ∈ U) : Function.Injective (G x) := by
  intro u v he
  by_contra hne
  have hz := h.pos x hx (u-v) (sub_ne_zero.mpr hne)
  rw [map_sub (G x), he, sub_self, _root_.zero_apply] at hz
  exact hz.false

include h in
theorem nonneg (hx : x ∈ U) (v : E) : 0 ≤ G x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (h.pos x hx v hv).le

include h in
theorem schwarz (hx : x ∈ U) (v w : E) : (G x w v)^2 ≤ G x v v * G x w w := by
  by_cases hv : v = 0
  · simp [hv]
  have hl := h.nonneg hx (G x v v • w - G x w v • v)
  simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply,
    smul_eq_mul, h.symm x hx v w] at hl
  apply le_of_mul_le_mul_left _ (h.pos x hx v hv)
  linarith only [hl]

variable [FiniteDimensional ℝ E]
include h

theorem koszul (hx : x ∈ U) : IsMetricChristoffelAt G (metricChristoffel G) x :=
  isMetricChristoffelAt_metricChristoffel (metricMap_isInvertible (h.injective hx))

theorem torsion (hx : x ∈ U) (u v : E) :
    metricChristoffel G x u v = metricChristoffel G x v u := by
  have et : (fun y => G y u v) =ᶠ[𝓝 x] fun y => G y v u := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.symm y hy u v
  have hd := ((h.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have h₂ := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const u x)
  apply h.injective hx
  ext w
  have he : fderiv ℝ G x w u v = fderiv ℝ G x w v u := by
    simpa using congrArg (fun A : E →L[ℝ] ℝ => A w) (h₁.unique (h₂.congr_of_eventuallyEq et))
  rw [h.koszul hx u v w, h.koszul hx v u w, he, add_comm]

end ChartMetric

/-- Smooth geodesic segments starting at p with velocities in D.
The time interval and the velocity neighborhood are both open. -/
structure LocalFlow (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (p : E) where
  ε : ℝ
  D : Set E
  x : ℝ × E → E
  u : ℝ × E → E
  positive : 0 < ε
  openD : IsOpen D
  origin : (0 : E) ∈ D
  start : ∀ v ∈ D, x (0,v) = p
  velocity : ∀ v ∈ D, u (0,v) = v
  stationary : ∀ t ∈ Ioo (-ε) ε, x (t,0) = p ∧ u (t,0) = 0
  target : ∀ t ∈ Ioo (-ε) ε, ∀ v ∈ D, x (t,v) ∈ U
  smooth : ∀ t ∈ Ioo (-ε) ε, ∀ v ∈ D, ContDiffAt ℝ ∞ x (t,v) ∧ ContDiffAt ℝ ∞ u (t,v)
  tangent : ∀ t ∈ Ioo (-ε) ε, ∀ v ∈ D, HasDerivAt (fun r => x (r,v)) (u (t,v)) t
  accel : ∀ t ∈ Ioo (-ε) ε, ∀ v ∈ D, HasDerivAt (fun r => u (r,v))
    (-(metricChristoffel G (x (t,v)) (u (t,v)) (u (t,v)))) t

theorem exists_flow [FiniteDimensional ℝ E] (h : ChartMetric G U) (hp : p ∈ U) :
    Nonempty (LocalFlow G U p) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Z := U ×ˢ (univ : Set E)
  let X := sprayInChart (metricChristoffel G)
  have hX : ContDiffOn ℝ ∞ X Z := by
    intro y hy
    exact (contDiffAt_sprayInChart
      (contDiffAt_metricChristoffel (h.smooth y.1 hy.1)
        (metricMap_isInvertible (h.injective hy.1)))).contDiffWithinAt
  have hz : (p,(0 : E)) ∈ Z := ⟨hp,trivial⟩
  obtain ⟨ε,A,ψ,hε,hA,ha,_,hh,hd,hs⟩ :=
    ComplexFiberBundle.Geometry.HodgeVariation.exists_smooth_autonomous_local_flow Z
      (h.isOpen.prod isOpen_univ) X hX (p,0) hz
  let D := (fun v => (p,v)) ⁻¹' A
  let F := fun w : ℝ × E => ψ (w.1,p,w.2)
  refine ⟨⟨ε,D,fun w => (F w).1,fun w => (F w).2,hε,
    hA.preimage (continuous_const.prodMk continuous_id),ha,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun v hv => congrArg Prod.fst (hs (p,v) hv).1
  · exact fun v hv => congrArg Prod.snd (hs (p,v) hv).1
  · intro t ht
    have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
    have hc := (hs (p,0) ha).2.2 _ isOpen_Ioo ordConnected_Ioo h₀
      (fun _ => (p,0)) contDiffOn_const (fun _ _ => hz) rfl
      (fun r _ => by simpa [X,sprayInChart] using! (hasDerivAt_const r (p,(0:E))))
    have he : F (t,0) = (p,0) := (hc ⟨ht,ht⟩).symm
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · exact fun t ht v hv => (hh (show (t,p,v) ∈ Ioo (-ε) ε ×ˢ A from ⟨ht,hv⟩)).1
  · intro t ht v hv
    have hF : ContDiffAt ℝ ∞ F (t,v) :=
      (hd.contDiffAt ((isOpen_Ioo.prod hA).mem_nhds
        (show (t,p,v) ∈ Ioo (-ε) ε ×ˢ A from ⟨ht,hv⟩))).comp (f := fun w : ℝ × E => (w.1,p,w.2)) (t,v)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact ⟨hF.fst,hF.snd⟩
  · exact fun t ht v hv => ((hs (p,v) hv).2.1 t ht).fst
  · exact fun t ht v hv => ((hs (p,v) hv).2.1 t ht).snd

namespace LocalFlow
variable (f : LocalFlow G U p) {v : E} {t : ℝ}

abbrev times := Ioo (-f.ε) f.ε

theorem zero_time : 0 ∈ f.times := ⟨neg_lt_zero.mpr f.positive,f.positive⟩

def point (t : ℝ) (v : E) : E := f.x (t,v)
def speed (t : ℝ) (v : E) : E := f.u (t,v)

theorem point_smooth (ht : t ∈ f.times) (hv : v ∈ f.D) :
    ContDiffAt ℝ ∞ (f.point t) v :=
  (f.smooth t ht v hv).1.comp (f := fun w => (t,w)) v (contDiffAt_const.prodMk contDiffAt_id)

theorem speed_smooth (ht : t ∈ f.times) (hv : v ∈ f.D) :
    ContDiffAt ℝ ∞ (f.speed t) v :=
  (f.smooth t ht v hv).2.comp (f := fun w => (t,w)) v (contDiffAt_const.prodMk contDiffAt_id)

theorem speed_eq [FiniteDimensional ℝ E] (h : ChartMetric G U) (ht : t ∈ f.times) (hv : v ∈ f.D) :
    G (f.point t v) (f.speed t v) (f.speed t v) = G p v v := by
  let H := fun r : ℝ => G (f.x (r,v)) (f.u (r,v)) (f.u (r,v))
  have hd (r : ℝ) (hr : r ∈ f.times) : HasDerivAt H 0 r := by
    have hx := f.target r hr v hv
    have h' := hasDerivAt_metricSquare (x := fun s => f.x (s,v))
      (V := fun s => f.u (s,v)) (h.symm _ hx) ((h.smooth _ hx).differentiableAt (by simp))
      (h.koszul hx) (f.tangent r hr v hv) (f.accel r hr v hv)
    simpa only [neg_add_cancel, map_zero, _root_.zero_apply, mul_zero] using h'
  have he : H t = H 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ht f.zero_time
  change H t = _
  rw [he, show H 0 = G p v v by simp [H,f.start v hv,f.velocity v hv]]

private def surface (v w : E) (z : Plane) := f.x (z.2,v + z.1 • w)
private def field (v w : E) (z : Plane) := f.u (z.2,v + z.1 • w)

private theorem surface_smooth (ht : t ∈ f.times) (hv : v ∈ f.D) (w : E) :
    ContDiffAt ℝ ∞ (f.surface v w) (0,t) ∧ ContDiffAt ℝ ∞ (f.field v w) (0,t) := by
  let k := fun z : Plane => (z.2,v + z.1 • w)
  have H : ContDiffAt ℝ ∞ k (0,t) := by unfold k; fun_prop
  have hm : k (0,t) = (t,v) := by simp [k]
  have hd := f.smooth t ht v hv
  rw [← hm] at hd
  exact ⟨hd.1.comp _ H, hd.2.comp _ H⟩

private theorem dt_eq (ht : t ∈ f.times) (hv : v ∈ f.D) (w : E) :
    dt (f.surface v w) =ᶠ[𝓝 (0,t)] f.field v w := by
  let k := fun z : Plane => (z.2,v + z.1 • w)
  have H : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hm : k (0,t) ∈ f.times ×ˢ f.D := by simpa [k] using And.intro ht hv
  filter_upwards [H.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_Ioo.prod f.openD).mem_nhds hm)] with z hz
  have hd : ContDiffAt ℝ ∞ (f.surface v w) z :=
    (f.smooth z.2 hz.1 _ hz.2).1.comp (f := k) z H.contDiffAt
  exact (along_t (hd.differentiableAt (by simp))).unique (f.tangent z.2 hz.1 _ hz.2)

private theorem ds_eq (ht : t ∈ f.times) (hv : v ∈ f.D) (w : E) :
    ds (f.surface v w) (0,t) = fderiv ℝ (f.point t) v w := by
  let k := fun r : ℝ => v + r • w
  have he : k 0 = v := by simp [k]
  have hk : HasDerivAt k w 0 := by
    simpa [k] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hd : DifferentiableAt ℝ (f.point t) (k 0) := by
    rw [he]
    exact (f.point_smooth ht hv).differentiableAt (by simp)
  have h' := hd.hasFDerivAt.comp_hasDerivAt 0 hk
  rw [he] at h'
  exact (along_s ((f.surface_smooth ht hv w).1.differentiableAt (by simp))).unique h'

variable [FiniteDimensional ℝ E] (h : ChartMetric G U)

include h in
private theorem momentum (ht : t ∈ f.times) (hv : v ∈ f.D) (w : E) :
    HasDerivAt (fun r => G (f.point r v) (ds (f.surface v w) (0,r)) (f.speed r v))
      (G p w v) t := by
  let X := f.surface v w
  let V := f.field v w
  let J := ds X (0,t)
  let W := ds V (0,t)
  let x := f.point t v
  let u := f.speed t v
  let Γ := metricChristoffel G
  have hx : x ∈ U := f.target t ht v hv
  have hp : p ∈ U := f.start v hv ▸ f.target 0 f.zero_time v hv
  have hs := f.surface_smooth ht hv w
  have hX : ContDiffAt ℝ ∞ X (0,t) := hs.1
  have hV : ContDiffAt ℝ ∞ V (0,t) := hs.2
  have h₁ : HasDerivAt (fun s => X (s,t)) J 0 :=
    along_s (hX.differentiableAt (by simp))
  have h₂ : HasDerivAt (fun s => V (s,t)) W 0 :=
    along_s (hV.differentiableAt (by simp))
  have ex : X (0,t) = x := by simp [X,surface,x,point]
  have ev : V (0,t) = u := by simp [V,field,u,speed]
  have e : G x (W + Γ x J u) u = G p w v := by
    have hd := hasDerivAt_metricSquare (G := G) (Γ := Γ)
      (x := fun s => X (s,t)) (V := fun s => V (s,t))
      (h.symm _ (ex.symm ▸ hx))
      ((h.smooth _ (ex.symm ▸ hx)).differentiableAt (by simp))
      (h.koszul (ex.symm ▸ hx)) h₁ h₂
    rw [ex,ev] at hd
    let k := fun s : ℝ => v + s • w
    have hk : HasDerivAt k w 0 := by
      simpa [k] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
    have hk₀ : k 0 = v := by simp [k]
    have hd₀ := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := fun _ => p) (V := k)
      (h.symm p hp) ((h.smooth p hp).differentiableAt (by simp)) (h.koszul hp)
      (hasDerivAt_const (0:ℝ) p) hk
    simp only [hk₀, map_zero, _root_.zero_apply, add_zero] at hd₀
    have he : (fun s => G (X (s,t)) (V (s,t)) (V (s,t))) =ᶠ[𝓝 0]
        fun s => G p (k s) (k s) := by
      filter_upwards [hk.continuousAt.preimage_mem_nhds
        (f.openD.mem_nhds (hk₀.symm ▸ hv))] with s h'
      exact f.speed_eq h ht h'
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (hd.unique (hd₀.congr_of_eventuallyEq he))
  have hj : HasDerivAt (fun r => ds X (0,r)) (W + Γ x J u - Γ x u J) t := by
    have he : dt X =ᶠ[𝓝 (0,t)] V := f.dt_eq ht hv w
    have hw : W = ds (dt X) (0,t) := by
      unfold W ds partialD
      rw [he.fderiv_eq]
    rw [show Γ x J u = Γ x u J from h.torsion hx J u, add_sub_cancel_right, hw,
      show ds (dt X) (0,t) = dt (ds X) (0,t) from mixed hX S T]
    exact along_t ((smooth_partial hX S).differentiableAt (by simp))
  have hu : HasDerivAt (fun r => f.u (r,v)) (0 - Γ x u u) t := by
    rw [zero_sub]
    exact f.accel t ht v hv
  have hm : ∀ᶠ r in 𝓝 t, ∀ y z, G (f.x (r,v)) y z = G (f.x (r,v)) z y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using h.symm _ (f.target r hr v hv)
  have hd := hasDerivAt_metricPair (G := G) (Γ := Γ)
    (x := fun r => f.x (r,v)) (V := fun r => ds X (0,r)) (W := fun r => f.u (r,v))
    (a := W + Γ x J u) (b := 0) hm ((h.smooth x hx).differentiableAt (by simp))
    (h.koszul hx) (f.tangent t ht v hv) hj hu
  rw [map_zero,add_zero] at hd
  rw [← e]
  exact hd

include h in
/-- First variation of the energy in the initial velocity. -/
theorem gauss (ht : t ∈ f.times) (hv : v ∈ f.D) (w : E) :
    G (f.point t v) (fderiv ℝ (f.point t) v w) (f.speed t v) = t * G p w v := by
  let H := fun r => G (f.point r v) (ds (f.surface v w) (0,r)) (f.speed r v) - r * G p w v
  have hd (r : ℝ) (hr : r ∈ f.times) : HasDerivAt H 0 r := by
    have h' := (f.momentum h hr hv w).sub ((hasDerivAt_id' r).mul_const (G p w v))
    rwa [one_mul,sub_self] at h'
  have he : H t = H 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ht f.zero_time
  have hc : f.point 0 =ᶠ[𝓝 v] fun _ => p := by
    filter_upwards [f.openD.mem_nhds hv] with a ha using f.start _ ha
  unfold H at he
  rw [f.ds_eq ht hv w, f.ds_eq f.zero_time hv w, hc.fderiv_eq] at he
  simpa using sub_eq_zero.mp (show _ = (0:ℝ) by simpa using he)

include h in
/-- Differentiating Gauss' identity at the stationary ray shows
nonsingularity of the endpoint map for every nonzero short time. -/
theorem invertible (ht : t ∈ f.times) (ht0 : t ≠ 0) :
    (fderiv ℝ (f.point t) 0).IsInvertible := by
  let A := fderiv ℝ (f.point t) 0
  have hx := f.point_smooth ht f.origin
  have hp : p ∈ U := f.start 0 f.origin ▸ f.target 0 f.zero_time 0 f.origin
  have hi : Function.Injective A := by
    suffices hk : ∀ w, A w = 0 → w = 0 by
      intro u v he
      exact sub_eq_zero.mp (hk (u-v) (by rw [map_sub,he,sub_self]))
    intro w hw
    let B := fun v => G (f.point t v) (fderiv ℝ (f.point t) v w)
    have hG : DifferentiableAt ℝ G (f.point t 0) :=
      (h.smooth _ (f.target t ht 0 f.origin)).differentiableAt (by simp)
    have h₁ : DifferentiableAt ℝ (G ∘ f.point t) 0 :=
      hG.comp 0 (hx.differentiableAt (by simp))
    have h₂ : DifferentiableAt ℝ (fun v => fderiv ℝ (f.point t) v w) 0 :=
      ((hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const w)
    have hB : DifferentiableAt ℝ B 0 := h₁.clm_apply h₂
    have hu := (f.speed_smooth ht f.origin).differentiableAt (by simp)
    have hb : B 0 = 0 := by
      change G _ (A w) = _
      rw [hw,map_zero]
    have hv : f.speed t 0 = 0 := (f.stationary t ht).2
    let L := t • G p w
    have he : (fun v => B v (f.speed t v)) =ᶠ[𝓝 0] ⇑L := by
      filter_upwards [f.openD.mem_nhds f.origin] with v hv' using f.gauss h ht hv' w
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hB hu, L.fderiv, hb, hv] at hd
    have hz : (0 : ℝ) = t * G p w w := by
      have hh := DFunLike.congr_fun hd w
      simpa [L] using hh
    by_contra hne
    exact (h.pos p hp w hne).ne' ((mul_eq_zero.mp hz.symm).resolve_left ht0)
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

include h in
private theorem local_inverse (ht : t ∈ f.times) (ht0 : t ≠ 0) :
    ∃ L : E → E, L p = 0 ∧ ∀ᶠ x in 𝓝 p,
      L x ∈ f.D ∧ ContDiffAt ℝ ∞ L x ∧ f.point t (L x) = x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hi := f.invertible h ht ht0
  obtain ⟨A,hA⟩ := hi
  have hx := f.point_smooth ht f.origin
  have hd : HasFDerivAt (f.point t) (A : E →L[ℝ] E) 0 := by
    rw [hA]
    exact (hx.differentiableAt (by simp)).hasFDerivAt
  let e := hx.toOpenPartialHomeomorph _ hd (by simp)
  have he : (0:E) ∈ e.source := hx.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hp : e 0 = p := (f.stationary t ht).1
  have hl : e.symm p = 0 := hp ▸ e.left_inv he
  have hpt : p ∈ e.target := hp ▸ e.map_source he
  have hc : Tendsto e.symm (𝓝 p) (𝓝 0) := hl ▸ (e.continuousAt_symm hpt).tendsto
  have hh := (hx.fderiv_right (m := ∞) (by simp)).continuousAt.eventually (f.invertible h ht ht0).eventually_nhds
  refine ⟨e.symm,hl,?_⟩
  filter_upwards [hc.eventually hh, hc (f.openD.mem_nhds f.origin),
      e.open_target.mem_nhds hpt] with x h' hx' ht'
  obtain ⟨B,hB⟩ := h'
  have hq := f.point_smooth ht hx'
  have hB' : HasFDerivAt (f.point t) (B : E →L[ℝ] E) (e.symm x) := by
    rw [hB]
    exact (hq.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hx',e.contDiffAt_symm ht' hB' hq,e.right_inv ht'⟩

include h in
private theorem ray (ht : t ∈ f.times) (ht0 : 0 < t) (hv : v ∈ f.D) :
    ∃ c : ℝ → E, c 0 = p ∧ c 1 = f.point t v ∧
      ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ c s ∧ c s ∈ U ∧
        G (c s) (deriv c s) (deriv c s) = t^2 * G p v v := by
  let c := fun s : ℝ => f.x (s*t,v)
  refine ⟨c,by simpa [c] using f.start v hv,by simp [c,point],?_⟩
  intro s hs
  have hr : s*t ∈ f.times :=
    ⟨lt_of_lt_of_le f.zero_time.1 (mul_nonneg hs.1 ht0.le),
     lt_of_le_of_lt (mul_le_of_le_one_left ht0.le hs.2) ht.2⟩
  have hd : HasDerivAt c (t • f.u (s*t,v)) s := by
    have h' : HasDerivAt (fun r => r*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
    exact (f.tangent _ hr v hv).scomp s h'
  have hc : ContDiffAt ℝ ∞ c s :=
    (f.smooth _ hr v hv).1.comp (f := fun r => (r*t,v)) s
      ((contDiffAt_id.mul contDiffAt_const).prodMk contDiffAt_const)
  refine ⟨hc,f.target _ hr v hv,?_⟩
  rw [hd.deriv]
  change G (f.point (s*t) v) (t • f.speed (s*t) v) (t • f.speed (s*t) v) = _
  rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, f.speed_eq h hr hv]
  ring

include h in
private theorem gradient (ht : t ∈ f.times) {L : E → E} {x : E}
    (hL : ContDiffAt ℝ ∞ L x) (hv : L x ∈ f.D)
    (he : f.point t ∘ L =ᶠ[𝓝 x] id) (w : E) :
    (fderiv ℝ (fun y => t^2 * G p (L y) (L y)) x w)^2 ≤
      4 * (t^2 * G p (L x) (L x)) * G x w w := by
  have hl := hL.differentiableAt (by simp)
  have hp : p ∈ U := f.start 0 f.origin ▸ f.target 0 f.zero_time 0 f.origin
  have hx : f.point t (L x) = x := he.self_of_nhds
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((f.point_smooth ht hv).differentiableAt (by simp)) hl, fderiv_id] at hd
  have ha := f.gauss h ht hv (fderiv ℝ L x w)
  have hd' := DFunLike.congr_fun hd w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hd'
  rw [hd', hx] at ha
  have hb := f.speed_eq h ht hv
  rw [hx] at hb
  have hq : fderiv ℝ (fun y => t^2 * G p (L y) (L y)) x w =
      2 * t * G x w (f.speed t (L x)) := by
    change fderiv ℝ (fun y => t^2 * ((G p ∘ L) y) (L y)) x w = _
    rw [fderiv_const_mul (((G p).differentiableAt.comp x hl).clm_apply hl),
      fderiv_clm_apply ((G p).differentiableAt.comp x hl) hl,
      fderiv_comp _ (G p).differentiableAt hl, (G p).fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, smul_eq_mul, ha, h.symm p hp (L x) (fderiv ℝ L x w)]
    ring
  have hu : x ∈ U := hx ▸ f.target _ ht _ hv
  have hs := h.schwarz hu (f.speed t (L x)) w
  rw [hb] at hs
  rw [hq,mul_pow]
  convert mul_le_mul_of_nonneg_left hs (sq_nonneg (2*t)) using 1
  ring

end LocalFlow

/-- A smooth local energy and a realizing ray to each point of its
domain. The estimate also holds at the center where the energy is zero. -/
theorem local_energy [FiniteDimensional ℝ E] (h : ChartMetric G U) (hp : p ∈ U) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ F : E → ℝ, F p = 0 ∧
      ∀ x ∈ V, ContDiffAt ℝ ∞ F x ∧ 0 ≤ F x ∧
        (∀ w, (fderiv ℝ F x w)^2 ≤ 4 * F x * G x w w) ∧
        ∃ c : ℝ → E, c 0 = p ∧ c 1 = x ∧ ∀ s ∈ Icc (0:ℝ) 1,
          ContDiffAt ℝ ∞ c s ∧ c s ∈ U ∧ G (c s) (deriv c s) (deriv c s) = F x := by
  obtain ⟨f⟩ := exists_flow h hp
  let t := f.ε / 2
  have ht : 0 < t := half_pos f.positive
  have ht' : t ∈ f.times := ⟨f.zero_time.1.trans ht,half_lt_self f.positive⟩
  obtain ⟨L,hl,he⟩ := f.local_inverse h ht' ht.ne'
  obtain ⟨V,hV,ho,hp'⟩ := mem_nhds_iff.mp he
  let F := fun x => t^2 * G p (L x) (L x)
  have hr (x : E) (hx : x ∈ V) : f.point t (L x) = x := (hV hx).2.2
  refine ⟨V,ho,hp',fun x hx => ?_,F,by simp [F,hl],?_⟩
  · exact hr x hx ▸ f.target t ht' _ (hV hx).1
  intro x hx
  obtain ⟨hv,hL,_⟩ := hV hx
  have hi : f.point t ∘ L =ᶠ[𝓝 x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy using hr y hy
  refine ⟨contDiffAt_const.mul (((G p).contDiff.contDiffAt.comp x hL).clm_apply hL),
    mul_nonneg (sq_nonneg _) (h.nonneg hp _), f.gradient h ht' hL hv hi, ?_⟩
  obtain ⟨c,hc,hd,hs⟩ := f.ray h ht' ht hv
  exact ⟨c,hc,hd.trans (hr x hx),hs⟩

theorem in_chart [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r)) (a : M) :
    ChartMetric (metricInChart g a) (chartAt E a).target := by
  let e := chartAt E a
  refine ⟨e.open_target,?_,?_,?_⟩
  · intro x hx
    have h := hg a (e.symm x) (e.map_target hx)
    rw [show chartAt E a (e.symm x) = x from e.right_inv hx] at h
    exact h
  · intro x hx u v
    exact hsymm _ _ _
  · intro x hx v hv
    have hi := (chartTransition_leftInverse (e.map_target hx) (mem_chart_source E (e.symm x))).injective
    have hn : tangentCoordChange 𝓘(ℝ,E) a (e.symm x) (e.symm x) v ≠ 0 := by
      intro he
      exact hv (hi (he.trans (map_zero _).symm))
    exact hpos _ _ hn

end NonlinearBKNMorphism.Schwarz.LocalExponential
namespace NonlinearBKNMorphism.Schwarz

open Set Filter Manifold LocalExponential
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

/-- Every point close enough to p can be joined to p within the chart
by a smooth segment moving at the Riemannian distance between the two
endpoints. No global completeness assumption is needed. -/
theorem eventually_minimizing_chart
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y) (p : M) :
    ∀ᶠ q in 𝓝 p, ∃ c : ℝ → E, c 0 = chartAt E p p ∧ c 1 = chartAt E p q ∧
      ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ c t ∧ c t ∈ (chartAt E p).target ∧
        metricInChart g p (c t) (deriv c t) (deriv c t) = dist p q ^ 2 := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨U,ho,hu,ht,F,h₀,hF⟩ :=
    local_energy (in_chart g hsymm hpos hg p) (e.map_source hp)
  have hlo := eventually_le_dist_sq g hd p ho hu ht h₀
    (fun x hx => ⟨(hF x hx).1,(hF x hx).2.1,(hF x hx).2.2.1⟩)
  filter_upwards [hlo,e.open_source.mem_nhds hp,
    (e.continuousAt hp).preimage_mem_nhds (ho.mem_nhds hu)] with q hl hq hx
  obtain ⟨_,hk,_,c,hc₀,hc₁,hc⟩ := hF (e q) hx
  have he := le_antisymm (dist_sq_le_of_path g hd p hc₀ hc₁ hq hk hc) hl
  exact ⟨c,hc₀,hc₁,fun t ht => ⟨(hc t ht).1,(hc t ht).2.1,((hc t ht).2.2).trans he.symm⟩⟩

end NonlinearBKNMorphism.Schwarz
