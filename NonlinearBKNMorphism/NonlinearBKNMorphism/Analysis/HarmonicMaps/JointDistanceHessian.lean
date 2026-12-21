import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian

/-!
Nonnegativity of the joint covariant Hessian of half the squared distance,
including on the diagonal. Both endpoints move along independent geodesics.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

/-- The cross term of any Jacobi pair is nondecreasing. The initial
value of the Jacobi field is arbitrary. -/
lemma NPC.jacobi_cross_monotone (h : NPC g) {c : ℝ → M} {J W : ℝ → E}
    (hj : IsJacobiPairOn g c J W univ) :
    Monotone (fun t => g (c t) (W t) (J t)) := by
  let F := fun t => g (c t) (W t) (J t)
  have hd (t : ℝ) : ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt F d t := by
    let a := c t
    have ha := mem_chart_source E a
    obtain ⟨hc, hj'⟩ := hj t (mem_univ _)
    obtain ⟨u, hx, hJ, hW⟩ := hj' a ha
    let x := chartAt E a ∘ c
    let G := metricInChart g a
    let Γ := symbols g a
    let j := fieldAlongInChart c a J
    let w := fieldAlongInChart c a W
    have hn : ∀ᶠ s in 𝓝 t, c s ∈ (chartAt E a).source :=
      hc.eventually ((chartAt E a).open_source.eventually_mem ha)
    have hs : ∀ᶠ s in 𝓝 t, ∀ y z : E, G (x s) y z = G (x s) z y := by
      filter_upwards [hn] with s hsa
      exact h.symm_in hsa
    have hw : 0 ≤ G (x t) (w t) (w t) := by
      rw [show G (x t) (w t) (w t) = _ from metricInChart_fieldAlong g c a W W ha]
      by_cases hz : W t = 0
      · simp [hz]
      · exact (h.pos _ _ hz).le
    have der := hasDerivAt_metricPair (G := G) (Γ := Γ) (x := x) (V := w) (W := j)
      (a := -radialCurvatureInChart Γ (x t) (j t) u) (b := w t)
      hs ((h.smooth a _ ha).differentiableAt (by simp)) (h.symbol_at ha) hx hW hJ
    refine ⟨_, ?_, der.congr_of_eventuallyEq ?_⟩
    · rw [map_neg, neg_apply]
      exact add_nonneg (neg_nonneg.mpr (h.curv _ _ ha _ _)) hw
    · filter_upwards [hn] with s hsa
      exact (metricInChart_fieldAlong g c a W J hsa).symm
  apply monotone_of_deriv_nonneg
  · intro t
    obtain ⟨_,_,h'⟩ := hd t
    exact h'.differentiableAt
  · intro t
    obtain ⟨_,hn,h'⟩ := hd t
    exact h'.deriv.symm ▸ hn

section Variation
variable {f : Plane → M} {U : Set ℝ} {s : ℝ}
    (v : Variation g f U) (h : NPC g)
include v h

/-- Differentiate the first variation at a moving geodesic endpoint
at an arbitrary fixed time. -/
lemma moving_endpoint_derivative (hs : s ∈ U) (t : ℝ)
    (he : IsMetricGeodesicOn g (fun r => f (r,t)) U) :
    HasDerivAt (fun r => pair g f S T (r,t))
      (g (f (s,t)) (second g f (s,t)) (first f S (s,t))) s := by
  let a := f (s,t)
  let x := coord (E := E) f a
  let Γ := symbols g a
  let c := fun r => f (r,t)
  have ha := mem_chart_source E a
  have hx : ContDiffAt ℝ ∞ x (s,t) := (v.smooth s hs t).2 _ ha
  have hc : ContinuousAt (fun r => (r,t)) s := continuousAt_id.prodMk continuousAt_const
  have hn := hc.eventually (v.nearby hs ha)
  have hs' : ∀ᶠ r in 𝓝 s, ∀ y z, metricInChart g a (x (r,t)) y z =
      metricInChart g a (x (r,t)) z y := by
    filter_upwards [hn] with r hr
    exact h.symm_in hr.2
  have hJ : HasDerivAt (fun r => ds x (r,t))
      (0 - Γ (x (s,t)) (ds x (s,t)) (ds x (s,t))) s := by
    have hu : deriv (chartAt E a ∘ c) =ᶠ[𝓝 s] fun r => ds x (r,t) := by
      filter_upwards [hn] with r hr
      exact (along_s (((v.smooth r hr.1 t).2 _ hr.2).differentiableAt (by simp))).deriv
    have hg := he.2 s hs a ha
    change HasDerivAt (deriv (chartAt E a ∘ c))
      (-(Γ (x (s,t)) (deriv (chartAt E a ∘ c) s) (deriv (chartAt E a ∘ c) s))) s at hg
    rw [hu.eq_of_nhds] at hg
    rw [zero_sub]
    exact hg.congr_of_eventuallyEq hu.symm
  have hU : HasDerivAt (fun r => dt x (r,t))
      (cross Γ x (s,t) - Γ (x (s,t)) (ds x (s,t)) (dt x (s,t))) s := by
    rw [cross,add_sub_cancel_right]
    exact along_s ((smooth_partial hx T).differentiableAt (by simp))
  have hd := hasDerivAt_metricPair (G := metricInChart g a) (Γ := Γ)
    (x := fun r => x (r,t)) (V := fun r => dt x (r,t)) (W := fun r => ds x (r,t))
    (a := cross Γ x (s,t)) (b := 0) hs' ((h.smooth _ _ ha).differentiableAt (by simp))
    (h.symbol_at ha) (along_s (hx.differentiableAt (by simp))) hU hJ
  rw [map_zero,add_zero] at hd
  rw [← cross_pair v h hs ha S]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hn] with r hr
  exact (show pair g f S T (r,t) = pair g f T S (r,t) from h.symm _ _ _).trans
    (pair_in (v.smooth _ hr.1 t) hr.2 g T S)

/-- Second variation with two moving endpoints. -/
theorem moving_endpoint_bound (hs : s ∈ U)
    (h₀ : IsMetricGeodesicOn g (fun r => f (r,0)) U)
    (h₁ : IsMetricGeodesicOn g (fun r => f (r,1)) U) :
    ∃ k : ℝ, HasDerivAt (deriv (fun r => power g f r 0)) k s ∧ 0 ≤ k := by
  have hd := (moving_endpoint_derivative v h hs 1 h₁).sub
    (moving_endpoint_derivative v h hs 0 h₀)
  refine ⟨_,hd.congr_of_eventuallyEq ?_,
    sub_nonneg.mpr (h.jacobi_cross_monotone (v.jacobi h hs) zero_le_one)⟩
  filter_upwards [v.openD.mem_nhds hs] with r hr
  exact (first_variation v h hr).deriv

end Variation

namespace GeodesicallyComplete
variable [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (C : GeodesicallyComplete g) (h : NPC g)

include h in
/-- Vary the full initial data in the tangent bundle, including the basepoint. -/
lemma vary_initial_data (v : ℝ → TM) (hv : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E).tangent ∞ v) :
    Variation g (fun u => C.ray (v u.1) u.2) univ := by
  refine ⟨isOpen_univ, ?_, fun s _ => (C.velocity h (v s)).2⟩
  intro s _ t
  have hu : ContMDiffAt 𝓘(ℝ,Plane) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E).tangent) ∞
      (fun a : Plane => (a.2, v a.1)) (s,t) :=
    contDiffAt_snd.contMDiffAt.prodMk ((hv s).comp (s,t) contDiffAt_fst.contMDiffAt)
  have hp : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
      (fun z : TM => z.1) (C.flow t (v s)) := by
    open Bundle FiberBundle VectorBundle in
      exact contMDiffAt_proj (IB := 𝓘(ℝ,E)) (F := E) (TangentSpace 𝓘(ℝ,E))
  have hr : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,E) ∞
      (fun u => C.ray (v u.1) u.2) (s,t) :=
    hp.comp (s,t) ((C.smooth h (t,v s)).comp (s,t) hu)
  refine ⟨hr.continuousAt,?_⟩
  intro a ha
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) (C.ray (v s) t) :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) ha
  exact contMDiffAt_iff_contDiffAt.mp (he.comp (f := fun u : Plane => C.ray (v u.1) u.2) (s,t) hr)

include C h in
/-- Along two geodesics the second derivative is nonnegative. -/
lemma joint_distance_second_deriv [SimplyConnectedSpace M] (p q : M) (V : E × E) :
    ∃ k : ℝ, HasDerivAt (deriv (fun s =>
      D g (C.ray (init p V.1) s, C.ray (init q V.2) s))) k 0 ∧ 0 ≤ k := by
  let c := C.ray (init p V.1)
  let d := C.ray (init q V.2)
  let v := fun s => C.logLift h (c s,d s)
  let f := fun u : Plane => C.ray (v u.1) u.2
  have hv : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E).tangent ∞ v :=
    (C.smooth_logLift h).comp ((C.ray_smooth h _).prodMk (C.ray_smooth h _))
  have hvf : Variation g f univ := C.vary_initial_data h v hv
  have h₀ (s : ℝ) : f (s,0) = d s := by
    change (C.flow 0 (v s)).1 = d s
    rw [C.start]
    rfl
  have h₁ (s : ℝ) : f (s,1) = c s := (C.logLift_spec h (c s,d s)).2
  have hg₀ : IsMetricGeodesicOn g (fun s => f (s,0)) univ := by
    rw [show (fun s => f (s,0)) = d from funext h₀]
    exact (C.velocity h _).2
  have hg₁ : IsMetricGeodesicOn g (fun s => f (s,1)) univ := by
    rw [show (fun s => f (s,1)) = c from funext h₁]
    exact (C.velocity h _).2
  have hpow : (fun s => power g f s 0) = (fun s => D g (c s,d s)) := by
    funext s
    have ha : f (s,0) ∈ (chartAt E (d s)).source := by rw [h₀]; exact mem_chart_source E _
    have hj : first f T (s,0) = C.log h (d s) (c s) := by
      unfold first
      rw [h₀]
      apply (along_t (((hvf.smooth s (mem_univ _) 0).2 (d s) ha).differentiableAt
        (by simp))).unique
      exact C.initial_velocity h (d s) (C.log h (d s) (c s))
    rw [power,pair,hj,h₀,C.D_eq_log h]
  have hb := moving_endpoint_bound hvf h (mem_univ 0) hg₀ hg₁
  rw [hpow] at hb
  exact hb

include h in
private lemma ray_jet (p : M) (v : E) :
    let c := C.ray (init p v)
    let x := chartAt E p ∘ c
    c 0 = p ∧ HasDerivAt x v 0 ∧
    HasDerivAt (deriv x) (-(symbols g p (chartAt E p p) v v)) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ (chartAt E p).source ∧ DifferentiableAt ℝ x t := by
  intro c x
  have hc : c 0 = p := by
    change (C.flow 0 (init p v)).1 = p
    rw [C.start]
    rfl
  have hm : c 0 ∈ (chartAt E p).source := by rw [hc]; exact mem_chart_source E _
  have hd : HasDerivAt x v 0 := C.initial_velocity h p v
  refine ⟨hc,hd,?_,?_⟩
  · have hg := (C.velocity h (init p v)).2.2 0 (mem_univ _) p hm
    change HasDerivAt (deriv x) (-(symbols g p (x 0) (deriv x 0) (deriv x 0))) 0 at hg
    rw [hd.deriv, show x 0 = chartAt E p p by exact congrArg (chartAt E p) hc] at hg
    exact hg
  · filter_upwards [(C.ray_smooth h (init p v) 0).continuousAt.eventually
      ((chartAt E p).open_source.eventually_mem hm)] with t ht
    have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) (c t) :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) ht
    exact ⟨ht,(contMDiffAt_iff_contDiffAt.mp
      (hi.comp t (C.ray_smooth h _ t))).differentiableAt (by simp)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smooth_inverse_chart (p : M) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p p) :=
  (contMDiffOn_extChartAt_symm p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds
      ((extChartAt 𝓘(ℝ,E) p).map_source (mem_extChartAt_source p)))

include h in
lemma joint_ray_hessian (p q : M) (V : E × E) {F : M × M → ℝ}
    (hF : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ F) :
    let f := fun z : E × E => F ((chartAt E p).symm z.1,(chartAt E q).symm z.2)
    let x := (chartAt E p p,chartAt E q q)
    HasDerivAt (deriv (fun s => F (C.ray (init p V.1) s,C.ray (init q V.2) s)))
      (fderiv ℝ (fderiv ℝ f) x V V -
        fderiv ℝ f x (symbols g p x.1 V.1 V.1,symbols g q x.2 V.2 V.2)) 0 := by
  intro f x
  let c := C.ray (init p V.1)
  let d := C.ray (init q V.2)
  let a := chartAt E p ∘ c
  let b := chartAt E q ∘ d
  let w := fun t => (a t,b t)
  obtain ⟨hc,ha,ha',hca⟩ := C.ray_jet h p V.1
  obtain ⟨hd,hb,hb',hdb⟩ := C.ray_jet h q V.2
  have hx : w 0 = x := Prod.ext (congrArg (chartAt E p) hc) (congrArg (chartAt E q) hd)
  have hw : HasDerivAt w V 0 := ha.prodMk hb
  have hw' : HasDerivAt (deriv w)
      (-(symbols g p x.1 V.1 V.1,symbols g q x.2 V.2 V.2)) 0 := by
    apply (ha'.prodMk hb').congr_of_eventuallyEq
    filter_upwards [hca,hdb] with t ht ht'
    exact (ht.2.hasDerivAt.prodMk ht'.2.hasDerivAt).deriv
  have hi : ContMDiffAt 𝓘(ℝ,E × E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun z : E × E => ((chartAt E p).symm z.1,(chartAt E q).symm z.2)) x :=
    ((smooth_inverse_chart p).comp x contDiffAt_fst.contMDiffAt).prodMk
      ((smooth_inverse_chart q).comp x contDiffAt_snd.contMDiffAt)
  have hf : ContDiffAt ℝ 2 f x :=
    (contMDiffAt_iff_contDiffAt.mp ((hF _).comp x hi)).of_le (by simp)
  rw [← hx] at hf
  have hh := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hw).clm_apply hw'
  rw [hw.deriv, map_neg, ← sub_eq_add_neg, Function.comp_apply,hx] at hh
  apply hh.congr_of_eventuallyEq
  have he : (fun s => F (c s,d s)) =ᶠ[𝓝 0] f ∘ w := by
    filter_upwards [hca,hdb] with t ht ht'
    change F (c t,d t) = F ((chartAt E p).symm (chartAt E p (c t)),
      (chartAt E q).symm (chartAt E q (d t)))
    rw [(chartAt E p).left_inv ht.1,(chartAt E q).left_inv ht'.1]
  filter_upwards [he.deriv,hca,hdb,hw.continuousAt.eventually
    (hf.eventually (by simp))] with t ht hu hv hft
  have hwt : DifferentiableAt ℝ w t := hu.2.prodMk hv.2
  exact ht.trans (((hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    t hwt.hasDerivAt).deriv)

include C h in
/-- The full covariant Hessian of half the squared distance is positive
semidefinite, with no restriction on either tangent vector. -/
theorem jointDistanceHessian [SimplyConnectedSpace M] (p q : M) (V : E × E) :
    let f := fun z : E × E => D g ((chartAt E p).symm z.1,(chartAt E q).symm z.2)
    let x := (chartAt E p p, chartAt E q q)
    fderiv ℝ f x (symbols g p x.1 V.1 V.1,symbols g q x.2 V.2 V.2) ≤
      fderiv ℝ (fderiv ℝ f) x V V := by
  obtain ⟨k,hk,hkn⟩ := C.joint_distance_second_deriv h p q V
  rw [hk.unique (C.joint_ray_hessian h p q V (C.D_smooth h))] at hkn
  exact sub_nonneg.mp hkn

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
