import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothRiemannianLogarithm
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)

/-- The extended norm in the tangent space induced by the given metric. -/
abbrev metricENorm (g : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) : ENorm (TangentSpace 𝓘(ℝ,E) x) :=
  ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
lemma metricSMul (g : M → E →L[ℝ] E →L[ℝ] ℝ) :
    letI := metricENorm g
    ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := by
  let := metricENorm g
  intro x
  constructor
  intro r v
  change E at v
  change ENNReal.ofReal (Real.sqrt (g x (r • v) (r • v))) =
    ‖r‖ₑ * ENNReal.ofReal (Real.sqrt (g x v v))
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg r),Real.eNorm_eq_ofReal_abs]

def distance (g : M → E →L[ℝ] E →L[ℝ] ℝ) (p q : M) : ℝ :=
  letI := metricENorm g
  (riemannianEDist 𝓘(ℝ,E) p q).toReal

def D (g : M → E →L[ℝ] E →L[ℝ] ℝ) (a : M × M) : ℝ :=
  distance g a.1 a.2 ^ 2 / 2

def energy (g : M → E →L[ℝ] E →L[ℝ] ℝ) (z : TM) : ℝ :=
  g z.1 z.2 z.2 / 2

include h

lemma exp_zero : C.exp p 0 = p := by
  have : T2Space TM := tmHausdorff
  have hv := (contMDiff_geodesicSpray g h.symm h.pos h.smooth).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  let z := init (E := E) p 0
  have h0 : geodesicSpray g z = 0 := by
    unfold geodesicSpray z
    rw [state_init]
    simp [sprayInChart]
    rfl
  have ha := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv (C.integral z) (isMIntegralCurve_const h0) (C.start z)
  change (C.flow 1 z).1 = p
  rw [show C.flow 1 z = z from congrFun ha 1]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma square_nonneg (v : E) : 0 ≤ g p v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (h.pos _ _ hv).le

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma unit_support (w u : E) (hu : g p u u = 1) : |g p u w| ≤ Real.sqrt (g p w w) := by
  have hh := square_nonneg h p (w - g p u w • u)
  simp only [map_sub,sub_apply,map_smul,
    smul_apply,smul_eq_mul,hu,h.symm p w u] at hh
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma energy_smooth : ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,ℝ) ∞ (energy g) := by
  intro z
  let e := extChartAt 𝓘(ℝ,E).tangent z
  let F : E × E → ℝ := fun y => metricInChart g z.1 y.1 y.2 y.2 / 2
  have hs : ContDiffAt ℝ ∞ (metricInChart g z.1) (e z).1 :=
    h.smooth _ _ (mem_chart_source E z.1)
  have hf : ContDiffAt ℝ ∞ F (e z) :=
    (((hs.comp _ contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).div_const 2
  have he : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E × E) ∞ e z := contMDiffAt_extChartAt
  apply (hf.contMDiffAt.comp z he).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ,E).tangent) z] with w hw
  have ha := (state_source w z).mp hw
  have hleft := chartTransition_leftInverse (mem_chart_source E w.1) ha w.2
  change _ = metricInChart g z.1 (chartAt E z.1 w.1)
    (tangentCoordChange 𝓘(ℝ,E) w.1 z.1 w.1 w.2)
    (tangentCoordChange 𝓘(ℝ,E) w.1 z.1 w.1 w.2) / 2
  rw [metricInChart_apply g ha,hleft]
  rfl

lemma power_zero (v : ℝ → E) (hv : ContDiff ℝ ∞ v) (s : ℝ) :
    power g (C.surface p v) s 0 = g p (v s) (v s) / 2 := by
  unfold power pair first
  rw [C.surface_zero]
  rw [show partialD (coord (C.surface p v) p) T (s,0) = v s from
    C.dt_zero h p v isOpen_univ hv.contDiffOn (mem_univ s)]

omit h [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
lemma velocity_in_chart {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c) (s : ℝ) :
    HasDerivAt (chartAt E (c s) ∘ c)
      (show E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c s 1) s := by
  have hh := ((hc s).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
  have hr : Set.range 𝓘(ℝ,ℝ) = univ := Set.eq_univ_of_forall fun t => ⟨t,rfl⟩
  rw [hr,hasFDerivWithinAt_univ] at hh
  exact hh.hasDerivAt

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)

include h

lemma ray_smooth (z : TM) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (C.ray z) := by
  intro t
  have hp : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
      (fun a : TM => a.1) (C.flow t z) := by
    open Bundle FiberBundle VectorBundle in
      exact contMDiffAt_proj (IB := 𝓘(ℝ,E)) (F := E) (TangentSpace 𝓘(ℝ,E))
  exact hp.comp (f := fun t => C.flow t z) t ((C.smooth h (t,z)).comp (f := fun r => (r,z)) t (contMDiffAt_id.prodMk contMDiffAt_const))

lemma ray_speed (w : E) (t : ℝ) :
    let c := C.ray (init p w)
    let v : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
    g (c t) v v = g p w w := by
  intro c v
  let u : ℝ → E := fun _ => w
  let f := C.surface p u
  have hu : ContDiff ℝ ∞ u := contDiff_const
  have hv := C.vary h p u isOpen_univ hu.contDiffOn
  have hs := speed_constant hv h (mem_univ 0) t
  rw [C.power_zero h p u hu 0] at hs
  have hm := mem_chart_source E (f (0,t))
  have hd : HasDerivAt (chartAt E (c t) ∘ c) v t :=
    velocity_in_chart ((C.ray_smooth h _).of_le (by simp)) t
  have ht : first f T (0,t) = v :=
    (along_t (((hv.smooth 0 (mem_univ _) t).2 _ hm).differentiableAt (by simp))).unique hd
  change g (c t) (first f T (0,t)) (first f T (0,t)) / 2 = g p w w / 2 at hs
  rw [ht] at hs
  exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp hs

lemma ray_length (w : E) :
    letI := metricENorm g
    pathELength 𝓘(ℝ,E) (C.ray (init p w)) 0 1 = ENNReal.ofReal (Real.sqrt (g p w w)) := by
  let := metricENorm g
  let c := C.ray (init p w)
  let v : ℝ → E := fun t => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
  have ht : (fun t => ENNReal.ofReal (Real.sqrt (g (c t) (v t) (v t)))) =
      fun _ : ℝ => ENNReal.ofReal (Real.sqrt (g p w w)) := by
    funext t
    rw [show g (c t) (v t) (v t) = g p w w from C.ray_speed h p w t]
  change (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (Real.sqrt (g (c t) (v t) (v t)))) = _
  rw [ht,setLIntegral_const,Real.volume_Icc]
  simp

variable [SimplyConnectedSpace M]

lemma lift_speed {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c) (s : ℝ) :
    let r := C.log h p ∘ c
    let u : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c s 1
    g p (deriv r s) (deriv r s) ≤ g (c s) u u := by
  intro r u
  have hr : ContDiff ℝ 1 r :=
    contMDiff_iff_contDiff.mp (((C.smooth_log h p).of_le (by simp)).comp hc)
  have hx : C.exp p (r s) = c s := C.exp_log h _ _
  have ha : C.exp p (r s) ∈ (chartAt E (c s)).source := by
    rw [hx]
    exact mem_chart_source E _
  have he := C.exp_expands h p ha (deriv r s)
  have hx' : fderiv ℝ (chartAt E (c s) ∘ C.exp p) (r s) (deriv r s) = u := by
    have hu := ((C.exp_coord_smooth h p ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hr.differentiable one_ne_zero s).hasDerivAt)
    apply hu.unique
    apply (velocity_in_chart hc s).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by
      change chartAt E (c s) (C.exp p (C.log h p (c t))) = _
      rw [C.exp_log]; rfl
  dsimp only at he
  rw [hx',hx,metricInChart_apply g (mem_chart_source E _),
    tangentCoordChange_self (mem_extChartAt_source _)] at he
  exact he

lemma lower_support {q : M} {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c)
    (ha : c 0 = p) (hb : c 1 = q) {u : E} (hu : g p u u = 1) :
    letI := metricENorm g
    ENNReal.ofReal |g p u (C.log h p q)| ≤ pathELength 𝓘(ℝ,E) c 0 1 := by
  let := metricENorm g
  let r := C.log h p ∘ c
  have hr : ContDiff ℝ 1 r :=
    contMDiff_iff_contDiff.mp (((C.smooth_log h p).of_le (by simp)).comp hc)
  have hz : r 0 = 0 := by
    change C.log h p (c 0) = 0
    rw [ha]
    exact (C.exp_bijective h p).injective ((C.exp_log h p p).trans (C.exp_zero h p).symm)
  have ho : r 1 = C.log h p q := by simp [r,hb]
  let F : ℝ → ℝ := fun t => g p u (deriv r t)
  have hd (t : ℝ) : HasDerivAt (g p u ∘ r) (F t) t :=
    (g p u).hasFDerivAt.comp_hasDerivAt t (hr.differentiable one_ne_zero t).hasDerivAt
  have hF : Continuous F := (g p u).continuous.comp (hr.continuous_deriv le_rfl)
  have hfi : Integrable F (volume.restrict (Icc (0:ℝ) 1)) := hF.integrableOn_Icc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hF.intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc,
    Function.comp_apply,Function.comp_apply,hz,ho,map_zero,sub_zero] at hi
  rw [← hi,← Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm F)).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm hfi]
  apply lintegral_mono
  intro t
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((unit_support h p (deriv r t) u hu).trans
    (Real.sqrt_le_sqrt (C.lift_speed h p hc t)))

lemma lower_length {q : M} {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c)
    (ha : c 0 = p) (hb : c 1 = q) :
    letI := metricENorm g
    let w := C.log h p q
    ENNReal.ofReal (Real.sqrt (g p w w)) ≤ pathELength 𝓘(ℝ,E) c 0 1 := by
  let := metricENorm g
  intro w
  by_cases hw : w = 0
  · simp [hw]
  let R := Real.sqrt (g p w w)
  let u := R⁻¹ • w
  have hR : 0 < R := Real.sqrt_pos.2 (h.pos p w hw)
  have hR' : g p w w = R ^ 2 := (Real.sq_sqrt (h.pos p w hw).le).symm
  have hu : g p u u = 1 := by
    simp only [u,map_smul,smul_apply,smul_eq_mul,hR']
    field_simp
  have he : |g p u (C.log h p q)| = R := by
    change |g p u w| = R
    simp only [u,map_smul,smul_apply,smul_eq_mul,hR']
    rw [show R⁻¹ * R ^ 2 = R by field_simp,abs_of_pos hR]
  have hs := C.lower_support h p hc ha hb hu
  rw [he] at hs
  exact hs

/-- Metric distance is the length of the radial geodesic. Both bounds
use the Mathlib infimum over all C¹ paths with the norm from g. -/
lemma radial_distance (q : M) :
    letI := metricENorm g
    riemannianEDist 𝓘(ℝ,E) p q =
      ENNReal.ofReal (Real.sqrt (g p (C.log h p q) (C.log h p q))) := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := metricSMul g
  let w := C.log h p q
  apply le_antisymm
  · have hs := (C.ray_smooth h (init p w)).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have h0 : C.ray (init p w) 0 = p := by
      unfold ray
      rw [C.start]
      rfl
    have h1 : C.ray (init p w) 1 = q := C.exp_log h p q
    exact (riemannianEDist_le_pathELength hs.contMDiffOn h0 h1 zero_le_one).trans_eq
      (C.ray_length h p w)
  · by_contra! hn
    obtain ⟨c,h0,h1,hc,hl,_⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hn (show (0:ℝ) < 1 by norm_num)
    exact hl.not_ge (C.lower_length h p hc h0 h1)

lemma D_eq_log (q : M) : D g (q,p) = g p (C.log h p q) (C.log h p q) / 2 := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := metricSMul g
  change (riemannianEDist 𝓘(ℝ,E) q p).toReal ^ 2 / 2 = _
  rw [riemannianEDist_comm]
  rw [C.radial_distance h p q,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (square_nonneg h p _)]

include C in
lemma D_smooth : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (D g) := by
  have he : D g = energy g ∘ C.logLift h := by
    funext a
    exact C.D_eq_log h a.2 a.1
  rw [he]
  exact (energy_smooth h).comp (C.smooth_logLift h)

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)

/-- Coordinate expression of the covariant Hessian of a scalar function:
the second differential minus the first differential on the Levi-Civita
Christoffel term. The chart is centered at the evaluation point. -/
def hessian (g : M → E →L[ℝ] E →L[ℝ] ℝ) (F : M → ℝ) (q : M) (u v : E) : ℝ :=
  let f := F ∘ (chartAt E q).symm
  let x := chartAt E q q
  fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x (symbols g q x u v)

include C h

lemma ray_hessian (q : M) (v : E) {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F) :
    HasDerivAt (deriv (F ∘ C.ray (init q v))) (hessian g F q v v) 0 := by
  let c := C.ray (init q v)
  let i := chartAt E q
  let x := i ∘ c
  let f := F ∘ i.symm
  have hc : c 0 = q := by
    change (C.flow 0 (init q v)).1 = q
    rw [C.start]
    rfl
  have hx : x 0 = i q := by rw [show x 0 = i (c 0) from rfl,hc]
  have hm : c 0 ∈ i.source := by rw [hc]; exact mem_chart_source E q
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i.symm (x 0) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds ((extChartAt 𝓘(ℝ,E) q).map_source (by rw [extChartAt_source]; exact hm)))
  have hf : ContDiffAt ℝ 2 f (x 0) :=
    (contMDiffAt_iff_contDiffAt.mp ((hF _).comp _ hi)).of_le (by simp)
  have hd : HasDerivAt x v 0 := C.initial_velocity h q v
  have hx' : HasDerivAt (deriv x) (-(symbols g q (x 0) v v)) 0 := by
    have hg := (C.velocity h (init q v)).2.2 0 (mem_univ _) q hm
    change HasDerivAt (deriv x) (-(symbols g q (x 0) (deriv x 0) (deriv x 0))) 0 at hg
    rw [hd.deriv] at hg
    exact hg
  have hd' := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hd).clm_apply hx'
  rw [hd.deriv, map_neg,← sub_eq_add_neg,Function.comp_apply,hx] at hd'
  apply hd'.congr_of_eventuallyEq
  have hnear := (C.ray_smooth h (init q v) 0).continuousAt.eventually
    (i.open_source.eventually_mem hm)
  have hh : F ∘ c =ᶠ[𝓝 0] f ∘ x := by
    filter_upwards [hnear] with t ht
    change F (c t) = F (i.symm (i (c t)))
    rw [i.left_inv ht]
  filter_upwards [hnear,hh.deriv,hd.continuousAt.eventually (hf.eventually (by simp))]
    with t ht hcomp ht'
  have hi' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i (c t) :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) ht
  have hd₀ : DifferentiableAt ℝ x t :=
    (contMDiffAt_iff_contDiffAt.mp (hi'.comp t (C.ray_smooth h _ t))).differentiableAt (by simp)
  exact hcomp.trans (((ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    t hd₀.hasDerivAt).deriv)

variable [SimplyConnectedSpace M]

lemma radial_hessian_bound (q : M) (v : E) :
    g q v v ≤ hessian g (fun b => D g (b,p)) q v v := by
  let c := C.ray (init q v)
  let r := C.log h p ∘ c
  let f := C.surface p r
  have hr : ContDiff ℝ ∞ r :=
    contMDiff_iff_contDiff.mp ((C.smooth_log h p).comp (C.ray_smooth h _))
  have V : Variation g f univ := C.vary h p r isOpen_univ hr.contDiffOn
  have he (s : ℝ) : f (s,1) = c s := C.exp_log h p _
  have hg : IsMetricGeodesicOn g (fun s => f (s,1)) univ := by
    rw [show (fun s => f (s,1)) = c from funext he]
    exact (C.velocity h (init q v)).2
  have hc : c 0 = q := by
    change (C.flow 0 (init q v)).1 = q
    rw [C.start]
    rfl
  have hq : f (0,1) = q := (he 0).trans hc
  have hm : f (0,1) ∈ (chartAt E q).source := by rw [hq]; exact mem_chart_source E _
  have hj : first f S (0,1) = v := by
    unfold first
    rw [hq]
    apply (along_s (((V.smooth 0 (mem_univ _) 1).2 q hm).differentiableAt (by simp))).unique
    apply (C.initial_velocity h q v).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => congrArg (chartAt E q) (he t)
  have hbound := variation_bounds V h (mem_univ 0) (fun s _ => C.surface_zero p r s) hg
  let F := fun b => D g (b,p)
  have hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F :=
    (C.D_smooth h).comp (contMDiff_id.prodMk contMDiff_const)
  have hpow : (fun s => power g f s 0) = F ∘ c := by
    funext s
    exact (C.power_zero h p r hr s).trans (C.D_eq_log h p (c s)).symm
  obtain ⟨hd,_,hle⟩ := hbound
  rw [hpow] at hd
  rw [hd.unique (C.ray_hessian h q v hF),hj,hq] at hle
  exact hle

/-- Global smoothness and Hessian comparison for half the squared
Riemannian distance. No exclusion of the diagonal is needed. -/
theorem hadamardSquaredDistanceHessian :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (D g) ∧
    ∀ p q : M, ∀ v : E, g q v v ≤ hessian g (fun b => D g (b,p)) q v v :=
  ⟨C.D_smooth h,fun b => C.radial_hessian_bound h b⟩

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
