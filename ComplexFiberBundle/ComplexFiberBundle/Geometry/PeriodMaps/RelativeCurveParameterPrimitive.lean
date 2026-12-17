import ComplexFiberBundle.Geometry.PeriodMaps.IntegralScalarExtensionForCurves
import ComplexFiberBundle.Analysis.ComplexAnalysis.ComplexParameterPrimitive
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Geometry.ComplexBundles.SubmersionAtlas

noncomputable section
open Filter Set Metric
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry ComplexODE MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]



open MeasureTheory
open scoped ENNReal NNReal Interval

section Integration

variable (u : ℝ → E →L[ℂ] E) (P : FormalMultilinearSeries ℂ E ℂ)

def contracted (n : ℕ) (t : ℝ) := (P n).compContinuousLinearMap (fun _ => u t)

def averaged : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ∫ t : ℝ in (0:ℝ)..1, contracted u P n t

lemma continuous_contracted (hu : Continuous u) (n : ℕ) : Continuous (contracted u P n) := by
  have h : Continuous (fun t : ℝ => fun _ : Fin n => u t) := continuous_pi (fun _ => hu)
  exact ((P n).compContinuousLinearMapLRight (E := fun _ => E)).cont.comp h

lemma norm_contracted (hub : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ 1) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖contracted u P n t‖ ≤ ‖P n‖ := by
  refine ((P n).norm_compContinuousLinearMap_le (fun _ => u t)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hub t ht))

lemma norm_averaged (hub : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ 1) (n : ℕ) :
    ‖averaged u P n‖ ≤ ‖P n‖ := by
  have h : ∀ t ∈ uIoc (0:ℝ) 1, ‖contracted u P n t‖ ≤ ‖P n‖ := by
    rw [uIoc_of_le zero_le_one]
    exact fun _ ht => norm_contracted u P hub n ⟨ht.1.le,ht.2⟩
  simpa only [averaged,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

lemma average_analytic {x : E} {g : E → ℂ}
    (hu : Continuous u) (hub : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ 1)
    (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => ∫ t : ℝ in (0:ℝ)..1, g (x + u t (y - x))) x := by
  obtain ⟨P,r,hp⟩ := hg
  refine ⟨averaged u P,r, hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le
    (norm_averaged u P hub)),hp.r_pos,?_⟩
  intro y hy
  rw [add_sub_cancel_left]
  have hat (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : t ∈ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le,ht.2⟩
  have hm : ‖y‖ₑ < r := mem_eball_zero_iff.mp hy
  have hs : Summable (fun n => ‖P n‖ * ‖y‖ ^ n) :=
    P.summable_norm_mul_pow (r := ‖y‖₊) (hm.trans_le hp.r_le)
  let ev (n : ℕ) := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => y)
  let F := fun n t => ev n (contracted u P n t)
  have e (n) : averaged u P n (fun _ => y) = ∫ t : ℝ in (0:ℝ)..1, F n t :=
    ((ev n).intervalIntegral_comp_comm ((continuous_contracted u P hu n).intervalIntegrable 0 1)).symm
  simp_rw [e]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
    (fun n _ => ‖P n‖ * ‖y‖ ^ n)
  · intro n
    exact ((ev n).continuous.comp (continuous_contracted u P hu n)).aestronglyMeasurable
  · intro n
    apply Eventually.of_forall
    intro t ht
    have hv := (contracted u P n t).le_opNorm (fun _ => y)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (norm_contracted u P hub n (hat t ht))
      (pow_nonneg (norm_nonneg _) _))
  · exact Eventually.of_forall fun _ _ => hs
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro t ht
    have he : ‖u t y‖ ≤ ‖y‖ :=
      ((u t).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (hub t (hat t ht)))
    have h' : u t y ∈ eball (0 : E) r := by
      rw [mem_eball_zero_iff,← ofReal_norm]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal he) (by rw [ofReal_norm]; exact hm)
    exact hp.hasSum h'

end Integration

def compress (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) : (E × ℂ) →L[ℂ] E × ℂ :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod ((t : ℂ) • ContinuousLinearMap.snd ℂ E ℂ)

lemma compress_le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖compress E t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(x.1,(t:ℂ) • x.2)‖ ≤ ‖x‖
  rw [Prod.norm_def,Prod.norm_def,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

def primitive (g : E × ℂ → ℂ) (p q : E × ℂ) :=
  (q.2-p.2) * ∫ t : ℝ in (0:ℝ)..1, g (q.1,p.2+(t:ℂ)*(q.2-p.2))

lemma primitive_analytic {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (primitive g p) p := by
  have hu : Continuous (compress E) := by
    have h : Continuous (fun _ : ℝ => ContinuousLinearMap.fst ℂ E ℂ) := (continuous_const (y := ContinuousLinearMap.fst ℂ E ℂ))
    have h' := Complex.continuous_ofReal.smul
      (continuous_const (y := ContinuousLinearMap.snd ℂ E ℂ))
    exact (ContinuousLinearMap.prodL (𝕜 := ℂ) ℂ).continuous.comp (h.prodMk h')
  have h := average_analytic (compress E) hu (compress_le (E := E)) hg
  have eq (q : E × ℂ) (t : ℝ) :
      p + compress E t (q-p) = (q.1,p.2+(t:ℂ)*(q.2-p.2)) := by
    apply Prod.ext
    · change p.1 + (q.1 - p.1) = q.1
      abel
    · rfl
  simp_rw [eq] at h
  have k : AnalyticAt ℂ (fun q : E × ℂ => q.2 - p.2) p :=
    ((ContinuousLinearMap.snd ℂ E ℂ).analyticAt p).sub analyticAt_const
  exact k.mul h

/-- The dz coefficient of the differential along a projection chart. -/
def dz (g : E × ℂ → ℂ) (p : E × ℂ) := fderiv ℂ g p (0,1)

lemma hasDz {g : E × ℂ → ℂ} {p : E × ℂ} (hg : DifferentiableAt ℂ g p) :
    HasDerivAt (fun z => g (p.1,z)) (dz g p) p.2 :=
  hg.hasFDerivAt.comp_hasDerivAt p.2 (f := fun z => (p.1,z))
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))

lemma dzAnalytic {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (dz g) p := by
  have hd : ContDiffAt ℂ ω (fderiv ℂ g) p := hg.fderiv.contDiffAt
  exact (hd.clm_apply (contDiffAt_const (c := ((0:E),(1:ℂ))))).analyticAt

lemma primitive_dz {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p) :
    dz (primitive g p) =ᶠ[𝓝 p] g := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p hr,
    (primitive_analytic hg).eventually_analyticAt] with q hq hp
  have hh : max (dist q.1 p.1) (dist q.2 p.2) < r := hq
  let f := fun z : ℂ => g (q.1,p.2+z)
  have h₁ : ContDiffOn ℂ 1 f (ball 0 r) := by
    intro w hw
    have hw' : (q.1,p.2+w) ∈ ball p r := by
      change max (dist q.1 p.1) (dist (p.2+w) p.2) < r
      exact max_lt_iff.mpr ⟨(max_lt_iff.mp hh).1,by simpa [dist_eq_norm] using hw⟩
    have hh' : ContDiffAt ℂ 1 (fun z : ℂ => (q.1,p.2+z)) w :=
      contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id)
    exact ((show ContDiffAt ℂ 1 g _ from (hu hw').contDiffAt).comp w
      (f := fun z => (q.1,p.2+z)) hh').contDiffWithinAt
  have hz : q.2-p.2 ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact (max_lt_iff.mp hh).2
  have hd := (hasDerivAt_radialPrimitive h₁ hz).comp q.2
    (h := fun z => z-p.2) ((hasDerivAt_id q.2).sub_const p.2)
  have he : f (q.2-p.2) = g q := by unfold f; rw [add_sub_cancel,Prod.mk.eta]
  rw [he,mul_one] at hd
  exact (hasDz hp.differentiableAt).unique hd

lemma dz_zero_slice {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p)
    (h : dz g =ᶠ[𝓝 p] 0) : g =ᶠ[𝓝 p] (fun q => g (q.1,p.2)) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and h)
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  have hh : max (dist q.1 p.1) (dist q.2 p.2) < r := hq
  have hd (w) (hw : w ∈ ball p.2 r) : HasDerivAt (fun z => g (q.1,z)) 0 w := by
    have hw' : (q.1,w) ∈ ball p r := max_lt_iff.mpr ⟨(max_lt_iff.mp hh).1,hw⟩
    have hv := hasDz (hu hw').1.differentiableAt
    rw [(hu hw').2] at hv
    exact hv
  apply (convex_ball p.2 r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (f := fun z => g (q.1,z))
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) _
    (max_lt_iff.mp hh).2 (Metric.mem_ball_self hr)
  intro w hw
  rw [fderivWithin_of_isOpen isOpen_ball hw,(hd w hw).hasFDerivAt.fderiv]
  ext
  simp

lemma dz_germ {g h : E × ℂ → ℂ} {p : E × ℂ} (he : g =ᶠ[𝓝 p] h) :
    dz g =ᶠ[𝓝 p] dz h :=
  (he.fderiv (𝕜 := ℂ)).mono fun _ hy => DFunLike.congr_fun hy (0,1)

/-- Vanishing of the vertical derivative is a germ condition. -/
theorem dz_zero_iff {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p) :
    dz g =ᶠ[𝓝 p] 0 ↔ ∃ a : E → ℂ, AnalyticAt ℂ a p.1 ∧ g =ᶠ[𝓝 p] a ∘ Prod.fst := by
  constructor
  · intro h
    refine ⟨fun s => g (s,p.2), ?_, dz_zero_slice hg h⟩
    have hd : ContDiffAt ℂ ω (fun s : E => (s,p.2)) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    exact hg.comp (f := fun s : E => (s,p.2)) hd.analyticAt
  · rintro ⟨a, ha, he⟩
    filter_upwards [hg.eventually_analyticAt, he.eventually_nhds] with q hq heq
    have hx : (fun z : ℂ => g (q.1,z)) =ᶠ[𝓝 q.2] fun _ => a q.1 :=
      (show ContinuousAt (fun z : ℂ => (q.1,z)) q.2 from
        (continuous_const.prodMk continuous_id).continuousAt).eventually heq
    exact (hasDz hq.differentiableAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hx)

/-- Local exactness of the one-variable holomorphic de Rham complex
with arbitrary complex Banach parameters. The primitive is normalized
on the section z = p.2. -/
theorem product_dz_exact {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p) :
    (∃ b : E × ℂ → ℂ, AnalyticAt ℂ b p ∧ dz b =ᶠ[𝓝 p] g ∧ ∀ s, b (s,p.2) = 0) ∧
    (dz g =ᶠ[𝓝 p] 0 ↔ ∃ a : E → ℂ, AnalyticAt ℂ a p.1 ∧ g =ᶠ[𝓝 p] a ∘ Prod.fst) :=
  ⟨⟨primitive g p, primitive_analytic hg, primitive_dz hg, by simp [primitive]⟩,
    dz_zero_iff hg⟩

end ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
end
