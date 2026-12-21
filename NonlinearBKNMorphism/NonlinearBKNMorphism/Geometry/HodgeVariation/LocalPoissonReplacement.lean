import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Tactic.Linarith

open Filter Topology Metric Complex Real
open scoped ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open InnerProductSpace
def extension (f : ℂ → ℝ) (w : ℂ) : ℝ := circleAverage (poissonKernel 0 w • f) 0 1

variable {f g : ℂ → ℝ} {w : ℂ}

theorem unitLower {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    (1-‖w‖)/(1+‖w‖) ≤ poissonKernel 0 w z := by
  rw [poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,herglotzRieszKernel_def]
  simpa only [sub_zero] using le_re_herglotzRieszKernel hz hw

theorem unitUpper {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    poissonKernel 0 w z ≤ (1+‖w‖)/(1-‖w‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,herglotzRieszKernel_def]
  simpa only [sub_zero] using re_herglotzRieszKernel_le hz hw

theorem unitPositive {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : 0 < poissonKernel 0 w z := by
  apply lt_of_lt_of_le _ (unitLower hz hw)
  have h : ‖w‖ < 1 := by simpa using hw
  exact div_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))

theorem unitAway (hw : w ∈ ball (0 : ℂ) 1) : w ∉ sphere (0 : ℂ) |(1:ℝ)| := by
  rw [abs_one,mem_sphere]
  exact (mem_ball.mp hw).ne

theorem kernelIntegrable (hw : w ∈ ball (0 : ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1)) : CircleIntegrable (poissonKernel 0 w • f) 0 1 := by
  apply (hf.circleIntegrable zero_le_one).continuousOn_smul
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (unitAway hw))

theorem extensionMono (hw : w ∈ ball (0 : ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1)) (hg : ContinuousOn g (sphere (0:ℂ) 1))
    (h : ∀ z ∈ sphere (0:ℂ) 1, f z ≤ g z) : extension f w ≤ extension g w := by
  apply circleAverage_mono (kernelIntegrable hw hf) (kernelIntegrable hw hg)
  intro z hz
  rw [abs_one] at hz
  exact mul_le_mul_of_nonneg_left (h z hz) (unitPositive hz hw).le

theorem extensionAnalytic (hf : ContinuousOn f (sphere (0:ℂ) 1)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧
      ∀ w ∈ ball (0:ℂ) 1, extension f w = (F w).re := by
  have hc : CircleIntegrable (fun z => (f z : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hf).circleIntegrable zero_le_one
  refine ⟨_, fun w hw => analyticOnNhd_circleAverage_herglotzRieszKernel_smul hc w
    (unitAway hw),?_⟩
  intro w hw
  unfold extension
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (re_circleAverage_herglotzRieszKernel_smul (hf.circleIntegrable zero_le_one)
    (unitAway hw)).symm

def barrier (p z : ℂ) : ℝ := 2 - 2 * (z * star p).re

theorem barrierCircle {p z : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ sphere (0 : ℂ) 1) : barrier p z = dist z p ^ 2 := by
  have h₁ : ‖p‖ = 1 := by simpa using hp
  have h₂ : ‖z‖ = 1 := by simpa using hz
  rw [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,h₁,h₂]
  change 2 - 2 * (z * star p).re = (1:ℝ) ^ 2 + 1 ^ 2 - 2 * (z * star p).re
  ring

theorem barrierCont (p : ℂ) : Continuous (barrier p) :=
  continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
    (continuous_id.mul continuous_const)))

theorem barrierBound {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, ∀ z ∈ sphere (0:ℂ) 1, |f z - f p| ≤ ε + A * barrier p z := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn
    (hf.sub (continuousOn_const (c := f p)))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hf p hp) ε he
  refine ⟨M/δ^2,?_⟩
  intro z hz
  rw [barrierCircle hp hz]
  by_cases hl : dist z p < δ
  · exact (Real.dist_eq (f z) (f p) ▸ (hd hz hl).le).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hm (sq_nonneg _)) (sq_nonneg _)))
  · have hδ' : δ^2 ≤ dist z p ^ 2 := pow_le_pow_left₀ hδ.le (le_of_not_gt hl) 2
    have h' : |f z - f p| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
    apply h'.trans
    apply le_add_of_nonneg_of_le he.le
    conv_lhs => rw [← div_mul_cancel₀ M (pow_ne_zero 2 hδ.ne')]
    exact mul_le_mul_of_nonneg_left hδ' (div_nonneg hm (sq_nonneg _))

theorem extensionBarrier (p : ℂ) (a b : ℝ) (hw : w ∈ ball (0 : ℂ) 1) :
    extension (fun z => a + b * barrier p z) w = a + b * barrier p w := by
  let F := fun z : ℂ => (a : ℂ) + (b : ℂ) * ((2:ℂ) - 2 * (z * star p))
  have hf : HarmonicOnNhd (fun z => a + b * barrier p z) (closedBall (0:ℂ) 1) := by
    have he : (fun z => a + b * barrier p z) = fun z => (F z).re := by
      funext z
      simp [F,barrier,Complex.re_ofReal_mul,Complex.mul_re]
    rw [he]
    intro z _
    have ha : AnalyticAt ℂ F z := analyticAt_const.add (analyticAt_const.mul
      (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.mul analyticAt_const))))
    exact ha.harmonicAt_re
  exact hf.circleAverage_poissonKernel_smul hw

theorem extensionBoundary {p : ℂ} (hp : p ∈ sphere (0:ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1)) :
    Tendsto (extension f) (𝓝[ball 0 1] p) (𝓝 (f p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := barrierBound hp hf (half_pos hε)
  have hc (a b : ℝ) : Continuous (fun z => a + b * barrier p z) :=
    continuous_const.add (continuous_const.mul (barrierCont p))
  have hlt : ∀ᶠ w in 𝓝 p, ε / 2 + A * barrier p w < ε :=
    ((hc (ε/2) A).tendsto p).eventually_lt_const (by
      simp only [barrierCircle hp hp,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
      exact half_lt_self hε)
  filter_upwards [self_mem_nhdsWithin,hlt.filter_mono nhdsWithin_le_nhds] with w hw h
  have hu := extensionMono hw hf (hc (f p + ε/2) A).continuousOn (fun z hz => by
    linarith [(abs_le.mp (hA z hz)).2])
  have hl := extensionMono hw (hc (f p - ε/2) (-A)).continuousOn hf (fun z hz => by
    linarith [(abs_le.mp (hA z hz)).1])
  rw [extensionBarrier _ _ _ hw] at hu hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem extensionBounds (hw : w ∈ ball (0 : ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1))
    (hn : ∀ z ∈ sphere (0:ℂ) 1, 0 ≤ f z) :
    (1-‖w‖)/(1+‖w‖) * circleAverage f 0 1 ≤ extension f w ∧
    extension f w ≤ (1+‖w‖)/(1-‖w‖) * circleAverage f 0 1 := by
  have hc (c : ℝ) : CircleIntegrable (c • f) 0 1 :=
    (continuousOn_const.smul hf).circleIntegrable zero_le_one
  constructor
  · rw [← smul_eq_mul,← circleAverage_smul]
    apply circleAverage_mono (hc _) (kernelIntegrable hw hf)
    intro z hz
    rw [abs_one] at hz
    exact mul_le_mul_of_nonneg_right (unitLower hz hw) (hn _ hz)
  · rw [← smul_eq_mul,← circleAverage_smul]
    apply circleAverage_mono (kernelIntegrable hw hf) (hc _)
    intro z hz
    rw [abs_one] at hz
    exact mul_le_mul_of_nonneg_right (unitUpper hz hw) (hn _ hz)

theorem extensionPositive (hw : w ∈ ball (0 : ℂ) 1)
    (hf : ContinuousOn f (sphere (0:ℂ) 1))
    (hn : ∀ z ∈ sphere (0:ℂ) 1, 0 ≤ f z) {p : ℂ}
    (hp : p ∈ sphere (0:ℂ) 1) (h0 : 0 < f p) : 0 < extension f w := by
  have ht := (extensionBoundary hp hf).eventually_const_lt h0
  haveI : (𝓝[ball 0 1] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0:ℂ) one_ne_zero]
    exact sphere_subset_closedBall hp)
  obtain ⟨z,hz,hz'⟩ := (ht.and (show ∀ᶠ z in 𝓝[ball 0 1] p, z ∈ ball 0 1 from self_mem_nhdsWithin)).exists
  have hp' := lt_of_lt_of_le hz (extensionBounds hz' hf hn).2
  have nz : ‖z‖ < 1 := by simpa using hz'
  have nw : ‖w‖ < 1 := by simpa using hw
  have pos (y : ℂ) : 0 < 1 + ‖y‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  have havg : 0 < circleAverage f 0 1 :=
    pos_of_mul_pos_right hp' (div_pos (pos z) (sub_pos.mpr nz)).le
  exact lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr nw) (pos _)) havg)
    (extensionBounds hw hf hn).1


open scoped Classical


open InnerProductSpace

structure UnitChart (X : Type*) [TopologicalSpace X] where
  e : OpenPartialHomeomorph X ℂ
  domain : closedBall (0:ℂ) 1 ⊆ e.target

namespace UnitChart
variable {X : Type*} [TopologicalSpace X] (d : UnitChart X)

def inside : Set X := d.e.source ∩ d.e ⁻¹' ball 0 1
def support : Set X := d.e.source ∩ d.e ⁻¹' closedBall 0 1

theorem inside_open : IsOpen d.inside :=
  d.e.isOpen_inter_preimage isOpen_ball

theorem support_eq : d.support = d.e.symm '' closedBall 0 1 := by
  ext x
  constructor
  · intro hx
    exact ⟨_,hx.2,d.e.left_inv hx.1⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨d.e.map_target (d.domain hz),by
      change d.e (d.e.symm z) ∈ closedBall 0 1
      rwa [d.e.right_inv (d.domain hz)]⟩

theorem boundary [T2Space X] {x : X} (hx : x ∈ frontier d.inside) :
    x ∈ d.e.source ∧ d.e x ∈ sphere 0 1 := by
  have hs : IsClosed d.support := by
    rw [d.support_eq]
    exact ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn
      (d.e.symm.continuousOn.mono d.domain)).isClosed
  have hsub : d.inside ⊆ d.support := by
    intro z hz
    exact ⟨hz.1,ball_subset_closedBall hz.2⟩
  have hm : x ∈ d.support := closure_minimal hsub hs hx.1
  refine ⟨hm.1,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hm.2) (le_of_not_gt ?_))⟩
  intro h
  exact hx.2 (d.inside_open.interior_eq.symm ▸ (show x ∈ d.inside from ⟨hm.1,h⟩))

theorem circleContinuous {v : X → ℝ} (hv : Continuous v) :
    ContinuousOn (v ∘ d.e.symm) (sphere 0 1) :=
  hv.comp_continuousOn (d.e.symm.continuousOn.mono (sphere_subset_closedBall.trans d.domain))

def weight (x : X) : ℝ :=
  if x ∈ d.inside then (1 - ‖d.e x‖)/(1 + ‖d.e x‖) else 0

def replace (v : X → ℝ) (x : X) : ℝ :=
  if x ∈ d.inside then extension (v ∘ d.e.symm) (d.e x) else v x

theorem weightContinuous [T2Space X] : Continuous d.weight := by
  have ha : Continuous (fun z : ℂ => (1-‖z‖)/(1+‖z‖)) :=
    (continuous_const.sub continuous_norm).div (continuous_const.add continuous_norm)
      (fun _ => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')
  unfold weight
  apply continuous_if
  · intro x hx
    obtain ⟨_,he⟩ := d.boundary hx
    have h : ‖d.e x‖ = 1 := by simpa using he
    simp [h]
  · intro x hx
    have hs : x ∈ d.e.source := by
      by_cases hi : x ∈ d.inside
      · exact hi.1
      · exact (d.boundary ⟨hx,fun h => hi (interior_subset h)⟩).1
    exact (ha.continuousAt.comp (d.e.continuousAt hs)).continuousWithinAt
  · exact continuousOn_const

theorem replaceContinuous [T2Space X] {v : X → ℝ} (hv : Continuous v) :
    Continuous (d.replace v) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hi : x ∈ d.inside
  · obtain ⟨F,hF,hre⟩ := extensionAnalytic (d.circleContinuous hv)
    have h : ContinuousAt (fun y => (F (d.e y)).re) x :=
      Complex.continuous_re.continuousAt.comp ((hF _ hi.2).continuousAt.comp
        (d.e.continuousAt hi.1))
    apply h.congr
    filter_upwards [d.inside_open.mem_nhds hi] with y hy
    rw [replace,if_pos hy,hre _ hy.2]
  by_cases hc : x ∈ closure d.inside
  · obtain ⟨hs,he⟩ := d.boundary ⟨hc,fun h => hi (interior_subset h)⟩
    have ht : Tendsto d.e (𝓝[d.inside] x) (𝓝[ball 0 1] (d.e x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(d.e.continuousAt hs).tendsto.mono_left nhdsWithin_le_nhds,
        (show ∀ᶠ y in 𝓝[d.inside] x, y ∈ d.inside from self_mem_nhdsWithin).mono fun _ h => h.2⟩
    have hb := (extensionBoundary he (d.circleContinuous hv)).comp ht
    rw [Function.comp_apply,d.e.left_inv hs] at hb
    apply tendsto_def.mpr
    intro U hu
    rw [replace,if_neg hi] at hu
    have h' : ∀ᶠ y in 𝓝[d.inside] x, extension (v ∘ d.e.symm) (d.e y) ∈ U := hb hu
    filter_upwards [eventually_nhdsWithin_iff.mp h',hv.continuousAt.tendsto.eventually hu] with y hy hy'
    change d.replace v y ∈ U
    unfold replace
    split
    · exact hy ‹_›
    · exact hy'
  · apply hv.continuousAt.congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    rw [replace,if_neg (fun h => hy (subset_closure h))]

def avg : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun v := circleAverage (v ∘ d.e.symm) 0 1
  map_add' u v := circleAverage_add
    ((d.circleContinuous u.continuous).circleIntegrable zero_le_one)
    ((d.circleContinuous v.continuous).circleIntegrable zero_le_one)
  map_smul' a v := circleAverage_smul (a := a) (f := v ∘ d.e.symm)

theorem avgOne : d.avg 1 = 1 := circleAverage_const (1:ℝ) 0 1

theorem avgNonneg (v : C(X,ℝ)) (hv : 0 ≤ v) : 0 ≤ d.avg v :=
  circleAverage_nonneg_of_nonneg (fun z _ => hv (d.e.symm z))

variable [T2Space X]

def R : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun v := ⟨d.replace v,d.replaceContinuous v.continuous⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro x
    change d.replace (u+v) x = d.replace u x + d.replace v x
    unfold replace
    split
    · rename_i hx
      have h := circleAverage_add (kernelIntegrable hx.2 (d.circleContinuous u.continuous))
        (kernelIntegrable hx.2 (d.circleContinuous v.continuous))
      unfold extension
      rw [← h]
      apply congrArg (fun f => circleAverage f 0 1)
      funext z
      exact mul_add _ _ _
    · rfl
  map_smul' a v := by
    apply ContinuousMap.ext
    intro x
    change d.replace (a • v) x = a * d.replace v x
    unfold replace
    split
    · rename_i hx
      unfold extension
      rw [← smul_eq_mul,← circleAverage_smul]
      apply congrArg (fun f => circleAverage f 0 1)
      funext z
      exact mul_left_comm _ _ _
    · rfl

theorem R_inside (v : C(X,ℝ)) {x : X} (hx : x ∈ d.inside) :
    d.R v x = extension (v ∘ d.e.symm) (d.e x) := if_pos hx

theorem R_outside (v : C(X,ℝ)) {x : X} (hx : x ∉ d.inside) :
    d.R v x = v x := if_neg hx

theorem R_one : d.R 1 = 1 := by
  apply ContinuousMap.ext
  intro x
  by_cases h : x ∈ d.inside
  · rw [R_inside _ _ h]
    exact (harmonicContOnCl_const (c := (1:ℝ))).circleAverage_poissonKernel_smul h.2
  · exact d.R_outside _ h

theorem R_monotone : Monotone d.R := by
  intro u v h x
  change d.R u x ≤ d.R v x
  by_cases hx : x ∈ d.inside
  · rw [R_inside _ _ hx,R_inside _ _ hx]
    exact extensionMono hx.2 (d.circleContinuous u.continuous)
      (d.circleContinuous v.continuous) (fun z _ => h (d.e.symm z))
  · rw [R_outside _ _ hx,R_outside _ _ hx]; exact h x

theorem R_pos (v : C(X,ℝ)) (hv : 0 ≤ v)
    {x : X} (hx : x ∈ frontier d.inside) (h : 0 < v x)
    {y : X} (hy : y ∈ d.inside) : 0 < d.R v y := by
  obtain ⟨hs,he⟩ := d.boundary hx
  rw [R_inside _ _ hy]
  apply extensionPositive hy.2 (d.circleContinuous v.continuous)
    (fun z _ => hv (d.e.symm z)) he
  rw [Function.comp_apply,d.e.left_inv hs]
  exact h

theorem harnackWeight :
    ∃ b : C(X,ℝ), 0 ≤ b ∧ (∀ x ∈ d.inside, 0 < b x) ∧
      ∀ v, 0 ≤ v → d.avg v • b ≤ d.R v := by
  have h (x) (hx : x ∈ d.inside) : 0 < d.weight x := by
    have he : ‖d.e x‖ < 1 := by simpa using hx.2
    rw [weight,if_pos hx]
    exact div_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))
  refine ⟨⟨d.weight,d.weightContinuous⟩,?_,h,?_⟩
  · intro x
    change 0 ≤ d.weight x
    by_cases hx : x ∈ d.inside
    · exact (h x hx).le
    · rw [weight,if_neg hx]
  · intro v hv x
    change d.avg v * d.weight x ≤ d.R v x
    by_cases hx : x ∈ d.inside
    · rw [weight,if_pos hx,mul_comm,R_inside _ _ hx]
      exact (extensionBounds hx.2 (d.circleContinuous v.continuous)
        (fun z _ => hv (d.e.symm z))).1
    · rw [weight,if_neg hx,mul_zero,R_outside _ _ hx]
      exact hv _


/-- Li–Sheng, Nonlinear harmonic bundles, Theorem 6.32, line 2851.
The Poisson replacement on a coordinate disk is a genuine continuous
linear replacement with the boundary, mean, positivity and Harnack
properties needed for simultaneous affine correction. -/
theorem poissonReplacement :
    d.R 1 = 1 ∧ Monotone d.R ∧
    (∀ x ∉ d.inside, ∀ v, d.R v x = v x) ∧
    (∀ v, 0 ≤ v → ∀ x ∈ frontier d.inside, 0 < v x → ∀ y ∈ d.inside, 0 < d.R v y) ∧
    d.avg 1 = 1 ∧ (∀ v, 0 ≤ v → 0 ≤ d.avg v) ∧
    (∃ b : C(X,ℝ), 0 ≤ b ∧ (∀ x ∈ d.inside, 0 < b x) ∧
      ∀ v, 0 ≤ v → d.avg v • b ≤ d.R v) ∧
    ∀ v : C(X,ℝ), ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧
      ∀ x ∈ d.inside, d.R v x = (F (d.e x)).re := by
  refine ⟨d.R_one,d.R_monotone,(fun _ h v => d.R_outside v h),
    (fun v hv _ hx h _ hy => d.R_pos v hv hx h hy),d.avgOne,d.avgNonneg,d.harnackWeight,?_⟩
  intro v
  obtain ⟨F,hF,he⟩ := extensionAnalytic (d.circleContinuous v.continuous)
  exact ⟨F,hF,fun x hx => (d.R_inside v hx).trans (he _ hx.2)⟩

end UnitChart

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
