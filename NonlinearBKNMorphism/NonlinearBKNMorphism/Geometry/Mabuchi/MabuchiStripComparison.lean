import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiStripHessian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

/- This is the one-dimensional second derivative test also used in
GeodesicPotentialLift, now applied to joint time-space directions. -/
private lemma smooth_differential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
  exact hf.fderiv_right (by simp)

private def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s) ∧
    HasDerivAt f a 0 ∧ HasDerivAt (deriv f) b 0

private lemma jet_const (c : ℝ) : Jet (fun _ => c) 0 0 := by
  refine ⟨Eventually.of_forall (fun t => (hasDerivAt_const t c).differentiableAt),
    hasDerivAt_const _ _,?_⟩
  apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => (hasDerivAt_const t c).deriv)

private lemma jet_id : Jet (fun t => t) 1 0 := by
  refine ⟨Eventually.of_forall (fun t => (hasDerivAt_id' t).differentiableAt),
    hasDerivAt_id' _,?_⟩
  apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => (hasDerivAt_id' t).deriv)

private lemma jet_add {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  refine ⟨?_,hf.2.1.add hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.add hu
  · apply (hf.2.2.add hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.add hu.hasDerivAt).deriv

private lemma jet_sub {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t - g t) (a-c) (b-d) := by
  refine ⟨?_,hf.2.1.sub hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.sub hu
  · apply (hf.2.2.sub hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.sub hu.hasDerivAt).deriv

private lemma jet_mul {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t * g t) (a*g 0 + f 0*c)
      ((b*g 0 + a*c) + (a*c + f 0*d)) := by
  refine ⟨?_,hf.2.1.mul hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.mul hu
  · have h := (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)
    rw [hf.2.1.deriv,hg.2.1.deriv] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.mul hu.hasDerivAt).deriv

private lemma jet_min {f : ℝ → ℝ} {a b : ℝ} (h : Jet f a b)
    (hm : IsLocalMin f 0) : a = 0 ∧ 0 ≤ b := by
  have ha : a = 0 := hm.hasDerivAt_eq_zero h.2.1
  refine ⟨ha,?_⟩
  by_contra hn
  have hb : b < 0 := lt_of_not_ge hn
  have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      s⁻¹ • (deriv f (0+s) - deriv f 0) < 0 :=
    (hasDerivAt_iff_tendsto_slope_zero.mp h.2.2) (Iio_mem_nhds hb)
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → s⁻¹ * deriv f s < 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp ht] with s hs
    intro hs0
    simpa only [zero_add,h.2.1.deriv,ha,sub_zero,smul_eq_mul] using hs hs0
  have hm' : ∀ᶠ s in 𝓝 (0 : ℝ), f 0 ≤ f s := hm
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hp.and (hm'.and h.1))
  have good (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (r/2)) :
      (s ≠ 0 → s⁻¹ * deriv f s < 0) ∧ f 0 ≤ f s ∧ DifferentiableAt ℝ f s := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith [hs.2]
  have hr' : (0 : ℝ) < r/2 := by linarith
  have hc : ContinuousOn f (Set.Icc (0 : ℝ) (r/2)) := by
    intro s hs
    exact (good s hs).2.2.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) (r/2)) := by
    intro s hs
    exact (good s ⟨hs.1.le,hs.2.le⟩).2.2.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hr' hc hd
  have hinc := (good (r/2) ⟨hr'.le,le_rfl⟩).2.1
  have hdn : 0 ≤ deriv f s := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr hinc) (by linarith)
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hs.1.le) hdn))
    ((good s ⟨hs.1.le,hs.2.le⟩).1 hs.1.ne')

private lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  have h := (hasDerivAt_id' t).smul_const v
  rw [one_smul] at h
  exact h.const_add x

private lemma line_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f D)
    {x : E} (hx : x ∈ D) (v : E) :
    Jet (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v)
      (fderiv ℝ (fderiv ℝ f) x v v) := by
  let L := fun t : ℝ => x + t • v
  have h0 : L 0 = x := by simp [L]
  have hl : HasDerivAt L v 0 := line_deriv x v 0
  have ht : Tendsto L (𝓝 0) (𝓝 x) := by
    rw [← h0]
    exact hl.continuousAt
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ D := ht (hD.mem_nhds hx)
  have hd (t : ℝ) (h : L t ∈ D) :
      HasDerivAt (fun s => f (L s)) (fderiv ℝ f (L t) v) t :=
    ((hf.contDiffAt (hD.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (line_deriv x v t)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hn] with t h
    exact (hd t h).differentiableAt
  · have h := hd 0 (by rw [h0]; exact hx)
    rw [h0] at h
    exact h
  · have hdg : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (smooth_differential (hf.contDiffAt (hD.mem_nhds hx))).differentiableAt (by simp)
    have hbase : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (L 0) := by
      rw [h0]
      exact hdg.hasFDerivAt
    have hline := hbase.comp_hasDerivAt 0 hl
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hh : HasDerivAt (fun t => fderiv ℝ f (L t) v)
        (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt 0 hline
    apply hh.congr_of_eventuallyEq
    filter_upwards [hn] with t h
    exact (hd t h).deriv


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    {K : KahlerReference n Y} {u v w U V W : ℝ → Y → ℝ}

/-- The comparison function is nonnegative at both endpoints when the
boundary data agree. -/
def comparison (u U : ℝ → Y → ℝ) (e t : ℝ) (y : Y) :=
  U t y - u t y + e * (t * (1 - t))

private lemma profile_line (h : Joint n u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (y : Y) (d : Strip n) :
    let q := (t,chrt n y y)
    Jet (fun s : ℝ => profile n u y (q + s • d))
      (fderiv ℝ (profile n u y) q d) (hess (profile n u y) q d d) := by
  intro q
  let S := Ioo (0 : ℝ) 1 ×ˢ (chrt n y).target
  have hs : IsOpen S := isOpen_Ioo.prod (chrt n y).open_target
  have hf : ContDiffOn ℝ ∞ (profile n u y) S :=
    (h y).mono (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2⟩)
  exact line_jet hs hf (show q ∈ S from
    ⟨ht,(chrt n y).map_source (mem_chart_source _ _)⟩) d

private lemma comparison_hessian (h : Joint n u) (H : Joint n U)
    {t e : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : Y)
    (hmin : ∀ s ∈ times, ∀ z : Y, comparison u U e t y ≤ comparison u U e s z)
    (d : Strip n) :
    let q := (t,chrt n y y)
    hess (profile n u y) q d d + 2 * e * d.1^2 ≤ hess (profile n U y) q d d := by
  intro q
  let L := fun s : ℝ => q + s • d
  have hj : Jet (fun s : ℝ => (L s).1) d.1 0 := by
    have hl := jet_add (jet_const t) (jet_mul jet_id (jet_const d.1))
    simpa only [L,q,Prod.fst_add,Prod.smul_fst,smul_eq_mul,one_mul,zero_mul,
      mul_zero,add_zero,zero_add] using hl
  have hb := jet_mul (jet_const e) (jet_mul hj (jet_sub (jet_const 1) hj))
  have hjoint := jet_add (jet_sub (profile_line H ht y d) (profile_line h ht y d)) hb
  have hm : IsLocalMin (fun s => comparison u U e (L s).1 ((chrt n y).symm (L s).2)) 0 := by
    have hL : Tendsto (fun s => (L s).1) (𝓝 0) (𝓝 t) := by
      have hh := (line_deriv q d 0).continuousAt.fst
      simpa only [L,zero_smul,add_zero] using hh.tendsto
    have he : comparison u U e (L 0).1 ((chrt n y).symm (L 0).2) =
        comparison u U e t y := by
      simp only [L,q,zero_smul,add_zero,(chrt n y).left_inv (mem_chart_source _ _)]
    change ∀ᶠ s in 𝓝 (0 : ℝ), comparison u U e (L 0).1 ((chrt n y).symm (L 0).2) ≤
      comparison u U e (L s).1 ((chrt n y).symm (L s).2)
    rw [he]
    filter_upwards [hL (Icc_mem_nhds ht.1 ht.2)] with s hs
    exact hmin _ hs _
  have hh := (jet_min hjoint hm).2
  simp only [zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub] at hh
  linarith only [hh]

private lemma no_interior_min (h : SegmentSolution K u v w)
    (H : SegmentSolution K U V W) {t e : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (y : Y) (hm : ∀ s ∈ times, ∀ z : Y, comparison u U e t y ≤ comparison u U e s z) :
    False := by
  obtain ⟨x,hx⟩ := (stripQuadratic_nonneg_null H ht y).2
  have hy := (stripQuadratic_nonneg_null h ht y).1 x
  have h₁ := comparison_hessian h.smooth H.smooth ht y hm (tilt x)
  have h₂ := comparison_hessian h.smooth H.smooth ht y hm (alongSpace (Complex.I • x))
  have h3 : (tilt x).1 = 2 := by simp [tilt,alongTime,alongSpace]
  have h4 : (alongSpace (Complex.I • x)).1 = 0 := rfl
  dsimp only [stripQuadratic] at hx hy
  dsimp only at h₁ h₂
  rw [h3] at h₁
  rw [h4] at h₂
  linarith only [he,h₁,h₂,hx,hy]

lemma joint_continuous (h : Joint n u) :
    Continuous (fun q : Seg × Y => u q.1.val q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let c := chrt n q.2
  have hs : q.2 ∈ c.source := mem_chart_source _ _
  let r := fun p : Seg × Y => (p.1.val, c p.2)
  have hr : Tendsto r (𝓝 q) (𝓝 (r q)) :=
    ((continuous_subtype_val.comp continuous_fst).continuousAt).prodMk_nhds
      ((c.continuousAt hs).comp continuousAt_snd)
  have ht : Tendsto r (𝓝 q) (𝓝[times ×ˢ c.target] (r q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr,?_⟩
    filter_upwards [continuousAt_snd (c.open_source.mem_nhds hs)] with p hp
    exact ⟨p.1.property,c.map_source hp⟩
  have hu : Tendsto (profile n u q.2 ∘ r) (𝓝 q) (𝓝 (profile n u q.2 (r q))) :=
    ((h q.2).continuousOn (r q) ⟨q.1.property,c.map_source hs⟩).tendsto.comp ht
  have he : (fun p : Seg × Y => u p.1.val p.2) =ᶠ[𝓝 q] profile n u q.2 ∘ r := by
    filter_upwards [continuousAt_snd (c.open_source.mem_nhds hs)] with p hp
    exact congrArg (u p.1.val) (c.left_inv hp).symm
  exact (show ContinuousAt (profile n u q.2 ∘ r) q from hu).congr_of_eventuallyEq he

variable [CompactSpace Y]

/-- Comparison on the entire closed strip. The penalty can be chosen
directly from the size of a putative violation at one point. -/
theorem comparison_of_boundary (h : SegmentSolution K u v w)
    (H : SegmentSolution K U V W) (h0 : ∀ y, u 0 y ≤ U 0 y) (h1 : ∀ y, u 1 y ≤ U 1 y)
    (s : Seg) (x : Y) : u s.val x ≤ U s.val x := by
  by_contra! he
  let e := u s.val x - U s.val x
  have he' : 0 < e := sub_pos.mpr he
  let F := fun q : Seg × Y => comparison u U e q.1.val q.2
  have hc : Continuous F := by
    have ht : Continuous (fun q : Seg × Y => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((joint_continuous H.smooth).sub (joint_continuous h.smooth)).add
      (continuous_const.mul (ht.mul (continuous_const.sub ht)))
  have hn : F (s,x) < 0 := by
    have ha : s.val * (1 - s.val) < 1 := by nlinarith [sq_nonneg (s.val - 1/2)]
    have ht : e * (s.val * (1 - s.val)) < e := mul_lt_of_lt_one_right he' ha
    change U s.val x - u s.val x + e * (s.val * (1 - s.val)) < 0
    linarith only [show e = u s.val x - U s.val x from rfl,ht]
  obtain ⟨⟨t,y⟩,_,hm⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Seg × Y)).Nonempty from ⟨(s,x),mem_univ _⟩) hc.continuousOn
  have hy : comparison u U e t.val y < 0 := lt_of_le_of_lt (hm (mem_univ (s,x))) hn
  have ht : t.val ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
    · intro hh
      simp only [comparison,← hh,zero_mul,mul_zero,add_zero] at hy
      exact (sub_nonneg.mpr (h0 y)).not_gt hy
    · intro hh
      simp only [comparison,hh,sub_self,mul_zero,add_zero] at hy
      exact (sub_nonneg.mpr (h1 y)).not_gt hy
  exact no_interior_min h H ht he' y fun r hr z => hm (mem_univ (⟨r,hr⟩,z))

theorem segment_solution_unique (h : SegmentSolution K u v w)
    (H : SegmentSolution K U V W) (h0 : u 0 = U 0) (h1 : u 1 = U 1)
    (t : Seg) : u t.val = U t.val := by
  funext x
  exact le_antisymm
    (comparison_of_boundary h H (fun y => (congrFun h0 y).le) (fun y => (congrFun h1 y).le) t x)
    (comparison_of_boundary H h (fun y => (congrFun h0 y).ge) (fun y => (congrFun h1 y).ge) t x)

/- To remove any dependence on endpoint representatives we also need the
local constancy of a pluriharmonic difference. The disk argument below
is adapted from the private endpoint calculation in GeodesicPotentialLift. -/
private lemma jet_change {f : ℝ → ℝ} {a b c d : ℝ}
    (h : Jet f a b) (ha : a = c) (hb : b = d) : Jet f c d := by
  rw [← ha, ← hb]
  exact h

private def CircleJet (g : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ a b c d : ℝ, Jet (fun t : ℝ => g (z + t • z)) a b ∧
    Jet (fun t : ℝ => g (z + t • (Complex.I*z))) c d ∧ b+d = 0

private lemma norm_coords (z : ℂ) :
    ‖z‖^2 = z.re*z.re + z.im*z.im :=
  (Complex.sq_norm z).trans (Complex.normSq_apply z)

private lemma radial_jet (z : ℂ) :
    Jet (fun t : ℝ => ‖z + t • z‖^2) (2*‖z‖^2) (2*‖z‖^2) := by
  have he : (fun t : ℝ => ‖z + t • z‖^2) =
      fun t => ((1+t)*(1+t))*‖z‖^2 := by
    funext t
    simp only [norm_coords,Complex.real_smul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  have h := jet_add (jet_const 1) jet_id
  exact jet_change (jet_mul (jet_mul h h) (jet_const (‖z‖^2))) (by ring) (by ring)

private lemma angular_jet (z : ℂ) :
    Jet (fun t : ℝ => ‖z + t • (Complex.I*z)‖^2) 0 (2*‖z‖^2) := by
  have he : (fun t : ℝ => ‖z + t • (Complex.I*z)‖^2) =
      fun t => (1+t*t)*‖z‖^2 := by
    funext t
    simp only [norm_coords,Complex.real_smul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [he]
  have h := jet_add (jet_const 1) (jet_mul jet_id jet_id)
  exact jet_change (jet_mul h (jet_const (‖z‖^2))) (by ring) (by ring)

private lemma no_annular_min {g : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hg : 0 < g z) (hj : CircleJet g z)
    (hm : IsLocalMin (fun w : ℂ => ‖w‖^2 * g w) z) : False := by
  obtain ⟨a,b,c,d,hr,hi,hs⟩ := hj
  have hline (v : ℂ) :
      IsLocalMin (fun t : ℝ => ‖z+t • v‖^2 * g (z+t • v)) 0 := by
    have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
      simpa using (line_deriv z v 0).continuousAt.tendsto
    have h : ∀ᶠ w in 𝓝 z, ‖z‖^2 * g z ≤ ‖w‖^2 * g w := hm
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖z+(0 : ℝ) • v‖^2 * g (z+(0 : ℝ) • v) ≤ ‖z+t • v‖^2 * g (z+t • v)
    simpa only [zero_smul,add_zero] using ht.eventually h
  obtain ⟨h1,h2⟩ := jet_min (jet_mul (radial_jet z) hr) (hline z)
  have h3 := (jet_min (jet_mul (angular_jet z) hi) (hline (Complex.I*z))).2
  have h4 : ‖z‖^2*b + ‖z‖^2*d = 0 := by rw [← mul_add,hs,mul_zero]
  have h5 : 0 < ‖z‖^2 * g z := mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hg
  simp only [zero_smul,add_zero,zero_mul,zero_add,mul_assoc] at h1 h2 h3
  linarith only [h1,h2,h3,h4,h5]

private lemma disk_principle (g : ℂ → ℝ)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 2 → ContinuousAt g z)
    (hn : ∀ z : ℂ, ‖z‖ ≤ 2 → 0 ≤ g z)
    (h1 : g 1 = 0) (hj : ∀ z : ℂ, ‖z‖ ≤ 2 → CircleJet g z) : g 0 = 0 := by
  by_contra he
  have h0 : 0 < g 0 := lt_of_le_of_ne (hn 0 (by norm_num)) (Ne.symm he)
  have hu : {z : ℂ | g 0/2 < g z} ∈ 𝓝 (0 : ℂ) :=
    hc 0 (by norm_num) (Ioi_mem_nhds (by linarith : g 0/2 < g 0))
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hu
  let d := min (r/2) (1/2 : ℝ)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hdr : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : d ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  let ε := d^2 * (g 0/2)
  have hε : 0 < ε := mul_pos (pow_pos hd 2) (by linarith)
  let S := Metric.closedBall (0 : ℂ) 2 ∩ {z : ℂ | d ≤ ‖z‖}
  have hk : IsCompact (Metric.closedBall (0 : ℂ) 2) :=
    isCompact_closedBall (0 : ℂ) 2
  have hclosed : IsClosed {z : ℂ | d ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hs : IsCompact S :=
    hk.of_isClosed_subset (hk.isClosed.inter hclosed) Set.inter_subset_left
  have hone : (1 : ℂ) ∈ S := by
    refine ⟨by norm_num [Metric.mem_closedBall],?_⟩
    change d ≤ ‖(1 : ℂ)‖
    simpa using hd1
  let F := fun z : ℂ => ‖z‖^2 * (g z + ε)
  have hF : ContinuousOn F S := by
    intro z hz
    have hb : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hz.1
    exact ((continuous_norm.pow 2).continuousAt.mul
      ((hc z hb).add continuousAt_const)).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn ⟨1,hone⟩ hF
  have hbound : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hz.1
  have hzn := hn z hbound
  have hmin : ‖z‖^2 * (g z + ε) ≤ ε := by
    have h : F z ≤ F 1 := hm hone
    simpa [F,h1] using h
  have hout : ‖z‖ < 2 := by
    by_contra h
    have heq := le_antisymm hbound (le_of_not_gt h)
    rw [heq] at hmin
    linarith
  have hin : d < ‖z‖ := by
    by_contra h
    have heq : ‖z‖ = d := le_antisymm (le_of_not_gt h) hz.2
    rw [heq] at hmin
    have hzball : z ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball,heq] using hdr
    have hg : g 0/2 < g z := hrb hzball
    have hlt : ε < d^2 * (g z + ε) :=
      mul_lt_mul_of_pos_left (by linarith : g 0/2 < g z + ε) (pow_pos hd 2)
    exact (not_lt_of_ge hmin) hlt
  have hloc : IsLocalMin F z := by
    have hball : Metric.ball (0 : ℂ) 2 ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hout)
    have hinner : {w : ℂ | d < ‖w‖} ∈ 𝓝 z :=
      continuous_norm.continuousAt (Ioi_mem_nhds hin)
    change ∀ᶠ w in 𝓝 z, F z ≤ F w
    filter_upwards [hball,hinner] with w hw hi
    exact hm ⟨Metric.ball_subset_closedBall hw,(show d < ‖w‖ from hi).le⟩
  have hjet : CircleJet (fun w => g w + ε) z := by
    obtain ⟨a,b,c,e,hj1,hj2,hsum⟩ := hj z hbound
    exact ⟨_,_,_,_,jet_add hj1 (jet_const ε),jet_add hj2 (jet_const ε),by linarith⟩
  exact no_annular_min (norm_pos_iff.mp (lt_trans hd hin))
    (show 0 < g z + ε by linarith) hjet hloc

private def Hess (f : Coord n → ℝ) (z : Coord n) : Bilinear n :=
  fderiv ℝ (fderiv ℝ f) z

private def SameTrace (f g : Coord n → ℝ) (x : Coord n) : Prop :=
  ∀ v : Coord n, Hess f x v v + Hess f x (Complex.I • v) (Complex.I • v) =
    Hess g x v v + Hess g x (Complex.I • v) (Complex.I • v)

private lemma circle_jet {D : Set (Coord n)} (hD : IsOpen D)
    {f g : Coord n → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (a v : Coord n) (z : ℂ) (m : ℝ) (hz : a+z • v ∈ D)
    (htrace : SameTrace f g (a+z • v)) :
    CircleJet (fun w : ℂ => m - (f (a+w • v) - g (a+w • v))) z := by
  have hl (F : Coord n → ℝ) (hF : ContDiffOn ℝ ∞ F D) (w : ℂ) :
      Jet (fun t : ℝ => F (a+(z+t • w) • v))
        (fderiv ℝ F (a+z • v) (w • v)) (Hess F (a+z • v) (w • v) (w • v)) := by
    have he : (fun t : ℝ => F (a+(z+t • w) • v)) =
        fun t : ℝ => F ((a+z • v)+t • (w • v)) := by
      funext t
      rw [add_smul,smul_assoc,add_assoc]
    rw [he]
    exact line_jet hD hF hz (w • v)
  refine ⟨_,_,_,_,jet_sub (jet_const m) (jet_sub (hl f hf z) (hl g hg z)),
    jet_sub (jet_const m) (jet_sub (hl f hf (Complex.I*z)) (hl g hg (Complex.I*z))),?_⟩
  simp only [mul_smul]
  linarith only [htrace (z • v)]

private lemma local_max_flat {D : Set (Coord n)} (hD : IsOpen D)
    {f g : Coord n → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (htrace : ∀ z ∈ D, SameTrace f g z) (x : Coord n)
    (hm : ∀ᶠ z in 𝓝 x, z ∈ D ∧ f z - g z ≤ f x - g x) :
    ∀ᶠ a in 𝓝 x, f a - g a = f x - g x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hm
  filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < r/4)] with a ha
  have had : dist a x < r/4 := ha
  let L := fun z : ℂ => a + z • (x-a)
  have hc : Continuous L := by unfold L; fun_prop
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 2) :
      L z ∈ D ∧ f (L z) - g (L z) ≤ f x - g x := by
    apply hsub
    rw [Metric.mem_ball]
    calc
      dist (L z) x ≤ dist (L z) a + dist a x := dist_triangle _ _ _
      _ = ‖z • (x-a)‖ + dist a x := by
        dsimp only [L]
        rw [dist_eq_norm (a + z • (x-a)) a,add_sub_cancel_left]
      _ ≤ 2 * dist a x + dist a x := by
        rw [norm_smul,← dist_eq_norm,dist_comm x a]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hz dist_nonneg) _
      _ < r := by linarith
  let G := fun z : ℂ => (f x-g x) - (f (L z)-g (L z))
  have hGc : ∀ z : ℂ, ‖z‖ ≤ 2 → ContinuousAt G z := by
    intro z hz
    have hn := hD.mem_nhds (hbound z hz).1
    exact continuousAt_const.sub
      (((hf.continuousOn.continuousAt hn).comp hc.continuousAt).sub
       ((hg.continuousOn.continuousAt hn).comp hc.continuousAt))
  have hGn : ∀ z : ℂ, ‖z‖ ≤ 2 → 0 ≤ G z :=
    fun z hz => sub_nonneg.mpr (hbound z hz).2
  have hL : L 1 = x := by
    dsimp only [L]
    rw [one_smul,add_comm,sub_add_cancel]
  have hG1 : G 1 = 0 := by simp only [G,hL,sub_self]
  have hGj : ∀ z : ℂ, ‖z‖ ≤ 2 → CircleJet G z := by
    intro z hz
    exact circle_jet hD hf hg a (x-a) z (f x-g x) (hbound z hz).1
      (htrace _ (hbound z hz).1)
  have he := disk_principle G hGc hGn hG1 hGj
  have he' : (f x-g x) - (f a-g a) = 0 := by simpa [G,L] using he
  exact (sub_eq_zero.mp he').symm

private lemma component_open (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord d) M] (x : M) : IsOpen (connectedComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := chrt d p
  have hs : p ∈ e.source := mem_chart_source (Coord d) p
  have ht := e.open_target.mem_nhds (e.map_source hs)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
  let B := Metric.ball (e p) r
  have hb : IsPreconnected (e.symm '' B) :=
    (convex_ball (e p) r).isPreconnected.image e.symm
      (e.symm.continuousOn.mono hsub)
  have hpB : p ∈ e.symm '' B := ⟨e p,Metric.mem_ball_self hr,e.left_inv hs⟩
  have hB : e.symm '' B ⊆ connectedComponent p := hb.subset_connectedComponent hpB
  have he : connectedComponent x = connectedComponent p := connectedComponent_eq hp
  rw [he]
  filter_upwards [e.open_source.mem_nhds hs,
    e.continuousAt hs (Metric.ball_mem_nhds (e p) hr)] with y hy hy'
  exact hB ⟨e y,hy',e.left_inv hy⟩

/-- On a compact manifold, potentials giving the same Kähler form
    differ by a locally constant real function. -/
theorem same_form_local (K : KahlerReference n Y)
    {a b : Y → ℝ} (ha : Smooth n a) (hb : Smooth n b)
    (he : ∀ p z, z ∈ (chrt n p).target → kahlerAt K a p z = kahlerAt K b p z) :
    LocallyScalar (fun y => a y-b y) := by
  have htrace (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
      SameTrace (a ∘ (chrt n p).symm) (b ∘ (chrt n p).symm) z := by
    intro v
    have h := congrArg (fun A : Bilinear n => A v (Complex.I • v)) (he p z hz)
    change kahlerAt K a p z v (Complex.I • v) = kahlerAt K b p z v (Complex.I • v) at h
    rw [kahlerAt_diag,kahlerAt_diag] at h
    dsimp only [Hess] at *
    linarith only [h]
  intro x
  let C := connectedComponent x
  have hxo : x ∈ C := mem_connectedComponent
  have hco : IsOpen C := component_open n x
  have hck : IsCompact C := isClosed_connectedComponent.isCompact
  let g := fun y => a y-b y
  have hg : Continuous g := ha.1.sub hb.1
  obtain ⟨p,hp,hm⟩ := hck.exists_isMaxOn ⟨x,hxo⟩ hg.continuousOn
  let U := C ∩ {w | g w = g p}
  have hop : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyc : y ∈ C := hy.1
    have hye : g y = g p := hy.2
    let e := chrt n y
    have hs : y ∈ e.source := mem_chart_source (Coord n) y
    have ht := e.map_source hs
    have hcn : C ∈ 𝓝 (e.symm (e y)) := by
      rw [e.left_inv hs]
      exact hco.mem_nhds hyc
    have hnear : ∀ᶠ z in 𝓝 (e y), z ∈ e.target ∧
        (a ∘ e.symm) z - (b ∘ e.symm) z ≤
          (a ∘ e.symm) (e y) - (b ∘ e.symm) (e y) := by
      filter_upwards [e.open_target.mem_nhds ht,e.symm.continuousAt ht hcn] with z hz hw
      refine ⟨hz,?_⟩
      change g (e.symm z) ≤ g (e.symm (e y))
      rw [e.left_inv hs,hye]
      exact hm hw
    have hflat := local_max_flat e.open_target (ha.2 y) (hb.2 y)
      (htrace y) (e y) hnear
    have hpre := (e.continuousAt hs).tendsto.eventually hflat
    filter_upwards [hco.mem_nhds hyc,e.open_source.mem_nhds hs,hpre] with w hw hws hwf
    refine ⟨hw,?_⟩
    change g w = g p
    change g (e.symm (e w)) = g (e.symm (e y)) at hwf
    rw [e.left_inv hws,e.left_inv hs] at hwf
    exact hwf.trans hye
  have hall : ∀ y ∈ C, g y = g p := by
    intro y hy
    by_contra hn
    let V := {w | g w ≠ g p}
    have hv : IsOpen V :=
      (isClosed_eq hg (show Continuous (fun _ : Y => g p) from continuous_const)).isOpen_compl
    have huv : C ⊆ U ∪ V := by
      intro w hw
      by_cases h : g w = g p
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr h
    have hconn : IsPreconnected C := isPreconnected_connectedComponent
    obtain ⟨w,hw⟩ := hconn U V hop hv huv ⟨p,hp,hp,rfl⟩ ⟨y,hy,hn⟩
    exact hw.2.2 hw.2.1.2
  filter_upwards [hco.mem_nhds hxo] with y hy
  exact (hall y hy).trans (hall x hxo).symm
end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
