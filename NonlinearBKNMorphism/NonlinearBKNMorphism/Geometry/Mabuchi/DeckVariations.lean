import NonlinearBKNMorphism.Geometry.Mabuchi.CovariantTrace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
Li–Sheng, arXiv 2602.13838v3, §5, equivariant energy functional and
Proposition 5.27. Local deformations are cut off in the base and
transported over disjoint sheets. The integrated first variation then
detects the pairing with the tension at each point separately.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi.Equivariant

/-! Compact parameter estimates. Joint smoothness in the finite-dimensional
charts gives smooth dependence in the uniform norm on the compact fiber.
The same estimate differentiates the compactly supported energy difference. -/

namespace Families

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma estimate {f : E → X} {a t : E} {r ε : ℝ} (hr : 0 < r)
    (L : E →L[ℝ] X)
    (h : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z - L‖ ≤ ε)
    (ht : t ∈ Metric.ball a r) :
    ‖f t - f a - L (t-a)‖ ≤ ε * ‖t-a‖ := by
  let g := fun z => f z - L z
  have hg (z : E) (hz : z ∈ Metric.ball a r) :
      HasFDerivAt g (fderiv ℝ f z - L) z :=
    (h z hz).1.hasFDerivAt.sub L.hasFDerivAt
  have hb := (convex_ball a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hg z hz).hasFDerivWithinAt) (fun z hz => (h z hz).2)
    (Metric.mem_ball_self hr) ht
  have he : g t - g a = f t - f a - L (t-a) := by
    simp only [g,map_sub]
    abel
  rwa [he] at hb

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

def pack (f : Y → X) : C(Y,X) := if h : Continuous f then ⟨f,h⟩ else 0

lemma pack_apply {f : Y → X} (h : Continuous f) (y : Y) : pack f y = f y := by
  rw [pack, dif_pos h]
  rfl

def boundedLinear (T : E →ₗ[ℝ] X) (c : ℝ)
    (h : ∀ v : E, ‖T v‖ ≤ c * ‖v‖) : E →L[ℝ] X :=
  T.mkContinuous c h

private def assemble : C(Y,E →L[ℝ] X) →L[ℝ] E →L[ℝ] C(Y,X) := by
  let ev (g : C(Y,E →L[ℝ] X)) (v : E) : C(Y,X) :=
    ⟨fun y => g y v, g.continuous.clm_apply continuous_const⟩
  have bound (g : C(Y,E →L[ℝ] X)) (v : E) : ‖ev g v‖ ≤ ‖g‖ * ‖v‖ := by
    have hpos : 0 ≤ ‖g‖ * ‖v‖ := mul_nonneg (norm_nonneg g) (norm_nonneg v)
    refine (ContinuousMap.norm_le (ev g v) hpos).mpr ?_
    intro y
    exact (g y).le_of_opNorm_le (g.norm_coe_le_norm y) v
  let L (g : C(Y,E →L[ℝ] X)) : E →L[ℝ] C(Y,X) :=
    ({ toFun := ev g
       map_add' := by
         intro v w
         apply ContinuousMap.ext
         intro y
         exact (g y).map_add v w
       map_smul' := by
         intro c v
         apply ContinuousMap.ext
         intro y
         exact (g y).map_smul c v } : E →ₗ[ℝ] C(Y,X)).mkContinuous ‖g‖ (bound g)
  let M : C(Y,E →L[ℝ] X) →ₗ[ℝ] E →L[ℝ] C(Y,X) :=
    { toFun := L
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro y
        rfl
      map_smul' := by
        intro c g
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro y
        rfl }
  refine boundedLinear (E := C(Y,E →L[ℝ] X)) (X := E →L[ℝ] C(Y,X)) M 1 ?_
  intro g
  rw [one_mul]
  exact (L g).opNorm_le_bound (norm_nonneg g) (bound g)

private lemma uniformDerivative (f : E → C(Y,X)) (a : E) (g : C(Y,E →L[ℝ] X))
    (hd : ∀ᶠ t in 𝓝 a, ∀ y, DifferentiableAt ℝ (fun s => f s y) t)
    (hc : ∀ y, ContinuousAt
      (fun p : E × Y => fderiv ℝ (fun s => f s p.2) p.1) (a,y))
    (he : ∀ y, fderiv ℝ (fun s => f s y) a = g y) :
    HasFDerivAt f (assemble g) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hu : ∀ᶠ t in 𝓝 a, ∀ y ∈ (univ : Set Y),
      ‖fderiv ℝ (fun s => f s y) t - g y‖ ≤ ε := by
    apply Cutoff.tube isCompact_univ
    intro y _
    have h := ((hc y).sub (g.continuous.continuousAt.comp continuousAt_snd)).norm
    have h₀ : ‖fderiv ℝ (fun s => f s y) a - g y‖ < ε := by
      rw [he,sub_self,norm_zero]
      exact hε
    have hlt : ∀ᶠ p in 𝓝 (a,y),
        ‖fderiv ℝ (fun s => f s p.2) p.1 - g p.2‖ < ε :=
      h.tendsto (Iio_mem_nhds h₀)
    exact hlt.mono fun _ hp => le_of_lt hp
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hd.and hu)
  have hn : ∀ᶠ v in 𝓝 (0 : E), a + v ∈ Metric.ball a r := by
    have ht : Tendsto (fun v : E => a + v) (𝓝 0) (𝓝 a) := by
      have hadd : Continuous (fun v : E => a + v) := continuous_const.add continuous_id
      have hlim := hadd.tendsto (0 : E)
      rw [add_zero] at hlim
      exact hlim
    exact ht (Metric.ball_mem_nhds a hr)
  filter_upwards [hn] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro y
  have h := estimate (f := fun s => f s y) hr (g y)
    (fun z hz => ⟨(hb hz).1 y, (hb hz).2 y (mem_univ y)⟩) hv
  have hev : assemble g v y = g y v := rfl
  change ‖f (a+v) y - f a y - assemble g v y‖ ≤ ε * ‖v‖
  rw [hev]
  simpa only [add_sub_cancel_left] using h

variable {m : ℕ} [ChartedSpace (Cn m) Y]

def InCharts (m : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    (f : E → Y → X) (x : E) : Prop :=
  ∀ y : Y, ContDiffAt ℝ ∞
    (fun p : E × Cn m => f p.1 ((chartAt (Cn m) y).symm p.2))
      (x,chartAt (Cn m) y y)

private lemma joint {f : E → Y → X} {x : E} (h : InCharts m f x) (y : Y) :
    ContinuousAt (Function.uncurry f) (x,y) := by
  let c := chartAt (Cn m) y
  have hy : y ∈ c.source := mem_chart_source _ _
  have hc : ContinuousAt (fun p : E × Y => (p.1,c p.2)) (x,y) :=
    continuousAt_fst.prodMk ((c.continuousAt hy).comp continuousAt_snd)
  have hcomp : ContinuousAt (fun p : E × Y => f p.1 (c.symm (c p.2))) (x,y) :=
    (h y).continuousAt.tendsto.comp hc.tendsto
  apply hcomp.congr
  filter_upwards [(continuous_snd.tendsto (x,y)) (c.open_source.mem_nhds hy)] with p hp
  change f p.1 (c.symm (c p.2)) = f p.1 p.2
  rw [c.left_inv hp]

private lemma inChartsDerivative {f : E → Y → X} {x : E} (h : InCharts m f x) :
    InCharts m (fun s y => fderiv ℝ (fun r => f r y) s) x := by
  intro y
  exact Potential.leftDerivative (f := fun s z => f s ((chartAt (Cn m) y).symm z)) (h y)

private lemma chartDerivative {f : E → Y → X} {x : E} (h : InCharts m f x) (y : Y) :
    DifferentiableAt ℝ (fun s => f s y) x := by
  let c := chartAt (Cn m) y
  have he : c.symm (c y) = y := c.left_inv (mem_chart_source _ _)
  have hs : ContDiffAt ℝ ∞ (fun s => f s (c.symm (c y))) x :=
    (h y).comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [he] at hs
  exact hs.differentiableAt (by simp)

private lemma derivativeFamily {U : Set E} (ho : IsOpen U) (f : E → C(Y,X))
    (h : ∀ s ∈ U, InCharts m (fun t => ⇑(f t)) s) :
    ∃ g : E → C(Y,E →L[ℝ] X),
      (∀ s ∈ U, InCharts m (fun t => ⇑(g t)) s) ∧
      ∀ s ∈ U, HasFDerivAt f (assemble (g s)) s := by
  let D := fun s y => fderiv ℝ (fun t => f t y) s
  let g := fun s => pack (D s)
  have hD (s : E) (hs : s ∈ U) : InCharts m D s := inChartsDerivative (h s hs)
  have hg (s : E) (hs : s ∈ U) (y : Y) : g s y = D s y := by
    apply pack_apply
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (joint (hD s hs) p).comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨g, ?_, ?_⟩
  · intro s hs y
    apply (hD s hs y).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (s,chartAt (Cn m) y y))
      (ho.mem_nhds hs)] with t ht
    exact hg t.1 ht _
  · intro s hs
    apply uniformDerivative f s (g s)
    · filter_upwards [ho.mem_nhds hs] with t ht
      exact chartDerivative (h t ht)
    · exact joint (hD s hs)
    · exact fun y => (hg s hs y).symm

private lemma smoothNat {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (ho : IsOpen U) (f : V → C(Y,X))
    (h : ∀ s ∈ U, InCharts m (fun t => ⇑(f t)) s) (n : ℕ) :
    ContDiffOn ℝ n f U := by
  induction n generalizing X with
  | zero =>
    obtain ⟨g,_,hd⟩ := derivativeFamily ho f h
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨g,hg,hd⟩ := derivativeFamily ho f h
    have h₁ : DifferentiableOn ℝ f U :=
      fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    have h₂ : ContDiffOn ℝ n (fderiv ℝ f) U := by
      have ha := (assemble (Y := Y) (E := V) (X := X)).contDiff.comp_contDiffOn (ih g hg)
      exact ha.congr fun s hs => (hd s hs).fderiv
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    first | exact ⟨h₁,h₂⟩ | exact ⟨h₁,by simp,h₂⟩

lemma smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → C(Y,X)} {x : V}
    (h : ∀ᶠ s in 𝓝 x, InCharts m (fun t => ⇑(f t)) s) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  have ho' : ContDiffOn ℝ ∞ f U := by
    rw [contDiffOn_infty]
    intro n
    exact smoothNat ho f (fun t ht => hU ht) n
  exact ho'.contDiffAt (ho.mem_nhds hx)

end Families

namespace Families

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S]
  [BorelSpace S] {σ : Measure S} [IsFiniteMeasureOnCompacts σ]

/-- The regularity needed to differentiate a density on a compact subset.
Both the derivative and its continuity are local in space and time. -/
def Regular (r : ℝ → S → ℝ) : Prop :=
  ∀ s, ∀ᶠ p in 𝓝 ((0 : ℝ),s),
    ContinuousAt (Function.uncurry r) p ∧
    DifferentiableAt ℝ (fun t => r t p.2) p.1 ∧
    ContinuousAt (fun u : ℝ × S => fderiv ℝ (fun t => r t u.2) u.1) p

lemma integralDerivative (r : ℝ → S → ℝ) (h : Regular r)
    {B : Set S} (hB : IsCompact B)
    (hoff : ∀ t s, s ∉ B → r t s = r 0 s)
    (hi : Integrable (fun s => deriv (fun t => r t s) 0) σ) :
    HasDerivAt (fun t => ∫ s, r t s - r 0 s ∂σ)
      (∫ s, deriv (fun t => r t s) 0 ∂σ) 0 := by
  let D (s : S) := deriv (fun t => r t s) 0
  let b := B.indicator (fun _ : S => (1 : ℝ))
  have ib : Integrable b σ := by
    apply (integrable_indicator_iff hB.measurableSet).mpr
    exact continuousOn_const.integrableOn_compact hB
  let M := ∫ s, b s ∂σ
  have hm : 0 ≤ M := integral_nonneg fun s => by
    by_cases hs : s ∈ B <;> simp [b,hs]
  let G := fun t => ∫ s, r t s - r 0 s ∂σ
  let L : ℝ →L[ℝ] ℝ := (∫ s, D s ∂σ) • ContinuousLinearMap.id ℝ ℝ
  suffices hd : HasFDerivAt G L 0 by
    simpa [L,G,D] using hd.hasDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  let δ := ε / (M+1)
  have hden : 0 < M+1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδm : δ * M ≤ ε := by
    calc
      _ ≤ δ * (M+1) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := div_mul_cancel₀ _ hden.ne'
  let A := fun p : ℝ × S => fderiv ℝ (fun t => r t p.2) p.1
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ B,
      ContinuousAt (Function.uncurry r) (t,s) ∧
      DifferentiableAt ℝ (fun u => r u s) t ∧ ‖A (t,s) - A (0,s)‖ ≤ δ := by
    apply Cutoff.tube hB
    intro s _
    have hc : ContinuousAt A (0,s) := (h s).self_of_nhds.2.2
    have hfreeze : ContinuousAt (fun p : ℝ × S => ((0 : ℝ),p.2)) (0,s) :=
      continuousAt_const.prodMk continuousAt_snd
    have hc' : ContinuousAt (fun p : ℝ × S => A (0,p.2)) (0,s) :=
      hc.tendsto.comp hfreeze.tendsto
    have hsmall : ‖A (0,s) - A (0,s)‖ < δ := by
      rw [sub_self,norm_zero]
      exact hδ
    have hn : ∀ᶠ p in 𝓝 ((0 : ℝ),s), ‖A p - A (0,p.2)‖ < δ :=
      (hc.sub hc').norm.tendsto (Iio_mem_nhds hsmall)
    filter_upwards [h s,hn] with p hp hp'
    exact ⟨hp.1,hp.2.1,hp'.le⟩
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with t ht
  have hdiff : Integrable (fun s => r t s - r 0 s) σ := by
    have hres : IntegrableOn (fun s => r t s - r 0 s) B σ := by
      apply ContinuousOn.integrableOn_compact hB
      intro s hs
      have h₁ : ContinuousAt (r t) s :=
        (hball ht s hs).1.comp (continuousAt_const.prodMk continuousAt_id)
      have h₂ : ContinuousAt (r 0) s :=
        (h s).self_of_nhds.1.comp (continuousAt_const.prodMk continuousAt_id)
      exact (h₁.sub h₂).continuousWithinAt
    have he : B.indicator (fun s => r t s - r 0 s) = fun s => r t s - r 0 s := by
      funext s
      by_cases hs : s ∈ B
      · simp [hs]
      · simp [hs,hoff t s hs]
    rw [← he]
    exact (integrable_indicator_iff hB.measurableSet).mpr hres
  have hb (s : S) : ‖(r t s - r 0 s) - t * D s‖ ≤ δ * ‖t‖ * b s := by
    by_cases hs : s ∈ B
    · have hd := estimate (f := fun u => r u s) ha (A (0,s))
        (fun z hz => ⟨(hball hz s hs).2.1, (hball hz s hs).2.2⟩) ht
      have he : A (0,s) t = t * D s := by
        change A (0,s) t = t * A (0,s) 1
        simpa using (A (0,s)).map_smul t (1 : ℝ)
      simpa only [sub_zero,he,b,indicator_of_mem hs,mul_one] using hd
    · have he : (fun u => r u s) = fun _ => r 0 s := funext fun u => hoff u s hs
      have hz : D s = 0 := by unfold D; rw [he]; simp
      simp [b,hs,hoff t s hs,hz]
  have hG : G 0 = 0 := by simp [G]
  have hL : L t = t * ∫ s, D s ∂σ := by
    change (∫ s, D s ∂σ) * t = _
    exact mul_comm _ _
  change ‖G (0+t) - G 0 - L t‖ ≤ ε * ‖t‖
  rw [zero_add,hG,sub_zero,hL]
  calc
    _ = ‖∫ s, (r t s - r 0 s) - t * D s ∂σ‖ := by
      rw [integral_sub hdiff (hi.const_mul t),integral_const_mul]
    _ ≤ ∫ s, ‖(r t s - r 0 s) - t * D s‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, δ * ‖t‖ * b s ∂σ :=
      integral_mono (hdiff.sub (hi.const_mul t)).norm (ib.const_mul _) hb
    _ = δ * M * ‖t‖ := by rw [integral_const_mul]; unfold M; ring
    _ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_right hδm (norm_nonneg _)

end Families

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {σ : Measure S}
  [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {A : MetricAtlas d σ}

/-- Smooth coordinate changes of the Riemannian base. -/
def SmoothTransitions (A : MetricAtlas d σ) : Prop :=
  ∀ (i j : S) (z : Rn d), z ∈ (A.c i).target →
    (A.c i).symm z ∈ (A.c j).source → ContDiffAt ℝ ∞ (A.tr i j) z

def SmoothScalar (A : MetricAtlas d σ) (χ : S → ℝ) : Prop :=
  ∀ i z, z ∈ (A.c i).target →
    ContDiffAt ℝ ∞ (fun w => χ ((A.c i).symm w)) z

lemma scalarCutoff (hA : SmoothTransitions A) (i : S) {W : Set S} (hw : W ∈ 𝓝 i) :
    ∃ (χ : S → ℝ) (B : Set S), IsCompact B ∧ B ⊆ W ∧
      (∀ s, s ∉ B → χ s = 0) ∧ (∀ s, 0 ≤ χ s) ∧ χ i = 1 ∧ SmoothScalar A χ := by
  let e := A.c i
  have hi : i ∈ e.source := A.center i
  have ht := e.map_source hi
  have hn : e.symm ⁻¹' W ∈ 𝓝 (e i) := by
    apply (e.symm.continuousAt ht).tendsto
    rwa [e.left_inv hi]
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds ht) hn)
  let b : ContDiffBump (e i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsupp : Function.support ⇑b = Metric.ball (e i) r := b.support_eq
  have hb : b (e i) ≠ 0 := by
    change e i ∈ Function.support ⇑b
    rw [hsupp]
    exact Metric.mem_ball_self hr
  let B := e.symm '' Metric.closedBall (e i) r
  have hB : IsCompact B :=
    (isCompact_closedBall (e i) r).image_of_continuousOn
      (e.symm.continuousOn.mono fun _ h => (hsub h).1)
  have hBW : B ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  let χ : S → ℝ := fun s => if s ∈ e.source then (b (e s) / b (e i)) ^ 2 else 0
  have off (s : S) (hs : s ∉ B) : χ s = 0 := by
    by_cases h : s ∈ e.source
    · have hz : b (e s) = 0 := by
        by_contra hne
        have hm : e s ∈ Function.support ⇑b := hne
        rw [hsupp] at hm
        exact hs ⟨e s, Metric.ball_subset_closedBall hm, e.left_inv h⟩
      simp [χ, h, hz]
    · simp [χ, h]
  refine ⟨χ, B, hB, hBW, off, ?_, ?_, ?_⟩
  · intro s
    by_cases h : s ∈ e.source
    · simp only [χ, if_pos h]
      exact sq_nonneg _
    · simp [χ, h]
  · simp [χ, hi, hb]
  · intro j z hz
    by_cases hm : (A.c j).symm z ∈ e.source
    · have h1 : ContDiffAt ℝ ∞ (fun w => b (e ((A.c j).symm w))) z :=
        b.contDiff.contDiffAt.comp z (hA j i z hz hm)
      have h2 : ContDiffAt ℝ ∞
          (fun w => (b (e ((A.c j).symm w)) / b (e i)) ^ 2) z :=
        (h1.div contDiffAt_const hb).pow 2
      apply h2.congr_of_eventuallyEq
      have hnear : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∈ e.source :=
        ((A.c j).symm.continuousAt hz).tendsto (e.open_source.mem_nhds hm)
      filter_upwards [hnear] with w hw'
      simp only [χ, if_pos hw']
    · have hs : (A.c j).symm z ∉ B := by
        rintro ⟨w, hw', he⟩
        exact hm (he ▸ e.map_target (hsub hw').1)
      have hnear : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∉ B :=
        ((A.c j).symm.continuousAt hz).tendsto
          (hB.isClosed.isOpen_compl.mem_nhds hs)
      have h0 : ContDiffAt ℝ ∞ (fun _ : Rn d => (0 : ℝ)) z := contDiffAt_const
      exact h0.congr_of_eventuallyEq (hnear.mono fun _ h => off _ h)

/-- The time line in a space-time chart. -/
def timeLine (z : Rn d) (t : ℝ) : Joint d := hor z + t • timeAxis d

lemma lineSpatial (z : Rn d) (t : ℝ) : spatial (timeLine z t) = z := by
  simp [timeLine]

lemma lineTime (z : Rn d) (t : ℝ) : tm (timeLine z t) = t := by
  simp [timeLine]

lemma spatialAt (z : Rn d) : Tendsto spatial (𝓝 (hor z)) (𝓝 z) := by
  simpa using spatial.continuous.tendsto (hor z)

variable {Z : Type*}

/-- Smooth plots are stable under reparametrization, isometric deck
actions and restriction to a germ. -/
def Stable (Γ : Type*) [Group Γ] [MulAction Γ Z]
    (R : (Joint d → Z) → Joint d → Prop) : Prop :=
  ∀ (a : Γ) (q r : Joint d → Z) (φ : Joint d → Joint d) (p : Joint d),
    ContDiffAt ℝ ∞ φ p → R q (φ p) →
      (r =ᶠ[𝓝 p] fun y => a • q (φ y)) → R r p

variable [MulAction Γ Z] (C : SheetCover A Γ U)

/-- A variation germ at zero. Maps outside its time interval may be
extended by the initial map. Its support projects into one compact set. -/
structure Variation (f : U → Z) (R : (Joint d → Z) → Joint d → Prop)
    (F : ℝ → U → Z) : Prop where
  initial : F 0 = f
  smooth : ∀ i a z, z ∈ (A.c i).target →
    ∀ᶠ p in 𝓝 (hor z), R (C.branch F i a) p
  equivariant : ∀ t (a : Γ) y, F t (a • y) = a • F t y
  support : ∃ B : Set S, IsCompact B ∧ ∀ t y, C.proj y ∉ B → F t y = f y

lemma branchLine (F : ℝ → U → Z) (x : U) (t : ℝ) :
    C.branch F (C.proj x) (C.turn x)
      (timeLine (A.c (C.proj x) (C.proj x)) t) = F t x := by
  simp only [SheetCover.branch, lineSpatial, lineTime, C.turn_spec]

private def adjust (r : Rn d → Rn d) (b : Rn d → ℝ) (p : Joint d) : Joint d :=
  timeLine (r (spatial p)) (tm p * b (spatial p))

variable {R : (Joint d → Z) → Joint d → Prop} {f : U → Z}

private lemma transported (hR : Stable Γ R) (a : Γ) {z : Rn d}
    (r : Rn d → Rn d) (b : Rn d → ℝ) {q q' : Joint d → Z}
    (hr : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ r w)
    (hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ b w)
    (hq : ∀ᶠ p in 𝓝 (hor (r z)), R q p)
    (he : q' =ᶠ[𝓝 (hor z)] fun p => a • q (adjust r b p)) :
    ∀ᶠ p in 𝓝 (hor z), R q' p := by
  have hd : ∀ᶠ p in 𝓝 (hor z), ContDiffAt ℝ ∞ (adjust r b) p := by
    filter_upwards [(spatialAt z).eventually hr, (spatialAt z).eventually hb]
      with p hp hp'
    have hs : ContDiffAt ℝ ∞ spatial p := spatial.contDiff.contDiffAt
    have ht : ContDiffAt ℝ ∞ tm p := tm.contDiff.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun y => hor (r (spatial y))) p :=
      hor.contDiff.contDiffAt.comp p (hp.comp p hs)
    have hv : ContDiffAt ℝ ∞ (fun _ : Joint d => timeAxis d) p := contDiffAt_const
    exact hu.add ((ht.mul (hp'.comp p hs)).smul hv)
  have h0 : adjust r b (hor z) = hor (r z) := by simp [adjust, timeLine]
  have hn := hd.self_of_nhds.continuousAt.tendsto
  rw [h0] at hn
  filter_upwards [hd, hn.eventually hq, nearby he] with p hp hp' hep
  exact hR a q q' (adjust r b) p hp hp' hep

lemma reparametrize (hR : Stable Γ R) {F : ℝ → U → Z}
    (hF : Variation C f R F) {χ : S → ℝ} (hχ : SmoothScalar A χ) :
    Variation C f R (fun t y => F (t * χ (C.proj y)) y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext y
    simp only [zero_mul, hF.initial]
  · intro i a z hz
    have hn : ∀ᶠ w in 𝓝 z, w ∈ (A.c i).target := (A.c i).open_target.mem_nhds hz
    refine transported hR (1 : Γ) (z := z) id (fun w => χ ((A.c i).symm w))
      (q := C.branch F i a) (Eventually.of_forall fun _ => contDiffAt_id)
      (hn.mono fun w hw => hχ i w hw) (hF.smooth i a z hz) ?_
    filter_upwards [(spatialAt z).eventually hn] with p hp
    simp only [SheetCover.branch, C.deck, C.inverse i _ hp, one_smul, adjust,
      lineSpatial, lineTime, id_eq]
  · intro t a y
    simp only [C.deck, hF.equivariant]
  · obtain ⟨B, hB, hb⟩ := hF.support
    exact ⟨B, hB, fun _ y hy => hb _ y hy⟩

private def sheetIndex (i : S) (y : U) : Γ :=
  if h : C.proj y ∈ (A.c i).source then (C.sheets i y h).exists.choose else 1

private lemma sheetIndex_spec (i : S) (y : U) (hy : C.proj y ∈ (A.c i).source) :
    sheetIndex C i y • C.lift i (A.c i (C.proj y)) = y := by
  rw [sheetIndex, dif_pos hy]
  exact (C.sheets i y hy).exists.choose_spec

private lemma sheetIndex_eq (i : S) (y : U) {a : Γ}
    (hy : C.proj y ∈ (A.c i).source)
    (ha : a • C.lift i (A.c i (C.proj y)) = y) : sheetIndex C i y = a :=
  (C.sheets i y hy).unique (sheetIndex_spec C i y hy) ha

/-- Extend a local smooth deformation on the sheet through x. The
cutoff is one at the base point, hence the entire central curve is kept. -/
theorem extendLocal (hA : SmoothTransitions A) (hR : Stable Γ R)
    (hbase : ∀ i a z, z ∈ (A.c i).target →
      ∀ᶠ p in 𝓝 (hor z), R (C.branch (fun _ => f) i a) p)
    (ef : ∀ (a : Γ) y, f (a • y) = a • f y) (x : U) (Q : Joint d → Z)
    (hQ : ∀ᶠ z in 𝓝 (A.c (C.proj x) (C.proj x)),
      Q (hor z) = f (C.turn x • C.lift (C.proj x) z) ∧
        ∀ᶠ p in 𝓝 (hor z), R Q p) :
    ∃ F : ℝ → U → Z, Variation C f R F ∧
      ∀ t, F t x = Q (timeLine (A.c (C.proj x) (C.proj x)) t) := by
  let i := C.proj x
  let a := C.turn x
  let c := A.c i
  have hi : i ∈ c.source := A.center i
  have hn : {s | s ∈ c.source ∧ Q (hor (c s)) = f (a • C.lift i (c s)) ∧
      ∀ᶠ p in 𝓝 (hor (c s)), R Q p} ∈ 𝓝 i :=
    inter_mem (c.open_source.mem_nhds hi) ((c.continuousAt hi).tendsto.eventually hQ)
  obtain ⟨W, hw, ho, hiW⟩ := mem_nhds_iff.mp hn
  obtain ⟨χ, B, hB, hBW, hoff, _, hχi, hχ⟩ := scalarCutoff hA i (ho.mem_nhds hiW)
  let F : ℝ → U → Z := fun t y =>
    if C.proj y ∈ W then
      (sheetIndex C i y * a⁻¹) • Q (timeLine (c (C.proj y)) (t * χ (C.proj y)))
    else f y
  have h0 : F 0 = f := by
    funext y
    by_cases hy : C.proj y ∈ W
    · simp only [F, if_pos hy, zero_mul, timeLine, zero_smul, add_zero]
      rw [(hw hy).2.1, ← ef, mul_smul, inv_smul_smul, sheetIndex_spec C i y (hw hy).1]
    · simp only [F, if_neg hy]
  have hout (t : ℝ) (y : U) (hy : C.proj y ∉ B) : F t y = f y := by
    calc
      F t y = F 0 y := by simp only [F, hoff _ hy, mul_zero]
      _ = f y := congrFun h0 y
  have heq (t : ℝ) (g : Γ) (y : U) : F t (g • y) = g • F t y := by
    by_cases hy : C.proj y ∈ W
    · have hl : sheetIndex C i (g • y) = g * sheetIndex C i y := by
        refine sheetIndex_eq C i _ ?_ ?_
        · rw [C.deck]
          exact (hw hy).1
        · rw [C.deck, mul_smul, sheetIndex_spec C i y (hw hy).1]
      simp only [F, C.deck, if_pos hy, hl, mul_assoc, mul_smul]
    · simp only [F, C.deck, if_neg hy, ef]
  refine ⟨F, ⟨h0, ?_, heq, ⟨B, hB, hout⟩⟩, ?_⟩
  · intro j b z hz
    let s := (A.c j).symm z
    have hs : s ∈ (A.c j).source := (A.c j).map_target hz
    have hsz : A.c j s = z := (A.c j).right_inv hz
    have ht : ∀ᶠ w in 𝓝 z, w ∈ (A.c j).target := (A.c j).open_target.mem_nhds hz
    by_cases h : s ∈ W
    · obtain ⟨g, hg⟩ := C.change_lift j i s hs (hw h).1
      rw [hsz] at hg
      have hu : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∈ W :=
        ((A.c j).symm.continuousAt hz).tendsto (ho.mem_nhds h)
      have htr : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (A.tr j i) w := by
        filter_upwards [ht, hu] with w h1 h2
        exact hA j i w h1 (hw h2).1
      refine transported hR ((b * g) * a⁻¹) (z := z) (A.tr j i)
        (fun w => χ ((A.c j).symm w)) (q := Q) htr
        (ht.mono fun w h1 => hχ j w h1) (hw h).2.2 ?_
      filter_upwards [(spatialAt z).eventually ht, (spatialAt z).eventually hu,
        (spatialAt z).eventually hg] with p hp hp' hpg
      have hl : sheetIndex C i (b • C.lift j (spatial p)) = b * g := by
        refine sheetIndex_eq C i _ ?_ ?_
        · rw [C.deck, C.inverse j _ hp]
          exact (hw hp').1
        · rw [C.deck, C.inverse j _ hp, mul_smul]
          exact congrArg (fun y : U => b • y) hpg.symm
      simp only [SheetCover.branch, F, C.deck, C.inverse j _ hp, if_pos hp', hl,
        adjust, MetricAtlas.tr, Function.comp_apply, c]
    · have hsB : s ∉ B := fun h' => h (hBW h')
      have hu : ∀ᶠ w in 𝓝 z, (A.c j).symm w ∉ B :=
        ((A.c j).symm.continuousAt hz).tendsto
          (hB.isClosed.isOpen_compl.mem_nhds hsB)
      have he : C.branch F j b =ᶠ[𝓝 (hor z)] C.branch (fun _ => f) j b := by
        filter_upwards [(spatialAt z).eventually ht, (spatialAt z).eventually hu]
          with p hp hp'
        apply hout
        rwa [C.deck, C.inverse j _ hp]
      filter_upwards [nearby he, hbase j b z hz] with p hp hp'
      refine hR 1 (C.branch (fun _ => f) j b) (C.branch F j b) id p
        contDiffAt_id hp' ?_
      filter_upwards [hp] with y hy
      rw [one_smul]
      exact hy
  · intro t
    have hl : sheetIndex C i x = a := sheetIndex_eq C i x hi (C.turn_spec x)
    change (if i ∈ W then (sheetIndex C i x * a⁻¹) •
      Q (timeLine (c i) (t * χ i)) else f x) = Q (timeLine (c i) t)
    rw [if_pos hiW, hl, mul_inv_cancel, one_smul, hχi, mul_one]

/-- Intrinsic half-energy density differentiated on a lift of s. -/
def densityRate (P : PlotMetric d Z) (F : ℝ → U → Z) (s : S) : ℝ :=
  let x := C.lift s (A.c s s)
  let M := P (C.branch F s (C.turn x))
  deriv (A.metricEnergy s M (A.c s s)) 0

/-- Compactly supported stationarity on a possibly noncompact base uses
the integrated first variation of the Dirichlet density. -/
def Stationary (f : U → Z) (R : (Joint d → Z) → Joint d → Prop)
    (P : PlotMetric d Z) : Prop :=
  ∀ F : ℝ → U → Z, Variation C f R F → (∫ s, densityRate C P F s ∂σ) = 0

private lemma liftOver (s : S) : C.proj (C.lift s (A.c s s)) = s :=
  (C.inverse s _ ((A.c s).map_source (A.center s))).trans
    ((A.c s).left_inv (A.center s))

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}
  [MulAction Γ (H0 K)] {k : Z → H0 K} {P : PlotMetric d Z}

/-- Integration by parts for the descended density, including the
identification of its velocity with the derivative of the actual curve. -/
lemma firstVariation (law : C.VariationLaw k f R P)
    {F : ℝ → U → Z} (hF : Variation C f R F) :
    ∃ v : S → ℝ, Continuous v ∧ Integrable v σ ∧
      (∀ x, ∃ V : GraphCoord Y, HasDerivAt (fun t => (k (F t x)).coord) V 0 ∧
        C.tension (k ∘ f) x V = v (C.proj x)) ∧
      Integrable (densityRate C P F) σ ∧
      (∫ s, densityRate C P F s ∂σ) = -(∫ s, v s ∂σ) := by
  obtain ⟨B, hB, hb⟩ := hF.support
  obtain ⟨u, v, _, hv, _, _, hu, hiv, h, he⟩ :=
    law.2 F hF.initial hF.smooth (Eventually.of_forall hF.equivariant)
      ⟨B, hB, Eventually.of_forall hb⟩
  have hr : densityRate C P F = u := by
    funext s
    have hh := (h (C.lift s (A.c s s))).2.2.2.1
    rw [liftOver C s] at hh
    exact hh.deriv
  refine ⟨v, hv, hiv, ?_, ?_, ?_⟩
  · intro x
    exact ⟨_, (h x).1, (h x).2.2.1⟩
  · rw [hr]
    exact hu
  · rw [hr]
    exact he

/-- Multiplying the time parameter by a cutoff localizes any variation
field. Positivity of the volume measure on open sets upgrades the
integral identity to pointwise annihilation. -/
theorem stationary_iff_tests (hA : SmoothTransitions A) (hR : Stable Γ R)
    (law : C.VariationLaw k f R P) :
    Stationary C f R P ↔
      ∀ (F : ℝ → U → Z), Variation C f R F → ∀ (x : U) (V : GraphCoord Y),
        HasDerivAt (fun t => (k (F t x)).coord) V 0 → C.tension (k ∘ f) x V = 0 := by
  constructor
  · intro H F hF x V hV
    obtain ⟨v, hv, _, htest, _, _⟩ := firstVariation C law hF
    obtain ⟨W, hW, hpair⟩ := htest x
    rw [hV.unique hW, hpair]
    by_contra hne
    let s := C.proj x
    let c := v s
    have hc : 0 < c * c := mul_self_pos.mpr hne
    have ho : IsOpen {y | 0 < c * v y} :=
      isOpen_lt continuous_const (continuous_const.mul hv)
    obtain ⟨χ, B, _, hsub, hoff, hpos, hχs, hχ⟩ :=
      scalarCutoff hA s (ho.mem_nhds hc)
    let G := fun (t : ℝ) (y : U) => F (t * χ (C.proj y)) y
    have hG : Variation C f R G := reparametrize C hR hF hχ
    obtain ⟨w, hw, hiw, htest', _, hint⟩ := firstVariation C law hG
    rw [H G hG] at hint
    have hw0 : (∫ y, w y ∂σ) = 0 := neg_eq_zero.mp hint.symm
    have hmul (y : U) : w (C.proj y) = χ (C.proj y) * v (C.proj y) := by
      obtain ⟨u, hu, heu⟩ := htest y
      obtain ⟨u', hu', heu'⟩ := htest' y
      have hscale : HasDerivAt (fun t : ℝ => t * χ (C.proj y)) (χ (C.proj y)) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (χ (C.proj y))
      have houter : HasDerivAt (fun t => (k (F t y)).coord) u
          ((0 : ℝ) * χ (C.proj y)) := by simpa using hu
      have hd : HasDerivAt (fun t => (k (G t y)).coord) (χ (C.proj y) • u) 0 := by
        change HasDerivAt ((fun t : ℝ => (k (F t y)).coord) ∘
          (fun t : ℝ => t * χ (C.proj y))) (χ (C.proj y) • u) (0 : ℝ)
        exact HasDerivAt.scomp (0 : ℝ) houter hscale
      rw [← heu', hu'.unique hd, ← heu]
      let i := C.proj y
      let q := C.representative (k ∘ f) i (C.turn y)
      exact (A.chartTension i q (A.c i i)).map_smul (χ i) u
    have hm (y : S) : w y = χ y * v y := by
      simpa only [liftOver C y] using hmul (C.lift y (A.c y y))
    have hnn (y : S) : 0 ≤ c * w y := by
      rw [hm, mul_left_comm]
      by_cases hy : y ∈ B
      · exact mul_nonneg (hpos y) (le_of_lt (hsub hy))
      · simp only [hoff y hy, zero_mul, le_refl]
    have hval : 0 < c * w s := by
      rw [hm, hχs, one_mul]
      exact hc
    have hz : (∫ y, c * w y ∂σ) = 0 := by
      rw [integral_const_mul, hw0, mul_zero]
    have hae : (fun y => c * w y) =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
        (hiw.const_mul c)).mp hz
    have hnull : σ {y | c * w y ≠ 0} = 0 := ae_iff.mp hae
    have hopen : IsOpen {y | c * w y ≠ 0} :=
      (isClosed_eq (continuous_const.mul hw) continuous_const).isOpen_compl
    exact (hopen.measure_pos σ ⟨s, hval.ne'⟩).ne' hnull
  · intro H F hF
    obtain ⟨v, _, _, htest, _, hint⟩ := firstVariation C law hF
    have hv : v = 0 := by
      funext s
      let y := C.lift s (A.c s s)
      obtain ⟨V, hV, he⟩ := htest y
      have h := he.symm.trans (H F hF y V hV)
      change v s = 0
      simpa only [y, liftOver C s] using h
    rw [hint, hv]
    simp

/-- The actual energy density on the base, at time t. -/
def energyDensity (P : PlotMetric d Z) (F : ℝ → U → Z) (t : ℝ) (s : S) : ℝ :=
  let x := C.lift s (A.c s s)
  A.metricEnergy s (P (C.branch F s (C.turn x))) (A.c s s) t

/-- The paper uses the full squared differential norm. Subtracting the
initial density before integration also defines its first variation on
a noncompact base when the total energy is infinite. -/
def Critical (f : U → Z) (R : (Joint d → Z) → Joint d → Prop)
    (P : PlotMetric d Z) : Prop :=
  ∀ F : ℝ → U → Z, Variation C f R F →
    HasDerivAt (fun t => 2 * ∫ s, energyDensity C P F t s - energyDensity C P F 0 s ∂σ)
      0 0

private lemma metricFormula (P : PlotMetric d Z) (q : Joint d → Z)
    (i : S) (z : Rn d) (t : ℝ) :
    A.metricEnergy i (P q) z t = (2 : ℝ)⁻¹ *
      ∑ a, ∑ b, A.g i z a b * P q (hor (axis a)) (hor (axis b)) (timeLine z t) := by
  simp only [MetricAtlas.metricEnergy, timeLine, point, Finset.mul_sum, mul_left_comm]

private lemma movedMetric (hp : TargetIsometries Γ K) (hR : Stable Γ R)
    (hk : ∀ (a : Γ) y, k (a • y) = a • k y)
    (hs : ∀ q p, R q p → SmoothPlotAt (k ∘ q) p)
    (hm : ∀ q p, R q p → ∀ a b, P q a b p = gram (k ∘ q) a b p)
    (a : Γ) (q r : Joint d → Z) (φ : Joint d → Joint d) (p p' : Joint d)
    (D : Rn d → Rn d) (hq : R q p') (hφ : ContDiffAt ℝ ∞ φ p)
    (he : r =ᶠ[𝓝 p] fun u => a • q (φ u)) (h₀ : φ p = p')
    (hd : ∀ v, fderiv ℝ φ p (hor v) = hor (D v)) (u v : Rn d) :
    P r (hor u) (hor v) p = P q (hor (D u)) (hor (D v)) p' := by
  have hr : R r p := hR a q r φ p hφ (by rwa [h₀]) he
  have hE : k ∘ r =ᶠ[𝓝 p] fun w => a • (k ∘ q) (φ w) :=
    he.mono fun _ hw => (congrArg k hw).trans (hk a _)
  have hQ : SmoothPlotAt (k ∘ q) (φ p) := by
    rw [h₀]
    exact hs q p' hq
  rw [hm r p hr, hm q p' hq]
  simpa only [hd,h₀] using
    gram_change hp a (hφ.differentiableAt (by simp)).hasFDerivAt hE hQ (hor u) (hor v)

private lemma energyOnChart (hp : TargetIsometries Γ K)
    (hR : Stable Γ R) (hk : ∀ (a : Γ) y, k (a • y) = a • k y)
    (hs : ∀ q p, R q p → SmoothPlotAt (k ∘ q) p)
    (hm : ∀ q p, R q p → ∀ a b, P q a b p = gram (k ∘ q) a b p)
    {F : ℝ → U → Z} (hF : Variation C f R F)
    (i s : S) (hi : s ∈ (A.c i).source) (t : ℝ)
    (hq : R (C.branch F i 1) (timeLine (A.c i s) t)) :
    energyDensity C P F t s = A.metricEnergy i (P (C.branch F i 1)) (A.c i s) t := by
  let z := A.c s s
  let w := A.c i s
  let b := C.turn (C.lift s z)
  let q := C.branch F i 1
  let r := C.branch F s b
  let T := A.tr s i
  let D := fderiv ℝ T z
  let φ := fun p : Joint d => timeLine (T (spatial p)) (tm p)
  have hc : s ∈ (A.c s).source := A.center s
  have hz : z ∈ (A.c s).target := (A.c s).map_source hc
  have ht : T z = w := by
    change A.c i ((A.c s).symm (A.c s s)) = _
    rw [(A.c s).left_inv hc]
  have hT : ContDiffAt ℝ ∞ T z :=
    A.change s i z hz (by rw [(A.c s).left_inv hc]; exact hi)
  have hφ : ContDiffAt ℝ ∞ φ (timeLine z t) := by
    have hTr : ContDiffAt ℝ ∞ T (spatial (timeLine z t)) := by
      rw [lineSpatial]; exact hT
    have h₁ := hTr.comp (timeLine z t) spatial.contDiff.contDiffAt
    exact (hor.contDiff.contDiffAt.comp _ h₁).add
      (tm.contDiff.contDiffAt.smul contDiffAt_const)
  have h₀ : φ (timeLine z t) = timeLine w t := by
    simp only [φ,lineSpatial,lineTime,ht]
  have hd (v : Rn d) : fderiv ℝ φ (timeLine z t) (hor v) = hor (D v) := by
    let θ := fun a : Rn d => timeLine a t
    have hθ (a : Rn d) : HasFDerivAt θ hor a :=
      hor.hasFDerivAt.add_const (t • timeAxis d)
    have he : φ ∘ θ = θ ∘ T := by
      funext a
      simp only [Function.comp_apply,φ,θ,lineSpatial,lineTime]
    have hl := ((hφ.differentiableAt (by simp)).hasFDerivAt.comp z (hθ z)).fderiv
    rw [he] at hl
    have hr := ((hθ (T z)).comp z (hT.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun L : Rn d →L[ℝ] Joint d => L v) (hl.symm.trans hr)
  obtain ⟨g,hg⟩ := C.change_lift s i s hc hi
  have he : r =ᶠ[𝓝 (timeLine z t)] fun p => (b*g) • q (φ p) := by
    have hn : Tendsto spatial (𝓝 (timeLine z t)) (𝓝 z) := by
      simpa only [lineSpatial] using spatial.continuous.tendsto (timeLine z t)
    filter_upwards [hn.eventually hg] with p hp'
    simp only [r,q,SheetCover.branch,φ,lineSpatial,lineTime,one_smul,
      hF.equivariant,hp',mul_smul,T,MetricAtlas.tr,Function.comp_apply]
  have hmoved := movedMetric hp hR hk hs hm (b*g) q r φ (timeLine z t)
    (timeLine w t) D hq hφ he h₀ hd
  let M := (fderiv ℝ (liftPlot (k ∘ q)) (timeLine w t)).comp hor
  let pull : (GraphCoord Y →L[ℝ] ℝ) →L[ℝ] Rn d →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (Rn d) (GraphCoord Y) ℝ).flip M
  let B : RealBil (Rn d) :=
    pull.comp ((mabuchi μ (liftPlot (k ∘ q) (timeLine w t))).comp M)
  have hB (u v : Rn d) : P q (hor u) (hor v) (timeLine w t) = B u v :=
    hm q _ hq _ _
  change A.metricEnergy s (P r) z t = A.metricEnergy i (P q) w t
  rw [metricFormula,metricFormula]
  simp only [hmoved,hB]
  exact congrArg (fun x : ℝ => (2 : ℝ)⁻¹ * x) (A.traceChange s i s hc hi B)

/-- A smooth local expression for a time-dependent density, with the
spatial coordinates fixed throughout the variation. -/
private def HasChartFormula (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ → S → ℝ) : Prop :=
  ∀ s : S, ∃ (c : S → X) (L : ℝ → X → ℝ),
    (∀ᶠ p in 𝓝 ((0 : ℝ),s), ContinuousAt c p.2 ∧
      ContDiffAt ℝ ∞ (Function.uncurry L) (p.1,c p.2)) ∧
    (∀ᶠ p in 𝓝 ((0 : ℝ),s), r p.1 p.2 = L p.1 (c p.2))

private lemma halfTraceSmooth (g : Fin d → Fin d → Rn d → ℝ)
    (B : Fin d → Fin d → Joint d → ℝ)
    (θ : ℝ × Rn d → Joint d) (p : ℝ × Rn d)
    (hθ : ContDiffAt ℝ ∞ θ p)
    (hg : ∀ a b, ContDiffAt ℝ ∞ (g a b) p.2)
    (hB : ∀ a b, ContDiffAt ℝ ∞ (B a b) (θ p)) :
    ContDiffAt ℝ ∞ (fun v : ℝ × Rn d =>
      (2 : ℝ)⁻¹ * ∑ a, ∑ b, g a b v.2 * B a b (θ v)) p := by
  let u (a b : Fin d) (v : ℝ × Rn d) := g a b v.2 * B a b (θ v)
  have hπ : ContDiffAt ℝ ∞ (fun v : ℝ × Rn d => v.2) p := contDiffAt_snd
  have hu (a b : Fin d) : ContDiffAt ℝ ∞ (u a b) p :=
    ((hg a b).comp p hπ).mul ((hB a b).comp p hθ)
  have hrow (a : Fin d) : ContDiffAt ℝ ∞ (fun v => ∑ b, u a b v) p :=
    Potential.smoothSum Finset.univ (u a) (fun b _ => hu a b)
  have hsum : ContDiffAt ℝ ∞ (fun v => ∑ a, ∑ b, u a b v) p :=
    Potential.smoothSum Finset.univ (fun a v => ∑ b, u a b v) (fun a _ => hrow a)
  have hhalf : ContDiffAt ℝ ∞ (fun _ : ℝ × Rn d => (2 : ℝ)⁻¹) p :=
    contDiffAt_const
  exact hhalf.mul hsum

private lemma energyRegular (hp : TargetIsometries Γ K)
    (hR : Stable Γ R) (hk : ∀ (a : Γ) y, k (a • y) = a • k y)
    (hs : ∀ q p, R q p → SmoothPlotAt (k ∘ q) p)
    (hm : ∀ q p, R q p → ∀ a b, P q a b p = gram (k ∘ q) a b p)
    {F : ℝ → U → Z} (hF : Variation C f R F) :
    HasChartFormula (Rn d) (energyDensity C P F) := by
  intro s
  let c := A.c s
  let q := C.branch F s 1
  let r := energyDensity C P F
  let θ := fun p : ℝ × Rn d => timeLine p.2 p.1
  let L := fun t z => (2 : ℝ)⁻¹ * ∑ a, ∑ b,
    A.g s z a b * gram (k ∘ q) (hor (axis a)) (hor (axis b)) (timeLine z t)
  let κ := fun p : ℝ × S => (p.1,c p.2)
  have hc : s ∈ c.source := A.center s
  have hκ (p : ℝ × S) (h : p.2 ∈ c.source) : ContinuousAt κ p :=
    continuousAt_fst.prodMk ((c.continuousAt h).comp continuousAt_snd)
  have hθ (p : ℝ × Rn d) : ContDiffAt ℝ ∞ θ p :=
    (hor.contDiff.contDiffAt.comp p contDiffAt_snd).add
      (contDiffAt_fst.smul contDiffAt_const)
  have hq := hF.smooth s 1 (c s) (c.map_source hc)
  have ht : Tendsto (θ ∘ κ) (𝓝 ((0 : ℝ),s)) (𝓝 (hor (c s))) := by
    have h := ((hθ (κ (0,s))).continuousAt.comp (hκ (0,s) hc)).tendsto
    simpa only [Function.comp_apply,θ,κ,timeLine,zero_smul,add_zero] using h
  have hn : ∀ᶠ p in 𝓝 ((0 : ℝ),s), p.2 ∈ c.source ∧ R q (θ (κ p)) := by
    have hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ),s), p.2 ∈ c.source :=
      (continuous_snd.tendsto ((0 : ℝ),s)) (c.open_source.mem_nhds hc)
    exact hsrc.and (ht.eventually hq)
  have he : ∀ᶠ p in 𝓝 ((0 : ℝ),s), r p.1 p.2 = L p.1 (c p.2) := by
    filter_upwards [hn] with p hp'
    have e := energyOnChart C hp hR hk hs hm hF s p.2 hp'.1 p.1 hp'.2
    change r p.1 p.2 = A.metricEnergy s (P q) (c p.2) p.1 at e
    rw [e,metricFormula]
    unfold L
    apply congrArg (fun v : ℝ => (2 : ℝ)⁻¹ * v)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun v : ℝ => A.g s (c p.2) a b * v)
      (hm q (timeLine (c p.2) p.1) hp'.2 (hor (axis a)) (hor (axis b)))
  refine ⟨c,L,?_,he⟩
  filter_upwards [hn] with p hp'
  have hplot : SmoothPlotAt (k ∘ q) (θ (κ p)) := hs q _ hp'.2
  refine ⟨c.continuousAt hp'.1, ?_⟩
  exact halfTraceSmooth (d := d) (fun a b z => A.g s z a b)
    (fun a b => gram (k ∘ q) (hor (axis a)) (hor (axis b)))
    θ (κ p) (hθ (κ p)) (A.smooth s _ (c.map_source hp'.1))
    (fun a b => gramSmooth hplot (hor (axis a)) (hor (axis b)))

/-- Restricting a smooth chart expression to the time lines gives the
joint continuity of the time derivative needed under the integral. -/
private lemma regularFromCharts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ → S → ℝ} (h : HasChartFormula X r) : Families.Regular r := by
  intro s
  obtain ⟨c,L,hn,he⟩ := h s
  let κ := fun p : ℝ × S => (p.1,c p.2)
  have hκ (p : ℝ × S) (hc : ContinuousAt c p.2) : ContinuousAt κ p :=
    continuousAt_fst.prodMk (hc.comp continuousAt_snd)
  have hed : ∀ᶠ p in 𝓝 ((0 : ℝ),s),
      fderiv ℝ (fun t => r t p.2) p.1 = fderiv ℝ (fun t => L t (c p.2)) p.1 := by
    filter_upwards [nearby he] with p he'
    have ht' : ContinuousAt (fun t => (t,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
    have hline : (fun t => r t p.2) =ᶠ[𝓝 p.1] fun t => L t (c p.2) :=
      ht'.tendsto.eventually he'
    exact hline.fderiv_eq
  filter_upwards [hn,nearby he,nearby hed] with p hp' he' hed'
  have hL : ContDiffAt ℝ ∞ (Function.uncurry L) (p.1,c p.2) := hp'.2
  have hlin : (fun t => r t p.2) =ᶠ[𝓝 p.1] fun t => L t (c p.2) :=
    (show ContinuousAt (fun t => (t,p.2)) p.1 from
      continuousAt_id.prodMk continuousAt_const).tendsto.eventually he'
  have h₁ : ContDiffAt ℝ ∞ (fun t => L t (c p.2)) p.1 := by
    have hι : ContDiffAt ℝ ∞ (fun t : ℝ => (t, c p.2)) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcomp := hL.comp p.1 hι
    exact hcomp
  have ev : Function.uncurry r =ᶠ[𝓝 p] (Function.uncurry L ∘ κ) := he'
  have ed : (fun w : ℝ × S => fderiv ℝ (fun t => r t w.2) w.1) =ᶠ[𝓝 p]
      (fun w : ℝ × S => fderiv ℝ (fun t => L t (c w.2)) w.1) := hed'
  have hc₁ : ContinuousAt (Function.uncurry L ∘ κ) p :=
    hL.continuousAt.tendsto.comp (hκ p hp'.1).tendsto
  have hc₂ : ContinuousAt
      (fun w : ℝ × S => fderiv ℝ (fun t => L t (c w.2)) w.1) p :=
    (Potential.leftDerivative hL).continuousAt.tendsto.comp (hκ p hp'.1).tendsto
  exact ⟨hc₁.congr ev.symm,
    (h₁.congr_of_eventuallyEq hlin).differentiableAt (by simp),
    hc₂.congr ed.symm⟩

private lemma energyOff (hp : TargetIsometries Γ K) (hR : Stable Γ R)
    (hk : ∀ (a : Γ) y, k (a • y) = a • k y)
    (hs : ∀ q p, R q p → SmoothPlotAt (k ∘ q) p)
    (hm : ∀ q p, R q p → ∀ a b, P q a b p = gram (k ∘ q) a b p)
    {F : ℝ → U → Z} (hF : Variation C f R F)
    {B : Set S} (hB : IsCompact B) (hb : ∀ t y, C.proj y ∉ B → F t y = f y)
    (t : ℝ) (s : S) (h : s ∉ B) :
    energyDensity C P F t s = energyDensity C P F 0 s := by
  let c := A.c s
  let z := c s
  let b := C.turn (C.lift s z)
  let q := C.branch F s b
  let φ : Joint d → Joint d := hor ∘ spatial
  have hc : s ∈ c.source := A.center s
  have hz : z ∈ c.target := c.map_source hc
  have hq : R q (timeLine z 0) := by
    simpa only [timeLine,zero_smul,add_zero] using (hF.smooth s b z hz).self_of_nhds
  have hφ : ContDiffAt ℝ ∞ φ (timeLine z t) :=
    hor.contDiff.contDiffAt.comp _ spatial.contDiff.contDiffAt
  have h₀ : φ (timeLine z t) = timeLine z 0 := by
    change hor (spatial (timeLine z t)) = timeLine z 0
    rw [lineSpatial]
    simp only [timeLine,zero_smul,add_zero]
  have hd (v : Rn d) : fderiv ℝ φ (timeLine z t) (hor v) = hor (id v) := by
    rw [(hor.hasFDerivAt.comp (timeLine z t) spatial.hasFDerivAt).fderiv]
    simp
  have hn : ∀ᶠ w in 𝓝 z, c.symm w ∉ B := by
    have hmem : c.symm z ∈ Bᶜ := by
      change c.symm (c s) ∉ B
      rw [c.left_inv hc]
      exact h
    exact (c.symm.continuousAt hz).tendsto
      (hB.isClosed.isOpen_compl.mem_nhds hmem)
  have ht : Tendsto spatial (𝓝 (timeLine z t)) (𝓝 z) := by
    simpa only [lineSpatial] using spatial.continuous.tendsto (timeLine z t)
  have he : q =ᶠ[𝓝 (timeLine z t)] fun p => (1 : Γ) • q (φ p) := by
    filter_upwards [ht.eventually hn,ht (c.open_target.mem_nhds hz)] with p hp' hp''
    have hoff : C.proj (b • C.lift s (spatial p)) ∉ B := by
      rw [C.deck,C.inverse s _ hp'']
      exact hp'
    simp only [q,SheetCover.branch,φ,Function.comp_apply,one_smul]
    simp [hb _ _ hoff]
  have hmoved := movedMetric hp hR hk hs hm 1 q q φ (timeLine z t)
    (timeLine z 0) id hq hφ he h₀ hd
  change A.metricEnergy s (P q) z t = A.metricEnergy s (P q) z 0
  rw [metricFormula,metricFormula]
  simp only [hmoved,id_eq]

/-- Differentiation of the energy difference and integration by parts
agree for every smooth variation whose projected support is compact. -/
theorem critical_iff (hp : TargetIsometries Γ K)
    (hR : Stable Γ R) (hk : ∀ (a : Γ) y, k (a • y) = a • k y)
    (hs : ∀ q p, R q p → SmoothPlotAt (k ∘ q) p)
    (hm : ∀ q p, R q p → ∀ a b, P q a b p = gram (k ∘ q) a b p)
    (law : C.VariationLaw k f R P) : Critical C f R P ↔ Stationary C f R P := by
  have hd (F : ℝ → U → Z) (hF : Variation C f R F) :
      HasDerivAt (fun t => 2 * ∫ s, energyDensity C P F t s - energyDensity C P F 0 s ∂σ)
        (2 * ∫ s, densityRate C P F s ∂σ) 0 := by
    obtain ⟨B,hB,hb⟩ := hF.support
    obtain ⟨_,_,_,_,hi,_⟩ := firstVariation C law hF
    exact (Families.integralDerivative (energyDensity C P F)
      (regularFromCharts (X := Rn d) (energyRegular C hp hR hk hs hm hF)) hB
      (energyOff C hp hR hk hs hm hF hB hb) hi).const_mul 2
  constructor
  · intro H F hF
    exact (mul_eq_zero.mp ((hd F hF).unique (H F hF))).resolve_left two_ne_zero
  · intro H F hF
    have h := hd F hF
    rw [H F hF,mul_zero] at h
    exact h

end ComplexFiberBundle.Geometry.Mabuchi.Equivariant
end
