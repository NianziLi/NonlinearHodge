import NonlinearBKNMorphism.Geometry.KahlerFibrations.TimeDependentFrameTransport
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothIsotopy


noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}


variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {D : Set (E × ℝ)}
  {V : E → ℝ → Patch n Y → Coord n → Coord n} {a : E → ℝ → Bihol n Y}
  {b : E}

namespace MovingPolarization

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private lemma log_smooth {f h : ℝ → Coord n → ℝ} {W : ℝ → Coord n → Coord n}
    {x : Coord n} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (t,x))
    (hh : ContDiffAt ℝ ∞ (Function.uncurry h) (t,x))
    (hw : ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n =>
      -Complex.I * generatorLog (f p.1) (h p.1) (W p.1) p.2) (t,x) := by
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => fderiv ℝ (f p.1) p.2) (t,x) :=
    ContDiffAt.fderiv (f := fun p : ℝ × Coord n => f p.1) (g := Prod.snd)
      (hf.comp ((t,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
  have hc := Complex.ofRealCLM.contDiff (n := ∞)
  have h₁ := hc.contDiffAt.comp (t,x) (hd.clm_apply hw)
  have h₂ := hc.contDiffAt.comp (t,x) (hd.clm_apply (hw.const_smul Complex.I))
  have h₃ := hc.contDiffAt.comp (t,x) hh
  exact contDiffAt_const.mul (contDiffAt_const.mul
    ((h₁.sub (contDiffAt_const.mul h₂)).add (contDiffAt_const.mul h₃)))

omit [BorelSpace Y] in
private lemma log_change_chart {W : Patch n Y → Coord n → Coord n}
    (hw : ComplexFiberBundle.Geometry.Mabuchi.PoissonFieldLaw W)
    {f : ι → Y → ℝ} (hf : Metric H f) (h : Y → ℝ)
    (i : ι) (c d : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (hi : c.param x ∈ H.U i) (hd : c.param x ∈ chartSet d) :
    generatorLog (f i ∘ d.param) (h ∘ d.param) (fun z => Complex.I • W d z)
        (changeParam c d x) =
      generatorLog (f i ∘ c.param) (h ∘ c.param) (fun z => Complex.I • W c z) x := by
  obtain ⟨hy, hg, ht⟩ := transition_data c d hx hd
  have hV := hw c d x _ hx hy hg ht
  have hi' : d.param (changeParam c d x) ∈ H.U i := by rw [← ht.self_of_nhds]; exact hi
  have he : f i ∘ c.param =ᶠ[𝓝 x] (f i ∘ d.param) ∘ changeParam c d :=
    ht.mono fun _ h' => congrArg (f i) h'
  have hj := hg.hasFDerivAt.restrictScalars ℝ
  have hs := (hf.1 i d _ hy hi').differentiableAt (by simp)
  dsimp only [generatorLog]
  rw [← hV, he.fderiv_eq, (hs.hasFDerivAt.comp x hj).fderiv, hj.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, ht.self_of_nhds]

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private lemma joint_cont (hb : b ∈ U) (ha : SmoothIsotopy U V a) :
    ContinuousOn (fun p : ℝ × Y => (a b p.1).e p.2) (Icc 0 1 ×ˢ univ) :=
  ha.continuous.comp (s := Icc (0:ℝ) 1 ×ˢ (univ : Set Y)) (f := fun p : ℝ × Y => ((b,p.1),p.2))
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hp => ⟨⟨hb,hp.1⟩,mem_univ _⟩)

private lemma endpoint {G : ℝ → Y → ℂ} (hb : b ∈ U) (ha : SmoothIsotopy U V a)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hg : ∀ d : Patch n Y, ∀ z ∈ d.dom, d.param z = (a b t).e (c.param x) →
      ContDiffWithinAt ℝ ∞ (fun p : ℝ × Coord n => G p.1 (d.param p.2))
        (Icc 0 1 ×ˢ univ) (t,z) ∧ DifferentiableAt ℂ (G t ∘ d.param) z) :
    ContDiffWithinAt ℝ ∞ (fun p : Coord n × ℝ => G p.2 ((a b p.2).e (c.param p.1)))
      (univ ×ˢ Icc (0 : ℝ) 1) (x,t) ∧
    DifferentiableAt ℂ (fun y => G t ((a b t).e (c.param y))) x := by
  obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) ((a b t).e (c.param x))
  obtain ⟨hz,he,hr⟩ := readSpec d hd
  obtain ⟨hs,hh⟩ := hg d _ hz he
  let J : Set (Coord n × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  let q := fun p : Coord n × ℝ => (a b p.2).e (c.param p.1)
  have hc : ContinuousWithinAt q J (x,t) :=
    (joint_cont hb ha (t,c.param x) ⟨ht, mem_univ _⟩).comp (s := J) (t := Icc (0:ℝ) 1 ×ˢ univ) (x := (x,t)) (f := fun p : Coord n × ℝ => (p.2,c.param p.1))
      (continuousAt_snd.prodMk ((c.hol _ hx).continuousAt.comp (f := Prod.fst) (x := (x,t))
        continuousAt_fst)).continuousWithinAt (fun _ hp => ⟨hp.2,mem_univ _⟩)
  have hd' := hc.eventually (d.openImage.eventually_mem hd)
  constructor
  · let S := {p : Coord n × ℝ | p ∈ J ∧ p.1 ∈ c.dom ∧ q p ∈ chartSet d}
    have hq : ContDiffWithinAt ℝ ∞ (fun p => reader d (q p)) S (x,t) :=
      (ha.smooth c d ((b,t),x) ⟨hb,ht,hx,hd⟩).comp (f := fun p : Coord n × ℝ => ((b,p.2),p.1)) (x,t)
        ((contDiffWithinAt_const.prodMk contDiffWithinAt_snd).prodMk contDiffWithinAt_fst)
        (fun _ hp => ⟨hb,hp.1.2,hp.2.1,hp.2.2⟩)
    have hm : S ∈ 𝓝[J] (x,t) :=
      Filter.Eventually.and self_mem_nhdsWithin
        (((continuousAt_fst.continuousWithinAt (s := J)).eventually
          (c.openDom.eventually_mem hx)).and hd')
    have hc' := hs.comp (f := fun p : Coord n × ℝ => (p.2, reader d (q p))) (x,t)
      (contDiffWithinAt_snd.prodMk (hq.mono_of_mem_nhdsWithin hm))
      (fun _ hp => ⟨hp.2, mem_univ _⟩)
    apply hc'.congr_of_eventuallyEq
    · filter_upwards [hd'] with p hp
      exact congrArg (G p.2) (readSpec d hp).2.1.symm
    · exact congrArg (G t) he.symm
  · have hφ : DifferentiableAt ℂ (fun y => reader d ((a b t).e (c.param y))) x :=
      mdifferentiableAt_iff_differentiableAt.mp
        (hr.comp x (((a b t).hol _).comp x (c.hol _ hx)))
    apply (hh.comp x hφ).congr_of_eventuallyEq
    filter_upwards [((a b t).e.continuous.continuousAt.comp
      (c.hol _ hx).continuousAt).eventually (d.openImage.eventually_mem hd)] with y hy
    exact congrArg (G t) (readSpec d hy).2.1.symm


private lemma make_speed (hb : b ∈ U) (hV : SmoothHolomorphicField U D V)
    (ha : SmoothIsotopy U V a) {η : ℝ → Forms n Y} {f : ℝ → ι → Y → ℝ} {h : ℝ → Y → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, Metric H (f t))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ChernEquals H (η t) (f t))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
      ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 i (c.param p.2)) (t,x))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom →
      ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => h p.1 (c.param p.2)) (t,x))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (h t ∘ c.param) x v = η t c x (Complex.I • V b t c x) v) :
    ∃ A, FrameSpeed H (a b) A := by
  choose d _hd hd' using fun y : Y => smoothPatchCover (n := n) y
  let W := fun t c z => Complex.I • V b t c z
  let G := fun i t y => -Complex.I * generatorLog
    (f t i ∘ (d y).param) (h t ∘ (d y).param) (W t (d y)) (reader (d y) y)
  have hG (i) (t) (ht : t ∈ Icc (0 : ℝ) 1) (c : Patch n Y) (x) (hx : x ∈ c.dom)
      (hi : c.param x ∈ H.U i) :
      G i t (c.param x) = -Complex.I * generatorLog
        (f t i ∘ c.param) (h t ∘ c.param) (W t c) x :=
    congrArg (-Complex.I * ·) (log_change_chart (hV.law b hb t ht) (hf t ht)
      (h t) i c (d (c.param x)) hx hi (hd' _))
  refine ⟨fun i y t => G i t ((a b t).e y), ?_, ?_⟩

  · intro i c x hx t ht hi
    apply endpoint (G := G i) hb ha c x hx t ht
    intro e z hz he'
    have hi' : e.param z ∈ H.U i := by rw [he']; exact hi
    have hu : ∀ᶠ w in 𝓝 z, w ∈ e.dom ∧ e.param w ∈ H.U i :=
      (e.openDom.eventually_mem hz).and ((e.hol _ hz).continuousAt.eventually
        ((H.isOpen i).eventually_mem hi'))
    have hw : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 e p.2) (t,z) := by
      have h₁ := (hV.smooth e).contDiffAt ((hV.openD.prod e.openDom).mem_nhds
        (show ((b,t),z) ∈ D ×ˢ e.dom from ⟨hV.sub ⟨hb,ht⟩,hz⟩))
      exact (h₁.comp (f := fun p : ℝ × Coord n => ((b,p.1),p.2)) (t,z)
        ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)).const_smul Complex.I
    constructor
    · have h₁ := log_smooth (f := fun r => f r i ∘ e.param)
        (h := fun r => h r ∘ e.param) (W := fun r => W r e)
        (hs t ht i e z hz hi') (hh t ht e z hz) hw
      apply h₁.contDiffWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          (continuousAt_snd.continuousWithinAt).eventually hu] with p hp hp'
        exact hG i _ hp.1 e _ hp'.1 hp'.2
      · exact hG i t ht e z hz hi'
    · have h₁ : ContDiffAt ℝ ∞ (h t ∘ e.param) z :=
        (hh t ht e z hz).comp (f := fun w => (t,w)) z
          (contDiffAt_const.prodMk contDiffAt_id)
      have h₂ : DifferentiableAt ℂ (W t e) z :=
        (((hV.hol b hb t ht e).contDiffAt (e.openDom.mem_nhds hz)).differentiableAt
          (by simp)).const_smul Complex.I
      have h₃ := generatorLog_hol ((hf t ht).1 i e z hz hi') h₁ h₂
        (fun v => (hd t ht e z hz v).trans (he t ht i e z hz hi' (W t e z) v).symm)
      apply (h₃.const_mul (-Complex.I)).congr_of_eventuallyEq
      exact hu.mono fun _ hw => hG i _ ht e _ hw.1 hw.2

  · intro i j y t ht hi hj
    let c := d ((a b t).e y)
    have hc : (a b t).e y ∈ chartSet c := hd' _
    obtain ⟨hx, hy, _⟩ := readSpec c hc
    have hi' : c.param (reader c ((a b t).e y)) ∈ H.U i := by rw [hy]; exact hi
    have hj' : c.param (reader c ((a b t).e y)) ∈ H.U j := by rw [hy]; exact hj
    have ht' := H.hol i j c _ hx hi' hj'
    have hℂ := (ht'.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hv := hℂ.comp_hasDerivWithinAt t (ha.velocity b hb t ht c y hc)
    have hp := hv.congr_of_eventuallyEq (f₁ := fun s => H.τ i j ((a b s).e y))
      (((ha.curve hb y) t ht).eventually (c.openImage.eventually_mem hc) |>.mono
        fun _ hu => congrArg (H.τ i j) (readSpec c hu).2.1.symm)
      (congrArg (H.τ i j) hy.symm)
    apply hp.congr_deriv
    have hs' : f t j ∘ c.param =ᶠ[𝓝 (reader c ((a b t).e y))]
        f t i ∘ c.param + height ∘ (H.τ i j ∘ c.param) := by
      have hcont := (c.hol _ hx).continuousAt
      filter_upwards [hcont ((H.isOpen i).mem_nhds hi'), hcont ((H.isOpen j).mem_nhds hj')]
        with z hzi hzj
      exact (hf t ht).2 i j _ hzi hzj
    have hu := hG i t ht c _ hx hi'
    have hv' := hG j t ht c _ hx hj'
    have hn := H.nonzero i j _ hi' hj'
    have hchg := generatorLog_change ht' hn ((hf t ht).1 i c _ hx hi') hs' (h t ∘ c.param) (W t c)
    rw [hy] at hu hv'
    rw [hu, hv', hchg, ← mul_sub, add_sub_cancel_left, mul_assoc, Function.comp_apply,
      hy, div_mul_cancel₀ _ (H.nonzero i j _ hi hj)]
    simp only [W, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, ContinuousLinearMap.coe_restrictScalars']

end MovingPolarization

/-- A holomorphic isotopy whose complex-rotated velocity has Hamiltonian
h at each time lifts to the polarization. The initial metric determines
the Chern weights on the whole path via the given potentials. -/
theorem timeDependent_polarized_lift [CompactSpace Y] [T2Space Y]
    {η : ℝ → Forms n Y} {p h : ℝ → Y → ℝ}
    (hb : b ∈ U) (hV : SmoothHolomorphicField U D V) (ha : SmoothIsotopy U V a)
    (ho : Kahler (η 0)) (hH : InChernClass H (η 0))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom →
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => p z.1 (c.param z.2)) (t,x))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom →
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => h z.1 (c.param z.2)) (t,x))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      η t c x v w = η 0 c x v w + 2 * (ddc (p t) c x v w - ddc (p 0) c x v w))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (h t ∘ c.param) x v = η t c x (Complex.I • V b t c x) v) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, HolLift H (a b t) L := by
  obtain ⟨g,hg,hg'⟩ := chern_metric ho hH
  let u := fun t => p t - p 0
  let f := fun t i => g i + (u t + u t)
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) (i) (c : Patch n Y) (x) (hx : x ∈ c.dom)
      (hi : c.param x ∈ H.U i) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => f z.1 i (c.param z.2)) (t,x) := by
    have h₁ := (hp t ht c x hx).sub ((hp 0 h0 c x hx).comp
      (f := fun z : ℝ × Coord n => ((0:ℝ),z.2)) (t,x)
        (contDiffAt_const.prodMk contDiffAt_snd))
    exact ((hg.1 i c x hx hi).comp (t,x) contDiffAt_snd).add (h₁.add h₁)
  have hf (t) (ht : t ∈ Icc (0:ℝ) 1) : Metric H (f t) := by
    constructor
    · intro i c x hx hi
      exact (hs t ht i c x hx hi).comp (f := fun z => (t,z)) x
        (contDiffAt_const.prodMk contDiffAt_id)
    · intro i j y hi hj
      simp only [f, Pi.add_apply, hg.2 i j y hi hj]
      ring
  have hc (t) (ht : t ∈ Icc (0:ℝ) 1) : ChernEquals H (η t) (f t) := by
    intro i c x hx hi v w
    have hp' (s) (hs' : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ (p s ∘ c.param) x :=
      (hp s hs' c x hx).comp (f := fun z => (s,z)) x (contDiffAt_const.prodMk contDiffAt_id)
    have hd' : ContDiffAt ℝ ∞ ((p t ∘ c.param) - (p 0 ∘ c.param)) x :=
      (hp' t ht).sub (hp' 0 h0)
    have hd'' : ContDiffAt ℝ ∞ (((p t ∘ c.param) - (p 0 ∘ c.param)) +
        ((p t ∘ c.param) - (p 0 ∘ c.param))) x := hd'.add hd'
    change curvature ((g i ∘ c.param) + (((p t ∘ c.param) - (p 0 ∘ c.param)) +
      ((p t ∘ c.param) - (p 0 ∘ c.param)))) x v w = _
    rw [curvature_add (hg.1 i c x hx hi) hd'', curvature_add hd' hd',
      curvature_sub (hp' t ht) (hp' 0 h0), he t ht c x hx v w, ← hg' i c x hx hi v w]
    change ddc (g i) c x v w + ((ddc (p t) c x v w - ddc (p 0) c x v w) +
      (ddc (p t) c x v w - ddc (p 0) c x v w)) = _
    ring
  obtain ⟨A,hA⟩ := MovingPolarization.make_speed hb hV ha hf hc hs hh hd
  exact hA.lift (ha.zero b hb) (MovingPolarization.joint_cont hb ha)

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
