import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothIsotopy
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeLieDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace IsotopyCalculus

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma spaceD {q : ℝ → X → Z} {s : ℝ} {x : X}
    (h : DifferentiableAt ℝ (Function.uncurry q) (s,x)) (v : X) :
    fderiv ℝ (q s) x v = fderiv ℝ (Function.uncurry q) (s,x) (0,v) := by
  have hc : HasFDerivAt (fun _ : X => s) (0 : X →L[ℝ] ℝ) x := hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun y : X => y) (ContinuousLinearMap.id ℝ X) x := hasFDerivAt_id _
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x (hc.prodMk hi)).fderiv v

private lemma jointSpeed {c : ℝ → X} {s : ℝ} {v : X} (h : HasDerivAt c v s) :
    HasDerivAt (fun u => (u,c u)) (1,v) s := by
  have h' : HasFDerivAt (fun u => (u,c u))
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ v)) s :=
    (hasDerivAt_id' s).prodMk h
  have h'' := h'.hasDerivAt
  change HasDerivAt (fun u => (u,c u)) ((1 : ℝ) • (1 : ℝ),(1 : ℝ) • v) s at h''
  simpa only [one_smul] using h''

private lemma constArg {q : ℝ → X →L[ℝ] Z} {s : ℝ} {q' : X →L[ℝ] Z}
    (h : HasDerivAt q q' s) (v : X) :
    HasDerivAt (fun u => q u v) (q' v) s := by
  simpa only [map_zero,add_zero] using h.clm_apply (hasDerivAt_const s v)

/-- The two orders of differentiating a smooth local flow agree. -/
private lemma movingD {q : ℝ → X → X} {s : ℝ} {x : X}
    (hq : ContDiffAt ℝ ∞ (Function.uncurry q) (s,x))
    {V : X → X} (hv : ∀ᶠ z in 𝓝 x, HasDerivAt (fun u => q u z) (V z) s)
    (v : X) :
    HasDerivAt (fun u => fderiv ℝ (q u) x v) (fderiv ℝ V x v) s := by
  let Q := Function.uncurry q
  have hd : DifferentiableAt ℝ (fderiv ℝ Q) (s,x) :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ Q) (s,x) from
      hq.fderiv_right (by simp)).differentiableAt (by simp)
  have hn : ∀ᶠ p in 𝓝 (s,x), DifferentiableAt ℝ Q p := by
    have h1 : ContDiffAt ℝ 1 Q (s,x) := hq.of_le (by simp)
    filter_upwards [h1.eventually (by simp)] with p hp using hp.differentiableAt (by simp)
  have hs : ContinuousAt (fun z : X => (s,z)) x :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have he : V =ᶠ[𝓝 x] fun z => fderiv ℝ Q (s,z) (1,0) := by
    filter_upwards [hv,hs.eventually hn] with z hz hd'
    have hh := hd'.hasFDerivAt.comp_hasDerivAt s (jointSpeed (hasDerivAt_const s z))
    exact hz.unique hh
  have hxc : HasFDerivAt (fun _ : X => s) (0 : X →L[ℝ] ℝ) x := hasFDerivAt_const _ _
  have hXi : HasFDerivAt (fun z : X => z) (ContinuousLinearMap.id ℝ X) x := hasFDerivAt_id _
  have hxx := hd.hasFDerivAt.comp x (hxc.prodMk hXi)
  have hV : fderiv ℝ V x v = fderiv ℝ (fderiv ℝ Q) (s,x) (0,v) (1,0) := by
    rw [he.fderiv_eq]
    have h := hxx.clm_apply
      (show HasFDerivAt (fun _ : X => ((1 : ℝ),(0 : X))) (0 : X →L[ℝ] ℝ × X) x from
        hasFDerivAt_const _ _)
    have hh := DFunLike.congr_fun h.fderiv v
    exact hh.trans (by simp)
  have ht := constArg (hd.hasFDerivAt.comp_hasDerivAt s
    (jointSpeed (hasDerivAt_const s x))) ((0 : ℝ),v)
  rw [hV,hq.isSymmSndFDerivAt (by simp) (0,v) (1,0)]
  apply ht.congr_of_eventuallyEq
  have hc : ContinuousAt (fun u : ℝ => (u,x)) s :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hc.eventually hn] with u hu
  exact spaceD (q := q) hu v

variable {n : ℕ}

private lemma cartan {A : Coord n → Bilinear n} {V : Coord n → Coord n}
    {U : Set (Coord n)} {x : Coord n} (hA : LocalKahler U A) (hu : U ∈ 𝓝 x)
    (hV : DifferentiableAt ℝ V x) (a b : Coord n) :
    exteriorOne (fun z => A z (V z)) x a b =
      fderiv ℝ A x (V x) a b + A x (fderiv ℝ V x a) b + A x a (fderiv ℝ V x b) := by
  have hd := (hA.1.contDiffAt hu).differentiableAt (by simp)
  have hx := hA.2.2 x (mem_of_mem_nhds hu)
  have halt (v : Coord n) : fderiv ℝ A x a v v = 0 := by
    have he : (fun z => A z v v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hu] with z hz using (hA.2.2 z hz).1 v
    have hc : HasFDerivAt (fun _ : Coord n => v) (0 : Coord n →L[ℝ] Coord n) x :=
      hasFDerivAt_const _ _
    have ht := (hd.hasFDerivAt.clm_apply hc).clm_apply hc
    have h := DFunLike.congr_fun (ht.fderiv.symm.trans he.fderiv_eq) a
    simpa using h
  have hskew : fderiv ℝ A x a b (V x) + fderiv ℝ A x a (V x) b = 0 := by
    simpa only [map_add,add_apply,halt,zero_add,add_zero] using halt (V x + b)
  have hskew' : A x (fderiv ℝ V x b) a + A x a (fderiv ℝ V x b) = 0 := by
    simpa only [map_add,add_apply,hx.1,zero_add,add_zero] using
      hx.1 (a + fderiv ℝ V x b)
  unfold exteriorOne
  rw [(hd.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  linarith only [hx.2.2.2 (V x) a b,hskew,hskew']

private lemma stationary {A : ℝ → Coord n → Bilinear n} {q : ℝ → Coord n → Coord n}
    {V : Coord n → Coord n} {s : ℝ} {x : Coord n} {U : Set (Coord n)}
    (hA : DifferentiableAt ℝ (Function.uncurry A) (s,x))
    (hK : LocalKahler U (A s)) (hu : U ∈ 𝓝 x)
    (hq : ContDiffAt ℝ ∞ (Function.uncurry q) (s,x))
    (he : q s =ᶠ[𝓝 x] id) (hV : DifferentiableAt ℝ V x)
    (hv : ∀ᶠ z in 𝓝 x, HasDerivAt (fun u => q u z) (V z) s)
    (a b : Coord n)
    (ht : HasDerivAt (fun u => A u x a b)
      (-exteriorOne (fun z => A s z (V z)) x a b) s) :
    HasDerivAt (fun u => A u (q u x) (fderiv ℝ (q u) x a) (fderiv ℝ (q u) x b)) 0 s := by
  let D := fderiv ℝ (Function.uncurry A) (s,x)
  have h0 : q s x = x := he.eq_of_nhds
  have hf : HasFDerivAt (Function.uncurry A) D (s,q s x) := by
    rw [h0]
    exact hA.hasFDerivAt
  have ha : HasDerivAt (fun u => A u (q u x)) (D (1,V x)) s :=
    by
      have hh := HasFDerivAt.comp_hasDerivAt (E := Bilinear n) (l := Function.uncurry A) (l' := D) s hf (jointSpeed hv.self_of_nhds)
      exact hh
  have hm : HasDerivAt (fun u => A u x) (D (1,0)) s :=
    by
      have hh := HasFDerivAt.comp_hasDerivAt (E := Bilinear n) (l := Function.uncurry A) (l' := D) s hA.hasFDerivAt (jointSpeed (hasDerivAt_const s x))
      exact hh
  have htime := (constArg (constArg hm a) b).unique ht
  rw [cartan hK hu hV a b] at htime
  have hdx : D (1,V x) = D (1,0) + fderiv ℝ (A s) x (V x) := by
    rw [spaceD (q := A) hA]
    change D _ = D _ + D (0,V x)
    rw [← map_add]
    simp
  have h := (ha.clm_apply (movingD hq hv a)).clm_apply (movingD hq hv b)
  simp only [h0,he.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,hdx,
    add_apply] at h
  apply h.congr_deriv
  linarith only [htime]

end IsotopyCalculus

open IsotopyCalculus

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {D : Set (E × ℝ)} {V : E → ℝ → Patch n Y → Coord n → Coord n}
    {a : E → ℝ → Bihol n Y}

namespace SmoothIsotopy

variable (h : SmoothIsotopy U V a) {b : E} (hb : b ∈ U)
    {t : ℝ} (ht : t ∈ Icc 0 1)

private def chartFlow (a : E → ℝ → Bihol n Y) (b : E) (c d : Patch n Y)
    (s : ℝ) (z : Coord n) : Coord n := reader d ((a b s).e (c.param z))

include h hb ht in
private lemma chartFlow_smooth (c d : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (hy : (a b t).e (c.param x) ∈ chartSet d) :
    ContDiffWithinAt ℝ ∞ (Function.uncurry (chartFlow a b c d))
      (Icc 0 1 ×ˢ univ) (t,x) := by
  let k := fun p : ℝ × Coord n => ((b,p.1),p.2)
  let S := {p : (E × ℝ) × Coord n | p.1.1 ∈ U ∧ p.1.2 ∈ Icc 0 1 ∧ p.2 ∈ c.dom ∧
    (a p.1.1 p.1.2).e (c.param p.2) ∈ chartSet d}
  have hk : ContDiffAt ℝ ∞ k (t,x) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  have ht' : k (t,x) ∈ S := ⟨hb,ht,hx,hy⟩
  have h1 := (h.smooth c d _ ht').comp _ hk.contDiffWithinAt
    (show MapsTo k (k ⁻¹' S) S from fun _ h' => h')
  apply h1.mono_of_mem_nhdsWithin
  let m := fun p : ℝ × Coord n => ((b,p.1),c.param p.2)
  have hm : ContinuousAt m (t,x) :=
    (continuousAt_const.prodMk_nhds continuousAt_fst).prodMk_nhds
      ((c.hol x hx).continuousAt.comp continuousAt_snd)
  have hst : MapsTo m (Icc 0 1 ×ˢ (univ : Set (Coord n))) ((U ×ˢ Icc 0 1) ×ˢ univ) :=
    fun _ hp => ⟨⟨hb,hp.1⟩,mem_univ _⟩
  have hc := (h.continuous _ (hst (show (t,x) ∈ Icc 0 1 ×ˢ univ from
    ⟨ht,mem_univ _⟩))).comp hm.continuousWithinAt hst
  have hdom : ∀ᶠ p : ℝ × Coord n in 𝓝[Icc 0 1 ×ˢ univ] (t,x), p.2 ∈ c.dom :=
    (continuous_snd.continuousAt (x := (t,x))).continuousWithinAt.tendsto (c.openDom.mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin,hdom,hc.tendsto (d.openImage.mem_nhds hy)]
    with p hp hp' hp'' using ⟨hb,hp.1,hp',hp''⟩

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma chartFlow_at (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    chartFlow a b c (move (a b t) c) t x = x :=
  (Classical.choose_spec (patchInverse (move (a b t) c))).1 x hx

variable (hV : SmoothHolomorphicField U D V) (η : E → ℝ → Forms n Y)
    (hη : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : (E × ℝ) × Coord n => η p.1.1 p.1.2 c p.2) (D ×ˢ c.dom))
    (hK : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hd : ∀ b ∈ U, ∀ t ∈ Icc 0 1, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      HasDerivAt (fun s => η b s c x v w)
        (-exteriorOne (fun z => η b t c z (V b t c z)) x v w) t)

include h hb ht hV hK in
private lemma pull_germ (c d : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (hy : (a b t).e (c.param x) ∈ chartSet d) (v w : Coord n) :
    (fun s => pull (a b s) (η b s) c x v w) =ᶠ[𝓝[Icc 0 1] t]
      (fun s => η b s d (chartFlow a b c d s x)
        (fderiv ℝ (chartFlow a b c d s) x v) (fderiv ℝ (chartFlow a b c d s) x w)) := by
  have hnear := (h.curve hb (c.param x) t ht).tendsto (d.openImage.mem_nhds hy)
  filter_upwards [self_mem_nhdsWithin,hnear] with s hs hs'
  let e := move (a b s) c
  obtain ⟨hz,hg,he⟩ := transition_data e d (z := x) hx hs'
  exact (hK b s (hV.sub ⟨hb,hs⟩)).2 e d x (changeParam e d) hx hz hg he v w

include hb ht hV hη in
omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y] in
private lemma coeff_smooth (d : Patch n Y) {x : Coord n} (hx : x ∈ d.dom) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => η b s d)) (t,x) := by
  have ha := (hη d).contDiffAt
    ((hV.openD.prod d.openDom).mem_nhds (show ((b,t),x) ∈ D ×ˢ d.dom from
      ⟨hV.sub ⟨hb,ht⟩,hx⟩))
  have hk : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => ((b,p.1),p.2)) (t,x) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  exact ha.comp (t,x) hk

include h hb ht hV hη hK in
private lemma pull_continuous (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (v w : Coord n) :
    ContinuousWithinAt (fun s => pull (a b s) (η b s) c x v w) (Icc 0 1) t := by
  let d := move (a b t) c
  let q := chartFlow a b c d
  have hy : (a b t).e (c.param x) ∈ chartSet d := ⟨x,hx,rfl⟩
  have hq := h.chartFlow_smooth hb ht c d hx hy
  have hu : ContinuousWithinAt (fun s => fderiv ℝ (q s) x) (Icc 0 1) t := by
    have hh := ContDiffWithinAt.fderivWithin (m := 0) (f := q) (g := fun _ => x)
      hq contDiffWithinAt_const uniqueDiffOn_univ (by simp) ht (fun _ _ => mem_univ _)
    simpa only [fderivWithin_univ] using hh.continuousWithinAt
  have hf : ContinuousWithinAt (fun s => (s,q s x)) (Icc 0 1) t := by
    have hu' : ContinuousWithinAt (fun s => q s x) (Icc 0 1) t :=
      hq.continuousWithinAt.comp (f := fun s => (s,x))
        (continuousWithinAt_id.prodMk_nhds continuousWithinAt_const)
        (fun _ hs => ⟨hs,mem_univ _⟩)
    exact continuousWithinAt_id.prodMk_nhds hu'
  have ha : ContinuousAt (Function.uncurry (fun s => η b s d)) (t,q t x) := by
    rw [show q t x = x from chartFlow_at (a := a) (b := b) (t := t) c hx]
    exact (coeff_smooth hb ht hV η hη d hx).continuousAt
  have hs : ContinuousWithinAt (fun s => η b s d (q s x)) (Icc 0 1) t :=
    ha.comp_continuousWithinAt (f := fun s => (s,q s x)) hf
  have he := pull_germ h hb ht hV η hK c d hx hy v w
  exact ((hs.clm_apply (hu.clm_apply continuousWithinAt_const)).clm_apply
    (hu.clm_apply continuousWithinAt_const)).congr_of_eventuallyEq he (he.eq_of_nhdsWithin ht)

include h hb hV hη hK hd in
private lemma pull_stationary (ht' : t ∈ Ioo 0 1)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) (v w : Coord n) :
    HasDerivAt (fun s => pull (a b s) (η b s) c x v w) 0 t := by
  let d := move (a b t) c
  let q := chartFlow a b c d
  have ht : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht'
  have hm : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
  have hy : (a b t).e (c.param x) ∈ chartSet d := ⟨x,hx,rfl⟩
  have hq : ContDiffAt ℝ ∞ (Function.uncurry q) (t,x) :=
    (h.chartFlow_smooth hb ht c d hx hy).contDiffAt (prod_mem_nhds hm univ_mem)
  have he : q t =ᶠ[𝓝 x] id := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact chartFlow_at (a := a) (b := b) (t := t) c hz
  have hv : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s => q s z) (V b t d z) t := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    have hd' := (h.velocity b hb t ht d (c.param z) ⟨z,hz,rfl⟩).hasDerivAt hm
    change HasDerivAt (fun s => q s z) (V b t d (q t z)) t at hd'
    rw [show q t z = z from chartFlow_at (a := a) (b := b) (t := t) c hz] at hd'
    exact hd'
  have hZ : DifferentiableAt ℝ (V b t d) x :=
    ((hV.hol b hb t ht d).contDiffAt (d.openDom.mem_nhds hx)).differentiableAt
      (by simp) |>.restrictScalars ℝ
  have ha := (coeff_smooth hb ht hV η hη d hx).differentiableAt (by simp)
  have hb' := stationary (A := fun s => η b s d) ha
    ((hK b t (hV.sub ⟨hb,ht⟩)).1 d) (d.openDom.mem_nhds hx) hq he hZ hv v w
    (hd b hb t ht d x hx v w)
  apply hb'.congr_of_eventuallyEq
  have hg := pull_germ h hb ht hV η hK c d hx hy v w
  rwa [nhdsWithin_eq_nhds.mpr hm] at hg

include h hV hη hK hd in
/-- Integrating the infinitesimal transport equation along the flow gives
the original form. Differentiation is performed in the open interval.
Continuity of the spatial differential in time treats both endpoints. -/
theorem pullback : ∀ b ∈ U, ∀ t ∈ Icc 0 1,
    pull (a b t) (η b t) = η b 0 := by
  intro b hb t ht
  have h0 : pull (a b 0) (η b 0) = η b 0 := by
    funext c
    exact congrArg (η b 0) (show move (a b 0) c = c from
      Patch.ext rfl (funext fun z => h.zero b hb (c.param z)))
  refine Eq.trans ?_ h0
  funext c x
  ext v w
  by_cases hx : x ∈ c.dom
  · rcases ht.1.eq_or_lt with htz|htz
    · rw [htz]
    let f := fun s => pull (a b s) (η b s) c x v w
    have hc : ContinuousOn f (Icc 0 t) := fun s hs =>
      (pull_continuous h hb ⟨hs.1,hs.2.trans ht.2⟩ hV η hη hK c hx v w).mono
        (Icc_subset_Icc_right ht.2)
    obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) htz hc
      (fun s hs => pull_stationary h hb hV η hη hK hd ⟨hs.1,hs.2.trans_le ht.2⟩ c hx v w)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right
      (sub_ne_zero.mpr htz.ne'))
  · have hz (s) (hs : s ∈ Icc 0 1) : pull (a b s) (η b s) c x = 0 :=
      ((hK b s (hV.sub ⟨hb,hs⟩)).1 (move (a b s) c)).2.1 x hx
    rw [hz t ht,hz 0 ⟨le_rfl,zero_le_one⟩]

end SmoothIsotopy
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
