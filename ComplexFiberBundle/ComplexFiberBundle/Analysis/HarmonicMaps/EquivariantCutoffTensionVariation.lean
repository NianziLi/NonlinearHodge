import ComplexFiberBundle.Analysis.HarmonicMaps.CutoffSheets

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Proposition 5.27.
Realization of the localized tension of h and j ∘ h. The two variations
can be taken on the same interval. We first work on one lifted coordinate
neighborhood, use compactness twice for the potential positivity condition
and the support of the cutoff, and then extend over disjoint deck sheets.
The velocity identities are in isometric target charts at every lift.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open Cutoff

variable {d n m : ℕ}
  {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
  {N : Type*} [TopologicalSpace N] [MeasurableSpace N] {ν : Measure N}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ} {o : Y}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  [MulAction Γ N] [MulAction Γ (Pot K o)]
  {A : MetricAtlas d σ} {B : MetricAtlas n ν}

private lemma commonTime (C : SheetCover A Γ U) (hY : ComplexCharts m Y)
    {j : N → Pot K o} {h : U → N} (hj : Immersion B j) (hh : SmoothLift C B h)
    (i : S) (p : N) {W : Set S} (hW : IsOpen W) (hw : W ⊆ (A.c i).source)
    (hp : ∀ z ∈ (A.c i).target, (A.c i).symm z ∈ W →
      h (C.lift i z) ∈ (B.c p).source)
    {χ : S → ℝ} (hc : BaseCutoff A W χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ z ∈ (A.c i).target,
      (A.c i).symm z ∈ W →
      moveN A B i p (nView C B h i p) χ (t,z) ∈ (B.c p).target ∧
      Admissible K o (movePot A K o i (pView C j h i) χ (t,z)) := by
  let c := A.c i
  let b := B.c p
  let J := c '' tsupport χ
  let u := nView C B h i p
  let v := pView C j h i
  let X := moveN A B i p u χ
  let V := movePot A K o i v χ
  let good (t : ℝ) (z : Rn d) := X (t,z) ∈ b.target ∧ Admissible K o (V (t,z))
  have hk : IsCompact (tsupport χ) := hc.2.1
  have hJ : IsCompact J := hk.image_of_continuousOn
    (c.continuousOn.mono (fun _ hs => hw (hc.2.2.1 hs)))
  have hv (z : Rn d) : Admissible K o (v z) := gaugeGood (j (h (C.lift i z)))
  have hzJ : ∀ z ∈ J, z ∈ c.target ∧ c.symm z ∈ W := by
    rintro _ ⟨s,hs,rfl⟩
    have hs' := hc.2.2.1 hs
    exact ⟨c.map_source (hw hs'), by rwa [c.left_inv (hw hs')]⟩
  have hnear (z : Rn d) (hz : z ∈ c.target) (hs : c.symm z ∈ W) :
      ∀ᶠ w in 𝓝 z, w ∈ c.target ∧ c.symm w ∈ W :=
    inter_mem (c.open_target.mem_nhds hz)
      ((c.symm.continuousAt hz).tendsto (hW.mem_nhds hs))
  have hV (z : Rn d) (hz : z ∈ c.target) (hs : c.symm z ∈ W) (t : ℝ) :
      FiberSmooth K V (t,z) := by
    have hu := viewSmooth C hj hh i z hz p (hp z hz hs)
    exact movePotSmooth A K hY o i hz hu.2 (hv z).2.2 (hc.2.2.2 i z hz) t
  have hg : ∀ z ∈ J, ∀ᶠ r in 𝓝 ((0 : ℝ),z), good r.1 r.2 := by
    intro z hjz
    obtain ⟨hz,hs⟩ := hzJ z hjz
    have hbp := hp z hz hs
    have hu := viewSmooth C hj hh i z hz p hbp
    have hx : ContDiffAt ℝ ∞ X ((0 : ℝ),z) :=
      moveNSmooth A B i p hz hu.1 (b.map_source hbp) (hc.2.2.2 i z hz) 0
    have h0 : X (0,z) ∈ b.target := by
      have e : X (0,z) = u z := moveNFixed A B i p u χ 0 z (Or.inl rfl)
      rw [e]
      exact b.map_source hbp
    have h0v : positivePot K (V (0,z)) := by
      have e : V (0,z) = v z := movePotFixed A K o i v χ 0 z (Or.inl rfl)
      rw [e]
      exact (hv z).2.2
    have hx' : ∀ᶠ r in 𝓝 ((0 : ℝ),z), X r ∈ b.target :=
      hx.continuousAt.tendsto (b.open_target.mem_nhds h0)
    have hb := positivePotNear K (hV z hz hs 0) h0v
    filter_upwards [hx',hb,(continuous_snd.tendsto ((0 : ℝ),z)).eventually
      (hnear z hz hs)] with r hr hr' hs'
    refine ⟨hr,?_,(hV r.2 hs'.1 hs'.2 r.1).slice,hr'⟩
    change v r.2 o + r.1 * (χ (c.symm r.2) *
      (rawTrace A K i v r.2 o - rawTrace A K i v r.2 o)) = 0
    rw [(hv r.2).1,sub_self,mul_zero,mul_zero,add_zero]
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ J, good t z :=
    tube (R := good) hJ hg
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (show {t | ∀ z ∈ J, good t z} ∈ 𝓝 (0 : ℝ) from he)
  refine ⟨ε,hε,?_⟩
  intro t ht z hz hs
  change good t z
  by_cases h : c.symm z ∈ tsupport χ
  · have ht' : t ∈ Metric.ball (0 : ℝ) ε := by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    exact hball ht' z ⟨c.symm z,h,c.right_inv hz⟩
  · have e := cutoffZero h
    have e₁ : X (t,z) = u z := moveNFixed A B i p u χ t z (Or.inr e)
    have e₂ : V (t,z) = v z := movePotFixed A K o i v χ t z (Or.inr e)
    unfold good
    rw [e₁,e₂]
    exact ⟨b.map_source (hp z hz hs),hv z⟩

/-- The two families realize the two localized tension fields simultaneously.
The common neighborhood is chosen before the cutoff. Every point of the
cover occurs on a unique translated sheet in the velocity formula. -/
theorem equivariantCutoffTensionVariation
    [ConnectedSpace Y] [T2Space N] [BorelSpace N]
    (A : MetricAtlas d σ) (C : SheetCover A Γ U) (B : MetricAtlas n ν)
    (j : N → Pot K o) (h : U → N)
    (hY : ComplexCharts m Y) (hN : NIsometries Γ B) (hP : PIsometries Γ K o)
    (hj : Immersion B j) (ej : ∀ a : Γ, ∀ p, j (a • p) = a • j p)
    (hh : SmoothLift C B h) (eh : ∀ a : Γ, ∀ y, h (a • y) = a • h y)
    (x : U) :
    ∃ W : Set S, C.proj x ∈ W ∧ EvenChart C (C.proj x) W ∧
      ∀ χ : S → ℝ, BaseCutoff A W χ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ (F : ℝ → U → N) (G : ℝ → U → Pot K o),
        F 0 = h ∧ G 0 = j ∘ h ∧
        (∀ t : ℝ, ∀ a : Γ, ∀ y : U,
          F t (a • y) = a • F t y ∧ G t (a • y) = a • G t y) ∧
        (∀ t : ℝ, ∀ y : U, C.proj y ∉ tsupport χ →
          F t y = h y ∧ G t y = j (h y)) ∧
        ∀ s : S, RealizedAt C B j h χ ε F G s := by
  let i := C.proj x
  let c := A.c i
  let z₀ := c i
  let p := h (C.lift i z₀)
  let b := B.c p
  have hi : i ∈ c.source := A.center i
  have hz₀ : z₀ ∈ c.target := c.map_source hi
  have hp₀ : h (C.lift i z₀) ∈ b.source := B.center p
  have hn : ∀ᶠ z in 𝓝 z₀, h (C.lift i z) ∈ b.source := (hh i z₀ hz₀ p hp₀).1
  have hbase : {s : S | s ∈ c.source ∧ h (C.lift i (c s)) ∈ b.source} ∈ 𝓝 i :=
    inter_mem (c.open_source.mem_nhds hi) ((c.continuousAt hi).tendsto.eventually hn)
  obtain ⟨W,hsub,hW,hiW⟩ := mem_nhds_iff.mp hbase
  have hw : W ⊆ c.source := fun _ hs => (hsub hs).1
  have hp : ∀ z ∈ c.target, c.symm z ∈ W → h (C.lift i z) ∈ b.source := by
    intro z hz hs
    have he := (hsub hs).2
    rwa [c.right_inv hz] at he
  refine ⟨W,hiW,evenlyCovered C i hW hw,?_⟩
  intro χ hc
  obtain ⟨ε,hε,hgood⟩ := commonTime C hY hj hh i p hW hw hp hc
  let u := nView C B h i p
  let v := pView C j h i
  let X := moveN A B i p u χ
  let V := movePot A K o i v χ
  let l (t : ℝ) (z : Rn d) := b.symm (X (t,z))
  let r (t : ℝ) (z : Rn d) := restore (j (h (C.lift i z))) (V (t,z))
  let F := paste C i hw h l
  let G := paste C i hw (j ∘ h) r
  have ecomp : ∀ a : Γ, ∀ y, (j ∘ h) (a • y) = a • (j ∘ h) y := by
    intro a y
    simp only [Function.comp_apply,eh,ej]
  have hF : ∀ t, ∀ a : Γ, ∀ y, F t (a • y) = a • F t y :=
    equivariantPaste C i hw h l eh
  have hG : ∀ t, ∀ a : Γ, ∀ y, G t (a • y) = a • G t y :=
    equivariantPaste C i hw (j ∘ h) r ecomp
  have fixed (t : ℝ) (y : U) (e : t = 0 ∨ χ (C.proj y) = 0) :
      F t y = h y ∧ G t y = j (h y) := by
    constructor
    · apply pasteFixed C i hw h l eh t y
      intro hy
      let z := c (C.proj y)
      have hz : z ∈ c.target := c.map_source (hw hy)
      have hz' : c.symm z = C.proj y := c.left_inv (hw hy)
      have hs : c.symm z ∈ W := hz'.symm ▸ hy
      have he : t = 0 ∨ χ (c.symm z) = 0 := by rwa [hz']
      have ht : X (t,z) = u z := moveNFixed A B i p u χ t z he
      change b.symm (X (t,z)) = h (C.lift i z)
      rw [ht]
      exact b.left_inv (hp z hz hs)
    · apply pasteFixed C i hw (j ∘ h) r ecomp t y
      intro hy
      let z := c (C.proj y)
      have hz' : c.symm z = C.proj y := c.left_inv (hw hy)
      have he : t = 0 ∨ χ (c.symm z) = 0 := by rwa [hz']
      have ht : V (t,z) = v z := movePotFixed A K o i v χ t z he
      change restore (j (h (C.lift i z))) (V (t,z)) = j (h (C.lift i z))
      rw [ht]
      exact gaugeInjective (gaugeRestore _ _ (gaugeGood (j (h (C.lift i z)))))
  have hout (t : ℝ) (y : U) (hy : C.proj y ∉ tsupport χ) :
      F t y = h y ∧ G t y = j (h y) := fixed t y (Or.inr (cutoffZero hy))
  refine ⟨ε,hε,F,G,funext (fun y => (fixed 0 y (Or.inl rfl)).1),
    funext (fun y => (fixed 0 y (Or.inl rfl)).2),
    fun t a y => ⟨hF t a y,hG t a y⟩,hout,?_⟩
  intro s
  by_cases hs : s ∈ W
  · let z := c s
    have hz : z ∈ c.target := c.map_source (hw hs)
    have he : c.symm z = s := c.left_inv (hw hs)
    have hs' : c.symm z ∈ W := he.symm ▸ hs
    have hb := hp z hz hs'
    have hnz : ∀ᶠ w in 𝓝 z, w ∈ c.target ∧ c.symm w ∈ W :=
      inter_mem (c.open_target.mem_nhds hz)
        ((c.symm.continuousAt hz).tendsto (hW.mem_nhds hs'))
    have hloc (t : ℝ) (ht : |t| < ε) (w : Rn d) (hw' : w ∈ c.target)
        (hsw : c.symm w ∈ W) :
        F t (C.lift i w) ∈ b.source ∧ B.c p (F t (C.lift i w)) = X (t,w) ∧
        gauge (G t (C.lift i w)) = V (t,w) := by
      have hf : F t (C.lift i w) = l t w := by
        simpa only [one_smul] using pasteLift C i hw h l t (1 : Γ) w hw' hsw
      have hg : G t (C.lift i w) = r t w := by
        simpa only [one_smul] using pasteLift C i hw (j ∘ h) r t (1 : Γ) w hw' hsw
      have hq := hgood t ht w hw' hsw
      rw [hf,hg]
      exact ⟨b.map_target hq.1,b.right_inv hq.1,gaugeRestore _ _ hq.2⟩
    rw [← he]
    apply realizedOfFormula C hY hN hP hj hh hε hF hG i z p hz hb (hc.2.2.2 i z hz)
    intro t ht
    have htime : ∀ᶠ w : ℝ in 𝓝 t, |w| < ε :=
      (continuous_abs.tendsto t) (isOpen_Iio.mem_nhds
        (show |t| ∈ Iio ε from ht))
    filter_upwards [(continuous_fst.tendsto (t,z)).eventually htime,
      (continuous_snd.tendsto (t,z)).eventually hnz] with q htq hzq
    exact hloc q.1 htq q.2 hzq.1 hzq.2
  · have hs' : s ∉ tsupport χ := fun hχ => hs (hc.2.2.1 hχ)
    let e := A.c s
    let z := e s
    let p' := h (C.lift s z)
    have he : s ∈ e.source := A.center s
    have hz : z ∈ e.target := e.map_source he
    have hz' : e.symm z = s := e.left_inv he
    have hp' : h (C.lift s z) ∈ (B.c p').source := B.center p'
    have hs'' : e.symm z ∉ tsupport χ := by rwa [hz']
    have hc' : IsClosed (tsupport χ) := isClosed_closure
    have hnz : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ e.symm w ∉ tsupport χ :=
      inter_mem (e.open_target.mem_nhds hz)
        ((e.symm.continuousAt hz).tendsto (hc'.isOpen_compl.mem_nhds hs''))
    have hchart := (hh s z hz p' hp').1
    have hres : RealizedAt C B j h χ ε F G (e.symm z) := by
      apply realizedOfFormula C hY hN hP hj hh hε hF hG s z p' hz hp'
        (hc.2.2.2 s z hz)
      intro t _
      filter_upwards [(continuous_snd.tendsto (t,z)).eventually hnz,
        (continuous_snd.tendsto (t,z)).eventually hchart] with q hq hbq
      have hproj : C.proj (C.lift s q.2) ∉ tsupport χ := by
        rw [C.inverse s q.2 hq.1]
        exact hq.2
      have hfix := hout q.1 (C.lift s q.2) hproj
      have hzero := cutoffZero hq.2
      rw [hfix.1,hfix.2]
      refine ⟨hbq,?_,?_⟩
      · exact (moveNFixed A B s p' (nView C B h s p') χ q.1 q.2 (Or.inr hzero)).symm
      · exact (movePotFixed A K o s (pView C j h s) χ q.1 q.2 (Or.inr hzero)).symm
    rwa [hz'] at hres

end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end