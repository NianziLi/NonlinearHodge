import ComplexFiberBundle.Geometry.Mabuchi.CovariantTrace
import ComplexFiberBundle.Geometry.Mabuchi.DeckVariations

/-!
Li–Sheng, arXiv 2602.13838v3, §5, harmonic maps to the Mabuchi manifold.
Realization of tangent tests in the finite-dimensional charts and the
smooth-function charts of the normalized potential manifold.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi.Equivariant

variable {d n m l : ℕ}
  {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {A : MetricAtlas d σ}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]

private lemma alongLine {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E → X} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hd := lineHas (f := f) x v 0 (by simpa only [zero_smul, add_zero] using hf)
  simpa only [zero_smul, add_zero] using hd

/-- Smoothness of the maps giving the action on the finite-dimensional
target, tested on its coordinate parametrizations. -/
def SmoothNAction (Γ : Type*) [Group Γ] (n : ℕ) (N : Type*)
    [TopologicalSpace N] [ChartedSpace (Rn n) N] [MulAction Γ N] : Prop :=
  ∀ (a : Γ) (p : N) (z : Rn n), z ∈ (chartAt (Rn n) p).target →
    SmoothNAt n (fun w => a • (chartAt (Rn n) p).symm w) z

private lemma nComp {q : Rn l → N} {φ : Rn d → Rn l} {p : Rn d}
    (hφ : ContDiffAt ℝ ∞ φ p) (hq : SmoothNAt n q (φ p)) :
    SmoothNAt n (q ∘ φ) p :=
  ⟨hq.1.comp hφ.continuousAt, hq.2.comp p hφ⟩

private lemma nCongr {q r : Rn d → N} {p : Rn d}
    (hq : SmoothNAt n q p) (h : r =ᶠ[𝓝 p] q) : SmoothNAt n r p := by
  refine ⟨hq.1.congr h.symm, ?_⟩
  rw [h.eq_of_nhds]
  exact hq.2.congr_of_eventuallyEq
    (h.mono fun _ hy => congrArg (fun y => chartAt (Rn n) (q p) y) hy)

private lemma potentialComp {q : Rn l → H0 K} {φ : Rn d → Rn l} {p : Rn d}
    (hφ : ContDiffAt ℝ ∞ φ p) (hq : SmoothPlotAt q (φ p)) :
    SmoothPlotAt (q ∘ φ) p := by
  refine ⟨hq.1.comp p hφ, ?_⟩
  intro y
  let z := chartAt (Cn m) y y
  have h1 : ContDiffAt ℝ ∞ (fun w : Rn d × Cn m => φ w.1) (p, z) :=
    hφ.comp (p, z) contDiffAt_fst
  exact (hq.2 y).comp (p, z) (h1.prodMk contDiffAt_snd)

private lemma potentialCongr {q r : Rn d → H0 K} {p : Rn d}
    (hq : SmoothPlotAt q p) (h : r =ᶠ[𝓝 p] q) : SmoothPlotAt r p := by
  refine ⟨hq.1.congr_of_eventuallyEq (h.mono fun _ hy => congrArg H0.coord hy), ?_⟩
  intro y
  apply (hq.2 y).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (p, chartAt (Cn m) y y)).eventually h]
    with w hw
  let b := (chartAt (Cn m) y).symm w.2
  exact congrArg (fun a : H0 K => (a.coord.1 b, a.coord.2 b)) hw

/-! Li–Sheng, §5. A local addition in the normalized graph is obtained
by adding the three underlying functions and then translating by a
constant. The slope of the Monge–Ampère energy is computed from the
mixed determinants of the actual background metric. -/

namespace Potential

variable [T2Space Y] [ConnectedSpace Y]

private lemma integrableContinuous (μ : Measure Y) [IsFiniteMeasure μ]
    (f : C(Y,ℝ)) : Integrable (fun y => f y) μ := by
  refine (integrable_const (μ := μ) ‖f‖).mono' f.continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => f.norm_coe_le_norm y

private def integrate (μ : Measure Y) [IsFiniteMeasure μ] : C(Y,ℝ) →L[ℝ] ℝ := by
  let L : C(Y,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => integral_add (integrableContinuous μ f) (integrableContinuous μ g)
      map_smul' := by
        intro r f
        change (∫ y, r * f y ∂μ) = r * ∫ y, f y ∂μ
        exact integral_const_mul r _ }
  refine Families.boundedLinear (E := C(Y,ℝ)) (X := ℝ) L (μ.real univ) ?_
  intro f
  change ‖∫ y, f y ∂μ‖ ≤ μ.real univ * ‖f‖
  calc
    _ ≤ ∫ y, ‖f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Y, ‖f‖ ∂μ := integral_mono (integrableContinuous μ f).norm
      (integrable_const _) (fun y => f.norm_coe_le_norm y)
    _ = _ := by rw [integral_const,smul_eq_mul]

private def piece (K : KahlerData m Y μ) (k : ℕ) (u : C(Y,ℝ)) : C(Y,ℝ) :=
  Families.pack (ratio K k u)

private def weight (K : KahlerData m Y μ) (u : C(Y,ℝ)) : C(Y,ℝ) :=
  ∑ k ∈ Finset.range (m+1), piece K k u

private lemma piece_apply (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : Good K u) (k : ℕ) (hk : k ≤ m) (y : Y) : piece K k u y = ratio K k u y :=
  Families.pack_apply (ratioContinuous hY hu k hk) y

private lemma pieceSmooth (hY : Cutoff.ComplexCharts m Y) {u : Rn d → C(Y,ℝ)}
    {x : Rn d} (hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s)
    (hg : ∀ᶠ s in 𝓝 x, Good K (u s)) (k : ℕ) (hk : k ≤ m) :
    ContDiffAt ℝ ∞ (fun t => piece K k (u t)) x := by
  apply Families.smooth (m := m)
  filter_upwards [hf,nearby hg] with s hs hs'
  intro y
  let z := chartAt (Cn m) y y
  apply (localRatioSmooth (u := u) hs y z (K.center y) k hk).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (s,z)).eventually hs',
    (continuous_snd.tendsto (s,z)) ((K.open_patch y).mem_nhds (K.center y))]
    with p hp hp'
  rw [piece_apply hY hp k hk]
  exact ratioChart hY hp y _ hp' k hk

private lemma weightSmooth (hY : Cutoff.ComplexCharts m Y) {u : Rn d → C(Y,ℝ)}
    {x : Rn d} (hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s)
    (hg : ∀ᶠ s in 𝓝 x, Good K (u s)) :
    ContDiffAt ℝ ∞ (fun t => weight K (u t)) x := by
  apply smoothSum
  intro k hk
  exact pieceSmooth hY hf hg k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private lemma energyFormula (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : Good K u) : mongeAmpereEnergy K u =
      integrate μ (u * weight K u) / (((m : ℝ)+1) * μ.real univ) := by
  unfold mongeAmpereEnergy weight
  rw [Finset.mul_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  change (∫ y, u y * ratio K k u y ∂μ) = ∫ y, u y * piece K k u y ∂μ
  have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [piece_apply hY hu k hkm]

private lemma weightShift {u : C(Y,ℝ)} (hu : Good K u) (a : ℝ) :
    weight K (shift u a) = weight K u := by
  unfold weight piece
  apply Finset.sum_congr rfl
  intro k _
  rw [ratioShift hu a k]

private lemma massPositive (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : Good K u) (hμ : μ.real univ ≠ 0) : 0 < integrate μ (weight K u) := by
  have hw (y : Y) : 0 < weight K u y := by
    have he : weight K u y = ∑ k ∈ Finset.range (m+1), ratio K k u y := by
      change (ContinuousMap.evalCLM ℝ y) (weight K u) = _
      rw [weight,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact piece_apply hY hu k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) y
    rw [he]
    exact positiveWeight hu y
  obtain ⟨p,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (weight K u).continuous.continuousOn
  have hv : 0 < μ.real univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
  change 0 < ∫ y, weight K u y ∂μ
  calc
    _ < μ.real univ * weight K u p := mul_pos hv (hw p)
    _ = ∫ _ : Y, weight K u p ∂μ := by rw [integral_const,smul_eq_mul]
    _ ≤ _ := integral_mono (integrable_const _) (integrableContinuous μ _)
      (fun y => hmin (mem_univ y))

private def offset (K : KahlerData m Y μ) (u : C(Y,ℝ)) : ℝ :=
  if μ.real univ = 0 then 0 else integrate μ (u * weight K u) / integrate μ (weight K u)

private lemma normalizedShift (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : Good K u) : mongeAmpereEnergy K (shift u (offset K u)) = 0 := by
  rw [energyFormula hY (goodShift hu _),weightShift hu]
  by_cases hμ : μ.real univ = 0
  · simp [hμ]
  · have hm := (massPositive hY hu hμ).ne'
    unfold shift
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,
      offset,if_neg hμ,div_mul_cancel₀ _ hm,sub_self,zero_div]

private lemma offsetSmooth (hY : Cutoff.ComplexCharts m Y) {u : Rn d → C(Y,ℝ)}
    {x : Rn d} (hu : ContDiffAt ℝ ∞ u x)
    (hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s)
    (hg : ∀ᶠ s in 𝓝 x, Good K (u s)) :
    ContDiffAt ℝ ∞ (fun t => offset K (u t)) x := by
  by_cases hμ : μ.real univ = 0
  · simp only [offset,if_pos hμ]
    exact contDiffAt_const
  · simp only [offset,if_neg hμ]
    have hw := weightSmooth hY hf hg
    exact ((integrate μ).contDiff.contDiffAt.comp x (hu.mul hw)).div
      ((integrate μ).contDiff.contDiffAt.comp x hw)
      (massPositive hY hg.self_of_nhds hμ).ne'

private lemma offsetPoint (hY : Cutoff.ComplexCharts m Y) (p : H0 K) :
    offset K p.coord.1 = 0 := by
  by_cases hμ : μ.real univ = 0
  · simp [offset,hμ]
  · have he := p.normalized
    rw [energyFormula hY (goodPoint p)] at he
    have hden : ((m : ℝ)+1) * μ.real univ ≠ 0 :=
      mul_ne_zero (by positivity) hμ
    have hz := (div_eq_zero_iff.mp he).resolve_right hden
    simp only [offset,if_neg hμ,hz,zero_div]

private lemma extFirst {p q : H0 K} (he : p.coord.1 = q.coord.1) : p = q := by
  have hd : p.coord.2 = q.coord.2 := by
    apply ContinuousMap.ext
    intro y
    rw [p.density,q.density,he]
  have hc : p.coord = q.coord := Prod.ext he hd
  cases p
  cases q
  cases hc
  rfl

/-- Restore the normalized graph from a positive potential. Outside the
positive cone the supplied point gives a total extension of the map. -/
private def restoreGraph (hY : Cutoff.ComplexCharts m Y) (p : H0 K)
    (u : C(Y,ℝ)) : H0 K :=
  if hu : Good K u then
    { coord := (shift u (offset K u),piece K 0 u)
      smooth := (goodShift hu _).1
      positive := (goodShift hu _).2
      density := by
        intro y
        change piece K 0 u y = (potentialMatrix K (shift u (offset K u)) y).det.re /
          (referenceMatrix K y).det.re
        rw [piece_apply hY hu 0 (Nat.zero_le _),ratioZero]
        unfold potentialMatrix
        rw [shiftHessian hu _ y _ (K.center y)]
      normalized := normalizedShift hY hu }
  else p

private lemma restorePoint (hY : Cutoff.ComplexCharts m Y) (p q : H0 K) :
    restoreGraph hY p q.coord.1 = q := by
  apply extFirst
  rw [restoreGraph,dif_pos (goodPoint q)]
  change shift q.coord.1 (offset K q.coord.1) = q.coord.1
  rw [offsetPoint hY,shift,zero_smul,sub_zero]

private lemma restorePlot (hY : Cutoff.ComplexCharts m Y) (p : Rn d → H0 K)
    {u : Rn d → C(Y,ℝ)} {x : Rn d} (hu : ContDiffAt ℝ ∞ u x)
    (hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s)
    (hg : ∀ᶠ s in 𝓝 x, Good K (u s)) :
    SmoothPlotAt (fun t => restoreGraph hY (p t) (u t)) x := by
  have ho := offsetSmooth hY hu hf hg
  have he : ∀ᶠ t in 𝓝 x, (restoreGraph hY (p t) (u t)).coord =
      (shift (u t) (offset K (u t)),piece K 0 (u t)) := by
    filter_upwards [hg] with t ht
    rw [restoreGraph,dif_pos ht]
  constructor
  · have h₁ : ContDiffAt ℝ ∞ (fun t => shift (u t) (offset K (u t))) x :=
      hu.sub (ho.smul contDiffAt_const)
    have h₂ := pieceSmooth hY hf hg 0 (Nat.zero_le _)
    exact (h₁.prodMk h₂).congr_of_eventuallyEq he
  · intro y
    let z := chartAt (Cn m) y y
    have h₁ := hf.self_of_nhds y z (K.center y)
    have hπ : ContDiffAt ℝ ∞ (fun r : Rn d × Cn m => r.1) (x,z) := contDiffAt_fst
    have h₂ := ho.comp (x,z) hπ
    have h₃ := localRatioSmooth (u := u) hf.self_of_nhds y z (K.center y) 0
      (Nat.zero_le _)
    apply ((h₁.sub h₂).prodMk h₃).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (x,z)).eventually he,
      (continuous_fst.tendsto (x,z)).eventually hg,
      (continuous_snd.tendsto (x,z)) ((K.open_patch y).mem_nhds (K.center y))]
      with r hr hgood hz
    let b := (chartAt (Cn m) y).symm r.2
    have hev := congrArg (fun c : GraphCoord Y => (c.1 b, c.2 b)) hr
    refine hev.trans ?_
    apply Prod.ext
    · change u r.1 b - offset K (u r.1) * 1 = u r.1 b - offset K (u r.1)
      rw [mul_one]
    · change piece K 0 (u r.1) b = localRatio K y 0 (u r.1) r.2
      exact (piece_apply hY hgood 0 (Nat.zero_le _) b).trans
        (ratioChart hY hgood y r.2 hz 0 (Nat.zero_le _))

private lemma plotFiber (hY : Cutoff.ComplexCharts m Y)
    {q : Rn d → H0 K} {x : Rn d} (hq : SmoothPlotAt q x) :
    Cutoff.FiberSmooth K (fun t => ⇑(q t).coord.1) x := by
  intro p z hz
  let e := chartAt (Cn m) p
  let y := e.symm z
  let c := chartAt (Cn m) y
  have hy : y ∈ c.source := mem_chart_source _ _
  have ht := (hY p y z (K.inside p hz) hy).1
  have hfst : ContDiffAt ℝ ∞ (fun r : Rn d × Cn m => r.1) (x,z) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ ∞ (fun r : Rn d × Cn m => r.2) (x,z) := contDiffAt_snd
  have h₁ := hfst.prodMk (ht.comp (x,z) hsnd)
  have h₂ := (hq.2 y).comp (x,z) h₁
  apply h₂.fst.congr_of_eventuallyEq
  have hn : ∀ᶠ w in 𝓝 z, e.symm w ∈ c.source :=
    (e.symm.continuousAt (K.inside p hz)).tendsto (c.open_source.mem_nhds hy)
  filter_upwards [(continuous_snd.tendsto (x,z)).eventually hn] with r hr
  change (q r.1).coord.1 (e.symm r.2) = (q r.1).coord.1 (c.symm (c (e.symm r.2)))
  rw [c.left_inv hr]

/-- Addition in the underlying affine space followed by Monge–Ampère
normalization. It fixes both of the specified coordinate axes. -/
def translate (hY : Cutoff.ComplexCharts m Y) (p q b : H0 K) : H0 K :=
  restoreGraph hY p (p.coord.1 + q.coord.1 - b.coord.1)

lemma translateRight (hY : Cutoff.ComplexCharts m Y) (p b : H0 K) :
    translate hY p b b = p := by
  rw [translate,add_sub_cancel_right,restorePoint]

lemma translateLeft (hY : Cutoff.ComplexCharts m Y) (b q : H0 K) :
    translate hY b q b = q := by
  rw [translate,add_sub_cancel_left,restorePoint]

lemma translateSmooth (hY : Cutoff.ComplexCharts m Y)
    (p q : Rn d → H0 K) (b : H0 K) (x : Rn d)
    (hp : ∀ᶠ s in 𝓝 x, SmoothPlotAt p s)
    (hq : ∀ᶠ s in 𝓝 x, SmoothPlotAt q s) (he : q x = b) :
    ∀ᶠ s in 𝓝 x, SmoothPlotAt (fun t => translate hY (p t) (q t) b) s := by
  let u := fun t => (p t).coord.1 + (q t).coord.1 - b.coord.1
  have hu : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ u s := by
    filter_upwards [hp,hq] with s hs hs'
    exact (hs.1.fst.add hs'.1.fst).sub contDiffAt_const
  have hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s := by
    filter_upwards [hp,hq] with s hs hs'
    intro y z hz
    have hb := (b.smooth y z hz).comp (s,z) contDiffAt_snd
    exact ((plotFiber hY hs y z hz).add (plotFiber hY hs' y z hz)).sub hb
  have hx : Good K (u x) := by
    simp only [u,he,add_sub_cancel_right]
    exact goodPoint _
  have hg := goodNear hY hf hx
  filter_upwards [hu,nearby hf,nearby hg] with s hs hs' hsg
  exact restorePlot hY p hs hs' hsg

end Potential

variable [MulAction Γ N] [MulAction Γ (H0 K)] (C : SheetCover A Γ U)

lemma stableN (ha : SmoothNAction Γ n N) :
    Stable (d := d) Γ (fun (q : Joint d → N) p => SmoothNAt n q p) := by
  intro a q r φ p hφ hq he
  let u := q ∘ φ
  have hu : SmoothNAt n u p := nComp hφ hq
  let e := chartAt (Rn n) (u p)
  have hp : u p ∈ e.source := mem_chart_source _ _
  have h1 : SmoothNAt n ((fun y => a • e.symm y) ∘ (e ∘ u)) p :=
    nComp hu.2 (ha a (u p) _ (e.map_source hp))
  apply nCongr h1
  have hn : ∀ᶠ y in 𝓝 p, u y ∈ e.source :=
    hu.1.tendsto (e.open_source.mem_nhds hp)
  filter_upwards [hn, he] with y hy h
  exact h.trans (congrArg (fun z => a • z) (e.left_inv hy).symm)

lemma stablePotential (ha : TargetIsometries Γ K) :
    Stable (d := d) Γ (fun (q : Joint d → H0 K) p => SmoothPlotAt q p) := by
  intro a q r φ p hφ hq he
  obtain ⟨hs, _⟩ := ha a _ q (φ p) hq
  exact potentialCongr (potentialComp hφ hs) he

variable {g : SourceMetric n N} {j : N → H0 K} {h : U → N}

private lemma constantN (hh : SmoothLiftN C n h) (i : S) (a : Γ) (z : Rn d)
    (hz : z ∈ (A.c i).target) :
    ∀ᶠ p in 𝓝 (hor z), SmoothNAt n (C.branch (fun _ => h) i a) p := by
  have ht : ∀ᶠ w in 𝓝 z, w ∈ (A.c i).target := (A.c i).open_target.mem_nhds hz
  filter_upwards [(spatialAt z).eventually ht] with p hp
  exact nComp (φ := spatial) spatial.contDiff.contDiffAt
    (smoothAtLift C hh i a (spatial p) hp)

/-- An arbitrary vector of N is obtained using a line in a target
chart followed by the sheet extension. -/
lemma realizeN (hA : SmoothTransitions A) (ha : SmoothNAction Γ n N)
    (hj : IsometricImmersion g j) (hh : SmoothLiftN C n h)
    (eh : ∀ (a : Γ) y, h (a • y) = a • h y) (x : U) (w : Rn n) :
    ∃ F : ℝ → U → N, Variation C h (fun q p => SmoothNAt n q p) F ∧
      HasDerivAt (fun t => (j (F t x)).coord) (dj hj.smooth (h x) w).val 0 := by
  let i := C.proj x
  let a := C.turn x
  let z := A.c i i
  let r := fun y => h (a • C.lift i y)
  let e := chartAt (Rn n) (h x)
  have hz : z ∈ (A.c i).target := (A.c i).map_source (A.center i)
  have hr0 : r z = h x := congrArg h (C.turn_spec x)
  have he : h x ∈ e.source := mem_chart_source _ _
  have hr : ContinuousAt r z := (hh i a z hz).1
  have hm : r z ∈ e.source := by rwa [hr0]
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ (A.c i).target ∧ r y ∈ e.source := by
    have ht : ∀ᶠ y in 𝓝 z, y ∈ (A.c i).target := (A.c i).open_target.mem_nhds hz
    have hs : ∀ᶠ y in 𝓝 z, r y ∈ e.source :=
      hr.tendsto (e.open_source.mem_nhds hm)
    exact ht.and hs
  let u := fun p : Joint d => e (r (spatial p)) + tm p • w
  let Q := fun p => e.symm (u p)
  have hu0 : u (hor z) = e (h x) := by simp [u, hr0]
  have hu : ∀ᶠ p in 𝓝 (hor z), ContDiffAt ℝ ∞ u p := by
    filter_upwards [(spatialAt z).eventually hnear] with p hp
    have hs : ContDiffAt ℝ ∞ (e ∘ r) (spatial p) :=
      (hh i a (spatial p) hp.1).2 (h x) hp.2
    have ht : ContDiffAt ℝ ∞ tm p := tm.contDiff.contDiffAt
    have hw : ContDiffAt ℝ ∞ (fun _ : Joint d => w) p := contDiffAt_const
    exact (hs.comp p spatial.contDiff.contDiffAt).add (ht.smul hw)
  have htarget : ∀ᶠ p in 𝓝 (hor z), u p ∈ e.target := by
    have hmem : u (hor z) ∈ e.target := by
      rw [hu0]
      exact e.map_source he
    exact hu.self_of_nhds.continuousAt.tendsto (e.open_target.mem_nhds hmem)
  have hreg : ∀ᶠ p in 𝓝 (hor z), SmoothNAt n Q p := by
    filter_upwards [hu, htarget] with p hp hp'
    have hs : SmoothNAt n e.symm (u p) := by
      simpa only [one_smul] using ha (1 : Γ) (h x) (u p) hp'
    exact nComp hp hs
  have hQ : ∀ᶠ y in 𝓝 z, Q (hor y) = r y ∧
      ∀ᶠ p in 𝓝 (hor y), SmoothNAt n Q p := by
    filter_upwards [hnear, (hor.continuous.tendsto z).eventually (nearby hreg)]
      with y hy hp
    refine ⟨?_, hp⟩
    simp [Q, u, e.left_inv hy.2]
  obtain ⟨F, hF, hline⟩ := extendLocal C hA (stableN ha) (constantN C hh) eh x Q hQ
  refine ⟨F, hF, ?_⟩
  have hd := alongLine ((hj.smooth (h x) _ (e.map_source he)).1.differentiableAt
    (by simp)) w
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change (j (F t x)).coord = (j (e.symm (e (h x) + t • w))).coord
  rw [hline t]
  change (j (Q (timeLine z t))).coord = _
  simp only [Q, u, lineSpatial, lineTime, hr0]

private lemma velocityN (hj : IsometricImmersion g j) {F : ℝ → U → N}
    (hF : Variation C h (fun q p => SmoothNAt n q p) F) (x : U) :
    ∃ w : Rn n, HasDerivAt (fun t => (j (F t x)).coord)
      (dj hj.smooth (h x) w).val 0 := by
  let i := C.proj x
  let z := A.c i i
  let q := C.branch F i (C.turn x)
  have hq : SmoothNAt n q (hor z) :=
    (hF.smooth i (C.turn x) z ((A.c i).map_source (A.center i))).self_of_nhds
  have hq0 : q (hor z) = h x := by
    calc
      q (hor z) = F 0 x := by
        simpa only [timeLine, zero_smul, add_zero] using branchLine C F x 0
      _ = h x := congrFun hF.initial x
  obtain ⟨hs, _, hd⟩ := immersion_plot hj q (hor z) hq
  let w := fderiv ℝ ((chartAt (Rn n) (q (hor z))) ∘ q) (hor z) (timeAxis d)
  have he : fderiv ℝ (liftPlot (j ∘ q)) (hor z) (timeAxis d) =
      (dj hj.smooth (q (hor z)) w).val := hd (timeAxis d)
  rw [hq0] at he
  refine ⟨w, ?_⟩
  rw [← he]
  apply (alongLine (hs.1.differentiableAt (by simp)) (timeAxis d)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t =>
    congrArg (fun y => (j y).coord) (branchLine C F x t).symm

lemma stationaryN_iff (hA : SmoothTransitions A) (ha : SmoothNAction Γ n N)
    (hj : IsometricImmersion g j) (hh : SmoothLiftN C n h)
    (eh : ∀ (a : Γ) y, h (a • y) = a • h y)
    (law : C.VariationLaw j h (fun q p => SmoothNAt n q p) (sourcePlotMetric g))
    (hpair : ∀ (x : U) (w : Rn n), C.tension (j ∘ h) x (dj hj.smooth (h x) w).val =
      g.flat (h x) (chartAt (Rn n) (h x) (h x)) (tensionN C g h x) w) :
    Stationary C h (fun q p => SmoothNAt n q p) (sourcePlotMetric g) ↔
      ∀ x, tensionN C g h x = 0 := by
  rw [stationary_iff_tests C hA (stableN ha) law]
  constructor
  · intro H x
    apply (g.flat (h x) (chartAt (Rn n) (h x) (h x))).injective
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨F, hF, hv⟩ := realizeN C hA ha hj hh eh x w
    change g.flat (h x) (chartAt (Rn n) (h x) (h x)) (tensionN C g h x) w = 0
    rw [← hpair]
    exact H F hF x _ hv
  · intro H F hF x V hV
    obtain ⟨w, hw⟩ := velocityN C hj hF x
    rw [hV.unique hw, hpair, H x, map_zero]
    <;> rfl

variable {f : U → H0 K}

/-- The lowered Mabuchi tension vanishes on every tangent direction.
The plots here are arbitrary smooth germs through the value at x.
They are independent of the map at other points of the source. -/
def TensionZero (f : U → H0 K) : Prop :=
  ∀ (x : U) (r : ℕ) (q : Rn r → H0 K) (y v : Rn r), q y = f x →
    (∀ᶠ w in 𝓝 y, SmoothPlotAt q w) →
      C.tension f x (fderiv ℝ (liftPlot q) y v) = 0

def SmoothLiftPotential (f : U → H0 K) : Prop :=
  ∀ (i : S) (a : Γ) (z : Rn d), z ∈ (A.c i).target →
    SmoothPlotAt (fun y => f (a • C.lift i y)) z

private lemma constantPotential (hf : SmoothLiftPotential C f)
    (i : S) (a : Γ) (z : Rn d) (hz : z ∈ (A.c i).target) :
    ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt (C.branch (fun _ => f) i a) p := by
  have ht : ∀ᶠ w in 𝓝 z, w ∈ (A.c i).target := (A.c i).open_target.mem_nhds hz
  filter_upwards [(spatialAt z).eventually ht] with p hp
  exact potentialComp (φ := spatial) spatial.contDiff.contDiffAt
    (hf i a (spatial p) hp)

variable [T2Space Y] [ConnectedSpace Y]

/-- Extend an arbitrary ambient smooth curve along the lifted map. The
normalization fixes the initial plot and the prescribed central curve. -/
lemma realizePotential (hA : SmoothTransitions A) (hY : Cutoff.ComplexCharts m Y)
    (ha : TargetIsometries Γ K) (hf : SmoothLiftPotential C f)
    (ef : ∀ (a : Γ) x, f (a • x) = a • f x)
    (x : U) (q : Rn l → H0 K) (y v : Rn l) (h0 : q y = f x)
    (hq : ∀ᶠ w in 𝓝 y, SmoothPlotAt q w) :
    ∃ F : ℝ → U → H0 K, Variation C f (fun r p => SmoothPlotAt r p) F ∧
      HasDerivAt (fun t => (F t x).coord) (fderiv ℝ (liftPlot q) y v) 0 := by
  let i := C.proj x
  let a := C.turn x
  let z := A.c i i
  let r := fun w => f (a • C.lift i w)
  have hz : z ∈ (A.c i).target := (A.c i).map_source (A.center i)
  have hr0 : r z = f x := congrArg f (C.turn_spec x)
  have hr : ∀ᶠ w in 𝓝 z, SmoothPlotAt r w := by
    filter_upwards [(A.c i).open_target.mem_nhds hz] with w hw
    exact hf i a w hw
  let u := fun p : Joint d => y + tm p • v
  have hu (p : Joint d) : ContDiffAt ℝ ∞ u p := by
    have ht : ContDiffAt ℝ ∞ tm p := tm.contDiff.contDiffAt
    have hv : ContDiffAt ℝ ∞ (fun _ : Joint d => v) p := contDiffAt_const
    exact contDiffAt_const.add (ht.smul hv)
  have hu0 : u (hor z) = y := by simp [u]
  have hun : Tendsto u (𝓝 (hor z)) (𝓝 y) := by
    have h := (hu (hor z)).continuousAt.tendsto
    rwa [hu0] at h
  let Q := fun p : Joint d => Potential.translate hY (r (spatial p)) (q (u p)) (q y)
  have h₁ : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt (r ∘ spatial) p := by
    filter_upwards [(spatialAt z).eventually hr] with p hp
    exact potentialComp spatial.contDiff.contDiffAt hp
  have h₂ : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt (q ∘ u) p := by
    filter_upwards [hun.eventually hq] with p hp
    exact potentialComp (hu p) hp
  have hreg : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt Q p :=
    Potential.translateSmooth hY (r ∘ spatial) (q ∘ u) (q y) (hor z) h₁ h₂
      (congrArg q hu0)
  have hQ : ∀ᶠ w in 𝓝 z, Q (hor w) = r w ∧
      ∀ᶠ p in 𝓝 (hor w), SmoothPlotAt Q p := by
    filter_upwards [(hor.continuous.tendsto z).eventually (nearby hreg)] with w hp
    refine ⟨?_,hp⟩
    simp [Q,u,Potential.translateRight]
  obtain ⟨F, hF, hline⟩ := extendLocal C hA (stablePotential ha)
    (constantPotential C hf) ef x Q hQ
  refine ⟨F, hF, ?_⟩
  apply (alongLine (hq.self_of_nhds.1.differentiableAt (by simp)) v).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change (F t x).coord = (q (y + t • v)).coord
  rw [hline t]
  change (Q (timeLine z t)).coord = _
  simp only [Q,u,lineSpatial,lineTime,hr0,h0,Potential.translateLeft]

/-- Stationarity detects all smooth tangent directions of the weak
Riemannian target, including directions transverse to the immersion. -/
theorem stationaryPotential_iff (hA : SmoothTransitions A) (hY : Cutoff.ComplexCharts m Y)
    (ha : TargetIsometries Γ K) (hf : SmoothLiftPotential C f)
    (ef : ∀ (a : Γ) x, f (a • x) = a • f x)
    (law : C.VariationLaw (id : H0 K → H0 K) f
      (fun q p => SmoothPlotAt q p) (fun q => gram q)) :
    Stationary C f (fun q p => SmoothPlotAt q p) (fun q => gram q) ↔
      TensionZero C f := by
  rw [stationary_iff_tests C hA (stablePotential ha) law]
  constructor
  · intro H x r q y v h0 hq
    obtain ⟨F, hF, hv⟩ := realizePotential C hA hY ha hf ef x q y v h0 hq
    exact H F hF x _ hv
  · intro H F hF x V hV
    let i := C.proj x
    let z := A.c i i
    let q := C.branch F i (C.turn x)
    have hq : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt q p :=
      hF.smooth i (C.turn x) z ((A.c i).map_source (A.center i))
    have hq0 : q (hor z) = f x := by
      calc
        q (hor z) = F 0 x := by
          simpa only [timeLine, zero_smul, add_zero] using branchLine C F x 0
        _ = f x := congrFun hF.initial x
    have hv : HasDerivAt (fun t => (F t x).coord)
        (fderiv ℝ (liftPlot q) (hor z) (timeAxis d)) 0 := by
      apply (alongLine (hq.self_of_nhds.1.differentiableAt (by simp))
        (timeAxis d)).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => congrArg H0.coord (branchLine C F x t).symm
    rw [hV.unique hv]
    exact H x _ q (hor z) (timeAxis d) hq0 hq

end ComplexFiberBundle.Geometry.Mabuchi.Equivariant
end
