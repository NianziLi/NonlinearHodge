import NonlinearBKNMorphism.Analysis.HarmonicMaps.DensityDescent

/-!
Li–Sheng, §5, equivariant energy functional. The source charts are
lifted through the Riemannian covering. The argument uses only regularity
of the covering, so it also applies to regular intermediate covers.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
    {d : ℕ} {A : MetricAtlas d σ}
    {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

/-- A regular covering by evenly covered Riemannian coordinate domains.
The metric upstairs is the pullback of the base metric in these charts. -/
structure SheetCover (A : MetricAtlas d σ) (Γ : Type*) [Group Γ]
    (U : Type*) [TopologicalSpace U] [MulAction Γ U] where
  proj : U → S
  lift : S → Rn d → U
  continuous_proj : Continuous proj
  deck : ∀ (γ : Γ) (x : U), proj (γ • x) = proj x
  inverse : ∀ i z, z ∈ (A.c i).target → proj (lift i z) = (A.c i).symm z
  continuous_lift : ∀ i (γ : Γ), ContinuousOn (fun z => γ • lift i z) (A.c i).target
  open_lift : ∀ i (γ : Γ), IsOpen ((fun z => γ • lift i z) '' (A.c i).target)
  sheets : ∀ i x, proj x ∈ (A.c i).source →
    ∃! γ : Γ, γ • lift i (A.c i (proj x)) = x

namespace SheetCover
variable (C : SheetCover A Γ U)

def turn (x : U) : Γ := (C.sheets (C.proj x) x (A.center _)).exists.choose

lemma turn_spec (x : U) : C.turn x • C.lift (C.proj x) (A.c (C.proj x) (C.proj x)) = x :=
  (C.sheets (C.proj x) x (A.center _)).exists.choose_spec

lemma turn_smul (γ : Γ) (x : U) : C.turn (γ • x) = γ * C.turn x := by
  apply (C.sheets (C.proj (γ • x)) (γ • x) (A.center _)).unique (C.turn_spec (γ • x))
  rw [C.deck,mul_smul,C.turn_spec]

lemma change_lift (i j s : S) (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source) :
    ∃ γ : Γ, ∀ᶠ z in 𝓝 (A.c i s), C.lift i z = γ • C.lift j (A.tr i j z) := by
  have hz := (A.c i).map_source hi
  have hp : C.proj (C.lift i (A.c i s)) = s := (C.inverse i _ hz).trans ((A.c i).left_inv hi)
  obtain ⟨γ,hγ⟩ := (C.sheets j (C.lift i (A.c i s)) (by rwa [hp])).exists
  rw [hp] at hγ
  have hin : C.lift i (A.c i s) ∈ (fun z => γ • C.lift j z) '' (A.c j).target :=
    ⟨A.c j s,(A.c j).map_source hj,hγ⟩
  have hc : ContinuousOn (C.lift i) (A.c i).target := by
    simpa only [one_smul] using C.continuous_lift i (1 : Γ)
  refine ⟨γ,?_⟩
  filter_upwards [(A.c i).open_target.mem_nhds hz,
    (hc.continuousAt ((A.c i).open_target.mem_nhds hz)).tendsto.eventually
      ((C.open_lift j γ).mem_nhds hin)] with z hz' hmem
  obtain ⟨w,hw,he⟩ := hmem
  change γ • C.lift j w = C.lift i z at he
  have h := congrArg C.proj he
  rw [C.deck,C.inverse j _ hw,C.inverse i _ hz'] at h
  unfold MetricAtlas.tr
  rw [Function.comp_apply,← h,(A.c j).right_inv hw,he]

end SheetCover

def warp (r : Rn d → Rn d) (p : Joint d) : Joint d := point (tm p) (r (spatial p))

def warpL (L : Rn d →L[ℝ] Rn d) : Joint d →L[ℝ] Joint d :=
  hor.comp (L.comp spatial) + tm.smulRight (timeAxis d)

lemma warp_deriv {r : Rn d → Rn d} {p : Joint d}
    (hr : DifferentiableAt ℝ r (spatial p)) :
    HasFDerivAt (warp r) (warpL (fderiv ℝ r (spatial p))) p := by
  exact (hor.hasFDerivAt.comp p (hr.hasFDerivAt.comp p spatial.hasFDerivAt)).add
    (tm.smulRight (timeAxis d)).hasFDerivAt

@[simp] lemma warp_point (r : Rn d → Rn d) (t : ℝ) (z : Rn d) :
    warp r (point t z) = point t (r z) := by simp [warp]

@[simp] lemma warpL_hor (L : Rn d →L[ℝ] Rn d) (a : Rn d) :
    warpL L (hor a) = hor (L a) := by simp [warpL]

@[simp] lemma warpL_time (L : Rn d →L[ℝ] Rn d) :
    warpL L (timeAxis d) = timeAxis d := by simp [warpL]

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}
    [MulAction Γ (H0 K)]

lemma gram_congr {q r : Joint d → H0 K} {p : Joint d} (h : q =ᶠ[𝓝 p] r)
    (a b : Joint d) : gram q a b p = gram r a b p := by
  have he : liftPlot q =ᶠ[𝓝 p] liftPlot r := h.mono fun _ hy => congrArg H0.coord hy
  unfold gram plotPair
  rw [he.eq_of_nhds,he.fderiv_eq]

/-- Isometries preserve the pullback metric, also after a change of
space-time parameters. -/
lemma gram_change (hI : TargetIsometries Γ K) (γ : Γ)
    {q r : Joint d → H0 K} {p : Joint d} {φ : Joint d → Joint d}
    {L : Joint d →L[ℝ] Joint d} (hφ : HasFDerivAt φ L p)
    (he : q =ᶠ[𝓝 p] fun y => γ • r (φ y)) (hr : SmoothPlotAt r (φ p))
    (a b : Joint d) : gram q a b p = gram r (L a) (L b) (φ p) := by
  obtain ⟨hs,hm⟩ := hI γ _ r (φ p) hr
  let k := fun y => γ • r y
  have e : liftPlot q =ᶠ[𝓝 p] (liftPlot k) ∘ φ :=
    he.mono fun _ h => congrArg H0.coord h
  have dk : DifferentiableAt ℝ (liftPlot k) (φ p) := hs.1.differentiableAt (by simp)
  unfold gram plotPair
  rw [e.eq_of_nhds,e.fderiv_eq,(dk.hasFDerivAt.comp p hφ).fderiv]
  exact hm (L a) (L b)

lemma gram_isometry (hI : TargetIsometries Γ K) (γ : Γ)
    {q : Joint d → H0 K} {p : Joint d} (hq : SmoothPlotAt q p) (a b : Joint d) :
    gram (fun y => γ • q y) a b p = gram q a b p := by
  obtain ⟨_,h⟩ := hI γ _ q p hq
  exact h a b

lemma fixed_plot (A : MetricAtlas d σ) (hI : TargetIsometries Γ K)
    (i : S) {q : Joint d → H0 K} {z : Rn d} (hq : SmoothPlotAt q (hor z))
    (he : ∀ᶠ p in 𝓝 (hor z), q p = q (hor (spatial p))) :
    A.rate i q z = 0 ∧ ∀ b, alpha q b z = 0 := by
  let L : Joint d →L[ℝ] Joint d := hor.comp spatial
  have lh (a : Rn d) : L (hor a) = hor a := by simp [L]
  have lt : L (timeAxis d) = 0 := by simp [L]
  have lp (t : ℝ) : L (point t z) = hor z := by simp [L]
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b,
      gram q a b (point t z) = gram q (L a) (L b) (hor z) := by
    filter_upwards [alongTime (nearby he)] with t ht
    have h : q =ᶠ[𝓝 (point t z)] fun y => (1 : Γ) • q (L y) := by
      filter_upwards [ht] with y hy
      rw [one_smul]
      exact hy
    have hs : SmoothPlotAt q (L (point t z)) := by rwa [lp]
    intro a b
    have hh := gram_change hI (1 : Γ) L.hasFDerivAt h hs a b
    rwa [lp] at hh
  constructor
  · have ec : A.energy i q z =ᶠ[𝓝 (0 : ℝ)] fun _ => A.energy i q z 0 := by
      filter_upwards [hg] with t ht
      simp only [MetricAtlas.energy,ht,lh,point_zero]
    rw [← (A.energy_has i hq).deriv,ec.deriv_eq]
    simp
  · intro b
    have h := hg.self_of_nhds (hor b) (timeAxis d)
    simpa only [point_zero,lh,lt,alpha,gram,plotPair,map_zero] using h

/-- The pullback metric of a target evaluated on two constant parameter
vectors of a space-time plot. The last argument is the parameter point. -/
abbrev PlotMetric (d : ℕ) (Z : Type*) :=
  (Joint d → Z) → Joint d → Joint d → Joint d → ℝ

namespace MetricAtlas

/-- Half the trace of the spatial part of the pullback metric. -/
def metricEnergy (A : MetricAtlas d σ) (i : S)
    (M : Joint d → Joint d → Joint d → ℝ) (z : Rn d) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, A.g i z a b * ((2 : ℝ)⁻¹ * M (hor (axis a)) (hor (axis b)) (point t z))

/-- The lowered tension paired with the time direction, computed entirely
from the target metric by the first-kind Koszul formula. The final term
is the source Laplace–Beltrami correction in divergence coordinates. -/
def metricTrace (A : MetricAtlas d σ) (i : S)
    (M : Joint d → Joint d → Joint d → ℝ) (z : Rn d) : ℝ :=
  ∑ a, ∑ b, (A.g i z a b * ((2 : ℝ)⁻¹ *
    (fderiv ℝ (M (hor (axis b)) (timeAxis d)) (hor z) (hor (axis a)) +
     fderiv ℝ (M (hor (axis a)) (timeAxis d)) (hor z) (hor (axis b)) -
     fderiv ℝ (M (hor (axis a)) (hor (axis b))) (hor z) (timeAxis d))) +
    ((A.rho i z)⁻¹ * fderiv ℝ (A.coefficient i a b) z (axis a)) *
      M (hor (axis b)) (timeAxis d) (hor z))

lemma metricComparison (A : MetricAtlas d σ) (i : S)
    {q : Joint d → H0 K} {M : Joint d → Joint d → Joint d → ℝ} {z : Rn d}
    (hq : SmoothPlotAt q (hor z))
    (hM : ∀ᶠ p in 𝓝 (hor z), ∀ a b, gram q a b p = M a b p) :
    (A.energy i q z =ᶠ[𝓝 (0 : ℝ)] A.metricEnergy i M z) ∧
      A.value i q z = A.metricTrace i M z := by
  have he (a b : Joint d) : gram q a b =ᶠ[𝓝 (hor z)] M a b :=
    hM.mono fun _ hp => hp a b
  have hd (a b : Joint d) : fderiv ℝ (gram q a b) (hor z) =
      fderiv ℝ (M a b) (hor z) := (he a b).fderiv_eq
  constructor
  · filter_upwards [alongTime hM] with t ht
    simp only [energy,metricEnergy,ht]
  · simp only [value,koszul,alphaDeriv hq]
    simp only [metricTrace,timeChange,alpha,hd,hM.self_of_nhds]

end MetricAtlas

namespace SheetCover
variable (C : SheetCover A Γ U)
variable {Z : Type*} [MulAction Γ Z]

def branch (F : ℝ → U → Z) (i : S) (a : Γ) (p : Joint d) : Z :=
  F (tm p) (a • C.lift i (spatial p))

def representative (f : U → H0 K) (i : S) (a : Γ) (z : Rn d) : H0 K :=
  f (a • C.lift i z)

/-- The cotangent representation of the tension. In the immersed case
its restriction to velocities of j is the pullback cotangent on N. -/
def tension (f : U → H0 K) (x : U) : GraphCoord Y →L[ℝ] ℝ :=
  A.chartTension (C.proj x) (C.representative f (C.proj x) (C.turn x))
    (A.c (C.proj x) (C.proj x))

def density (F : ℝ → U → H0 K) (x : U) : ℝ → ℝ :=
  A.energy (C.proj x) (C.branch F (C.proj x) (C.turn x))
    (A.c (C.proj x) (C.proj x))

def speed (F : ℝ → U → H0 K) (x : U) : GraphCoord Y :=
  deriv (fun t => (F t x).coord) 0

/-- Equivariance of the metric-lowered tension, tested on arbitrary local
smooth deformations through f. These tests have no equivariance or support
condition. Their velocity is the graph velocity of the library's plot
model. In the finite-dimensional case the test velocity is sent by dj. -/
def EquivariantTension (k : Z → H0 K) (f : U → Z)
    (regular : (Joint d → Z) → Joint d → Prop) (P : PlotMetric d Z) : Prop :=
  ∀ (γ : Γ) (x : U) (q : Joint d → Z),
    let i := C.proj x
    let z := A.c i i
    (∀ᶠ p in 𝓝 (hor z), regular q p) →
    (∀ᶠ y in 𝓝 z, q (hor y) = f (C.turn x • C.lift i y)) →
    C.tension (k ∘ f) (γ • x) (vertical (fun p => k (γ • q p)) z) =
      C.tension (k ∘ f) x (vertical (k ∘ q) z) ∧
    C.tension (k ∘ f) x (vertical (k ∘ q) z) = A.metricTrace i (P q) z

/-- The test family can be defined arbitrarily away from a neighborhood
of zero. Its support modulo Γ lies in a single compact subset of S. -/
def VariationLaw (k : Z → H0 K) (f : U → Z)
    (regular : (Joint d → Z) → Joint d → Prop) (P : PlotMetric d Z) : Prop :=
  C.EquivariantTension k f regular P ∧
  ∀ F : ℝ → U → Z, F 0 = f →
    (∀ i a z, z ∈ (A.c i).target →
      ∀ᶠ p in 𝓝 (hor z), regular (C.branch F i a) p) →
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : Γ, ∀ x, F t (γ • x) = γ • F t x) →
    (∃ B : Set S, IsCompact B ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, C.proj x ∉ B → F t x = f x) →
    let G := fun t x => k (F t x)
    ∃ u v : S → ℝ, Continuous u ∧ Continuous v ∧
      HasCompactSupport u ∧ HasCompactSupport v ∧ Integrable u σ ∧ Integrable v σ ∧
      (∀ x,
        let i := C.proj x
        let z := A.c i i
        let M := P (C.branch F i (C.turn x))
        HasDerivAt (fun t => (G t x).coord) (speed G x) 0 ∧
        HasDerivAt (C.density G x) (u i) 0 ∧
        C.tension (k ∘ f) x (speed G x) = v i ∧
        HasDerivAt (A.metricEnergy i M z) (u i) 0 ∧
        A.metricTrace i M z = v i) ∧
      (∫ s, u s ∂σ) = -(∫ s, v s ∂σ)

lemma tension_equivariant (hI : TargetIsometries Γ K)
    (k : Z → H0 K) (f : U → Z) (regular : (Joint d → Z) → Joint d → Prop)
    (hk : ∀ γ : Γ, ∀ x, k (γ • x) = γ • k x)
    (hf : ∀ γ : Γ, ∀ x, f (γ • x) = γ • f x)
    (hs : ∀ q p, regular q p → SmoothPlotAt (k ∘ q) p)
    (P : PlotMetric d Z)
    (hP : ∀ q p, regular q p → ∀ a b, gram (k ∘ q) a b p = P q a b p) :
    C.EquivariantTension k f regular P := by
  intro γ x q
  let i := C.proj x
  let z := A.c i i
  refine fun hq h0 => ?_
  let r := k ∘ q
  let r' := fun p => γ • r p
  have hr : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt r p := hq.mono fun p h => hs q p h
  have hr' : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt r' p :=
    hr.mono fun p h => (hI γ _ r p h).choose
  have hm : ∀ᶠ p in 𝓝 (hor z), ∀ a b, gram r' a b p = gram r a b p :=
    hr.mono fun _ h => gram_isometry hI γ h
  have e₁ : r ∘ hor =ᶠ[𝓝 z] C.representative (k ∘ f) i (C.turn x) := by
    filter_upwards [h0] with y hy
    exact congrArg k hy
  have e₂ : r' ∘ hor =ᶠ[𝓝 z] C.representative (k ∘ f) i (γ * C.turn x) := by
    filter_upwards [h0] with y hy
    change γ • k (q (hor y)) = k (f ((γ * C.turn x) • C.lift i y))
    rw [hy,mul_smul,hf γ,hk γ]
  have e := A.value_congr i hm
  rw [A.value_eq i hr',A.value_eq i hr,A.chartTension_congr i e₂,
    A.chartTension_congr i e₁] at e
  have ek : (fun p => k (γ • q p)) = r' := funext fun p => hk γ (q p)
  have hM : ∀ᶠ y in 𝓝 (hor z), ∀ a b, gram r a b y = P q a b y :=
    hq.mono fun y hy => hP q y hy
  have htrace := (A.metricComparison i (M := P q) hr.self_of_nhds hM).2
  rw [A.value_eq i hr,A.chartTension_congr i e₁] at htrace
  unfold tension
  rw [C.turn_smul,C.deck,ek]
  exact ⟨e,htrace⟩

lemma matching (hI : TargetIsometries Γ K) (G : ℝ → U → H0 K)
    (hr : ∀ i z, z ∈ (A.c i).target →
      ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt (C.branch G i 1) p)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : Γ, ∀ x, G t (γ • x) = γ • G t x) :
    A.Matches (fun i => C.branch G i 1) := by
  intro i j s hi hj
  let x := A.c i s
  let y := A.c j s
  let r := A.tr i j
  let L := fderiv ℝ r x
  have er : r x = y := congrArg (A.c j) ((A.c i).left_inv hi)
  have dr : DifferentiableAt ℝ r x := (A.changeAt i j s hi hj).differentiableAt (by simp)
  obtain ⟨γ,hγ⟩ := C.change_lift i j s hi hj
  have et : ∀ᶠ p in 𝓝 (hor x), ∀ δ : Γ, ∀ u, G (tm p) (δ • u) = δ • G (tm p) u := by
    have ht := (tm (d := d)).continuous.continuousAt (x := hor x) |>.tendsto
    rw [tm_hor] at ht
    exact ht.eventually heq
  have ez : ∀ᶠ p in 𝓝 (hor x), C.lift i (spatial p) = γ • C.lift j (r (spatial p)) := by
    have ht := (spatial (d := d)).continuous.continuousAt (x := hor x) |>.tendsto
    rw [spatial_hor] at ht
    exact ht.eventually hγ
  have ee : ∀ᶠ p in 𝓝 (hor x), C.branch G i 1 p = γ • C.branch G j 1 (warp r p) := by
    filter_upwards [et,ez] with p ht hz
    simp only [branch,one_smul,warp,tm_point,spatial_point,hz,ht]
  have hcmp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b,
      gram (C.branch G i 1) a b (point t x) =
        gram (C.branch G j 1) (warpL L a) (warpL L b) (point t y) := by
    filter_upwards [alongTime (nearby ee),alongTime (hr j y ((A.c j).map_source hj))]
      with t hh hh'
    have hw : warp r (point t x) = point t y := by rw [warp_point,er]
    have hq : SmoothPlotAt (C.branch G j 1) (warp r (point t x)) := by rwa [hw]
    have hd : HasFDerivAt (warp r) (warpL L) (point t x) := by
      have ht : DifferentiableAt ℝ r (spatial (point t x)) := by rwa [spatial_point]
      simpa only [spatial_point,L] using warp_deriv ht
    intro a b
    have h := gram_change hI γ hd hh hq a b
    rwa [hw] at h
  constructor
  · filter_upwards [hcmp] with t ht
    intro a b
    simpa only [warpL_hor] using ht (hor a) (hor b)
  · intro b
    simpa only [warpL_hor,warpL_time,point_zero,alpha] using
      hcmp.self_of_nhds (hor b) (timeAxis d)

lemma outside (hI : TargetIsometries Γ K) (G : ℝ → U → H0 K)
    (hr : ∀ i z, z ∈ (A.c i).target → SmoothPlotAt (C.branch G i 1) (hor z))
    {B : Set S} (hB : IsCompact B) [T2Space S]
    (ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, C.proj x ∉ B → G t x = G 0 x)
    (i : S) (z : Rn d) (hz : z ∈ (A.c i).target) (hn : (A.c i).symm z ∉ B) :
    A.rate i (C.branch G i 1) z = 0 ∧ ∀ b, alpha (C.branch G i 1) b z = 0 := by
  apply fixed_plot A hI i (hr i z hz)
  have ht := (tm (d := d)).continuous.continuousAt (x := hor z) |>.tendsto
  have hx := (spatial (d := d)).continuous.continuousAt (x := hor z) |>.tendsto
  rw [tm_hor] at ht
  rw [spatial_hor] at hx
  have hnot : ∀ᶠ y in 𝓝 z, (A.c i).symm y ∉ B :=
    ((A.c i).symm.continuousAt hz).tendsto.eventually (hB.isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [ht.eventually ho,hx.eventually hnot,
    hx.eventually ((A.c i).open_target.mem_nhds hz)] with p hp hp' hp''
  have he : C.proj (C.lift i (spatial p)) ∉ B := by rwa [C.inverse i _ hp'']
  simp only [branch,one_smul,tm_hor,spatial_hor,hp _ he]

variable [T2Space S] [BorelSpace S] [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]

/-- The first variation for a target presented isometrically in graph
coordinates. The main module verifies the two target presentations. -/
theorem variationLaw (hI : TargetIsometries Γ K)
    (k : Z → H0 K) (f : U → Z) (regular : (Joint d → Z) → Joint d → Prop)
    (hk : ∀ γ : Γ, ∀ x, k (γ • x) = γ • k x)
    (hf : ∀ γ : Γ, ∀ x, f (γ • x) = γ • f x)
    (hs : ∀ q p, regular q p → SmoothPlotAt (k ∘ q) p)
    (P : PlotMetric d Z)
    (hP : ∀ q p, regular q p → ∀ a b, gram (k ∘ q) a b p = P q a b p) :
    C.VariationLaw k f regular P := by
  refine ⟨C.tension_equivariant hI k f regular hk hf hs P hP,?_⟩
  intro F h0 hreg heq hsupport
  obtain ⟨B,hB,ho⟩ := hsupport
  let G := fun t x => k (F t x)
  let q := fun i => C.branch G i 1
  have reg (i : S) (a : Γ) (z : Rn d) (hz : z ∈ (A.c i).target) :
      ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt (C.branch G i a) p :=
    (hreg i a z hz).mono fun p h => hs (C.branch F i a) p h
  have rg (i : S) (z : Rn d) (hz : z ∈ (A.c i).target) := reg i 1 z hz
  have rp (i : S) (z : Rn d) (hz : z ∈ (A.c i).target) := (rg i z hz).self_of_nhds
  have ge : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : Γ, ∀ x, G t (γ • x) = γ • G t x := by
    filter_upwards [heq] with t ht
    intro γ x
    dsimp [G]
    rw [ht,hk]
  have go : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, C.proj x ∉ B → G t x = G 0 x := by
    filter_upwards [ho] with t ht
    intro x hx
    dsimp [G]
    rw [ht x hx,h0]
  obtain ⟨u,v,uc,vc,us,vs,ui,vi,hbase,hint⟩ :=
    A.descend q rp (C.matching hI G rg ge) hB (C.outside hI G rp hB go)
  refine ⟨u,v,uc,vc,us,vs,ui,vi,?_,hint⟩
  intro x
  let i := C.proj x
  let z := A.c i i
  let a := C.turn x
  let p := C.branch G i a
  have hz : z ∈ (A.c i).target := (A.c i).map_source (A.center i)
  have hp : ∀ᶠ y in 𝓝 (hor z), SmoothPlotAt p y := reg i a z hz
  have hq : ∀ᶠ y in 𝓝 (hor z), SmoothPlotAt (q i) y := rg i z hz
  have ht := (tm (d := d)).continuous.continuousAt (x := hor z) |>.tendsto
  rw [tm_hor] at ht
  have ee : ∀ᶠ y in 𝓝 (hor z), p y = a • q i y := by
    filter_upwards [ht.eventually ge] with y hy
    simp only [p,q,branch,one_smul,hy]
  have hm : ∀ᶠ y in 𝓝 (hor z), ∀ b c, gram p b c y = gram (q i) b c y := by
    filter_upwards [nearby ee,hq] with y hy hr
    intro b c
    exact (gram_congr (r := fun w => a • q i w) hy b c).trans (gram_isometry hI a hr b c)
  have hh : A.energy i p z =ᶠ[𝓝 (0 : ℝ)] A.energy i (q i) z := by
    filter_upwards [alongTime hm] with t ht'
    simp only [MetricAtlas.energy,ht']
  have hline : (fun t => liftPlot p (point t z)) = (fun t => (G t x).coord) := by
    funext t
    have hturn : a • C.lift i z = x := C.turn_spec x
    simp only [p,branch,liftPlot,tm_point,spatial_point,hturn]
  have hvel : HasDerivAt (fun t => (G t x).coord) (vertical p z) 0 := by
    rw [← hline]
    exact dirHas (hp.self_of_nhds.1.differentiableAt (by simp)) (timeAxis d)
  have hv : speed G x = vertical p z := hvel.deriv
  have hslice : p ∘ hor = C.representative (k ∘ f) i a := by
    funext y
    simp only [Function.comp_apply,p,branch,tm_hor,spatial_hor,G,h0,representative]
  have hb := hbase i i (A.center i)
  have hvalue := A.value_eq i hp
  rw [hslice] at hvalue
  have hM : ∀ᶠ y in 𝓝 (hor z), ∀ b c,
      gram p b c y = P (C.branch F i a) b c y :=
    (hreg i a z hz).mono fun y hy => hP (C.branch F i a) y hy
  have hc := A.metricComparison i (M := P (C.branch F i a)) hp.self_of_nhds hM
  have hd : HasDerivAt (A.energy i p z) (u i) 0 := by
    first | exact hb.1.congr_of_eventuallyEq hh | exact hb.1.congr_of_eventuallyEq hh.symm
  have hd' : HasDerivAt (A.metricEnergy i (P (C.branch F i a)) z) (u i) 0 := by
    first | exact hd.congr_of_eventuallyEq hc.1.symm | exact hd.congr_of_eventuallyEq hc.1
  have hpair : A.value i p z = v i := (A.value_congr i hm).trans hb.2
  have hs' : HasDerivAt (fun t => (G t x).coord) (speed G x) 0 := by
    rw [hv]
    exact hvel
  have ht' : C.tension (k ∘ f) x (speed G x) = v i := by
    rw [hv]
    exact hvalue.symm.trans hpair
  exact ⟨hs',hd,ht',hd',hc.2.symm.trans hpair⟩

end SheetCover
end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end
