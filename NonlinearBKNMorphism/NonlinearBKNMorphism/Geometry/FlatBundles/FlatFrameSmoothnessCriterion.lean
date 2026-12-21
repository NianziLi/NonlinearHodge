import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatBundleIsomorphism
import NonlinearBKNMorphism.Geometry.Coverings.SmoothHomotopyPrimitive
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.12 near line 1945.

This module proves the smoothness and class tests used in that proof.
The diagonal quotients and the canonical evaluation come from Lemma 5.11.
Choosing one lift of each base point supplies set-theoretic coordinates
for storing arbitrary fiber tensors. No regularity of that choice is used.

The paper's equation `eq:space_kah_metric` defines H₀ by equality of
cohomology classes of Kähler forms. In the proof of Lemma 5.12, direction
(1) ⇒ (2), Definition 4.18 is applied as the condition that the pullback
in each principal frame belongs to [ω_Y]. For closed real forms equality
of de Rham classes means that the difference is the exterior derivative
of a global smooth real one-form. The potential description in the paper
requires compactness of Y and is unnecessary for this argument.

The lemmas smoothClosed_iff_coordinates and holomorphicAction_iff_coordinates
expose the imported differential conditions. The main theorem states all
the deck, fiberwise Kähler and smoothness conditions explicitly.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.Lemma511
  (FlatTotal PrincipalTotal xRep pRep evaluateP)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
  (Bil reparam pullTwo twoChart SmoothClosed SmoothOne exteriorOne)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (coordinates tangentLinear IsKahler H0 HolomorphicAction preserveClass)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion

universe u

private lemma nearOpen {M : Type*} {N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → N} {x : M}
    {U : Set N} (hf : ContinuousAt f x) (ho : IsOpen U) (hx : f x ∈ U) :
    ∀ᶠ t in 𝓝 x, f t ∈ U :=
  hf.eventually (show ∀ᶠ y in 𝓝 (f x), y ∈ U from ho.mem_nhds hx)

private lemma continuousAlong {U : Type*} {V : Type*} {W : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    (f : U → V) (g : V → W) (x : U)
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun t => g (f t)) x :=
  hg.comp hf

private lemma smoothAlong {U : Type*} {V : Type*} {W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : U → V) (g : V → W) (x : U)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    ContDiffAt ℝ ∞ (fun t => g (f t)) x :=
  hg.comp x hf

private def ChartRegular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y] (f : Y → Y) : Prop :=
  Continuous f ∧ ∀ (a b : Y) (z : E), z ∈ (chartAt E a).target →
    f ((chartAt E a).symm z) ∈ (chartAt E b).source →
    DifferentiableAt ℝ (coordinates E f a b) z

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]

/-- The imported closed-form condition includes skew symmetry, smoothness
of the transported bilinear coefficients throughout every chart target,
and the vanishing exterior derivative on three coordinate vectors. -/
lemma smoothClosed_iff_coordinates (θ : Y → Bil E) :
    SmoothClosed θ ↔
      (∀ (y : Y) (u v : E), θ y u v = -(θ y v u)) ∧
      ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
        ContDiffAt ℝ ∞ (twoChart θ b) z ∧
        ∀ u v t : E, fderiv ℝ (twoChart θ b) z u v t =
          fderiv ℝ (twoChart θ b) z v u t -
          fderiv ℝ (twoChart θ b) z t u v :=
  Iff.rfl

/-- In particular the bilinear fields in the Kähler hypothesis really
are alternating two-forms. Their coordinate closedness is the same
condition used by the imported homotopy formula. -/
lemma kahlerAlternating [NormedSpace ℂ E] {θ : Y → Bil E}
    (hθ : IsKahler θ) (y : Y) (v : E) : θ y v v = 0 := by
  have hc : SmoothClosed θ := by
    first
    | exact hθ.1
    | exact hθ.2.1
    | exact hθ.2.2
    | exact hθ.2
  have hskew := ((smoothClosed_iff_coordinates θ).mp hc).1 y v v
  have he : (2 : ℝ) * θ y v v = 0 := by
    rw [two_mul]
    exact (congrArg (fun r : ℝ => r + θ y v v) hskew).trans (neg_add_cancel _)
  exact (mul_eq_zero.mp he).resolve_left (by simp)

/-- Equality of real de Rham classes for closed two-forms. The same
covector field α is used in every chart. Its exterior derivative is the
antisymmetrization of the derivative of its chart coefficient. -/
def SameRealClass (η w : Y → Bil E) : Prop :=
  ∃ α : Y → E →L[ℝ] ℝ,
    let a : Y → E → E →L[ℝ] ℝ := fun b z =>
      let y := (chartAt E b).symm z
      (α y).comp (fderiv ℝ (coordinates E id b y) z)
    (∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
      ContDiffAt ℝ ∞ (a b) z) ∧
    ∀ (y : Y) (v t : E),
      η y v t - w y v t =
        fderiv ℝ (a y) (chartAt E y y) v t -
        fderiv ℝ (a y) (chartAt E y y) t v

private lemma twice (w : Bil E) (L K : E →L[ℝ] E) :
    reparam (reparam w L) K = reparam w (L.comp K) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  rfl

private lemma readPull (w : Y → Bil E) (f : Y → Y) (y : Y) :
    pullTwo w f y = reparam (w (f y)) (tangentLinear E f y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  rfl

private lemma unitPull (G : Type u) [Group G] [MulAction G Y]
    (w : Y → Bil E) : pullTwo w (fun y : Y => (1 : G) • y) = w := by
  have hi : (fun y : Y => (1 : G) • y) = (id : Y → Y) :=
    funext (fun y => one_smul G y)
  rw [hi]
  funext y
  rw [readPull]
  have hp := (chartAt E y).map_source (mem_chart_source E y)
  have he : coordinates E (id : Y → Y) y y =ᶠ[𝓝 (chartAt E y y)]
      (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp] with z hz
    exact (chartAt E y).right_inv hz
  have hd : tangentLinear E (id : Y → Y) y = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  rw [hd]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  rfl

private lemma coordChain {f k : Y → Y} (hf : ChartRegular E f)
    (hk : ChartRegular E k) (b c d : Y) (z : E)
    (hz : z ∈ (chartAt E b).target)
    (hc : f ((chartAt E b).symm z) ∈ (chartAt E c).source)
    (hd : k (f ((chartAt E b).symm z)) ∈ (chartAt E d).source) :
    fderiv ℝ (coordinates E (k ∘ f) b d) z =
      (fderiv ℝ (coordinates E k c d) (coordinates E f b c z)).comp
        (fderiv ℝ (coordinates E f b c) z) := by
  have ht : coordinates E f b c z ∈ (chartAt E c).target :=
    (chartAt E c).map_source hc
  have hkd : k ((chartAt E c).symm (coordinates E f b c z)) ∈
      (chartAt E d).source := by
    unfold coordinates
    rw [(chartAt E c).left_inv hc]
    exact hd
  have hcont : ContinuousAt (fun t : E => f ((chartAt E b).symm t)) z :=
    hf.1.continuousAt.comp ((chartAt E b).symm.continuousAt hz)
  have he : coordinates E (k ∘ f) b d =ᶠ[𝓝 z]
      coordinates E k c d ∘ coordinates E f b c := by
    filter_upwards [nearOpen hcont (chartAt E c).open_source hc] with t h
    change chartAt E d (k (f ((chartAt E b).symm t))) =
      chartAt E d (k ((chartAt E c).symm
        (chartAt E c (f ((chartAt E b).symm t)))))
    rw [(chartAt E c).left_inv h]
  have h₁ := (hf.2 b c z hz hc).hasFDerivAt
  have h₂ := (hk.2 c d _ ht hkd).hasFDerivAt
  exact he.fderiv_eq.trans (h₂.comp z h₁).fderiv

private lemma tangentChain {f k : Y → Y} (hf : ChartRegular E f)
    (hk : ChartRegular E k) (y : Y) :
    tangentLinear E (k ∘ f) y =
      (tangentLinear E k (f y)).comp (tangentLinear E f y) := by
  have hy := mem_chart_source E y
  have hz := (chartAt E y).map_source hy
  have hi := (chartAt E y).left_inv hy
  have h := coordChain hf hk y (f y) (k (f y)) (chartAt E y y) hz
    (by rw [hi]; exact mem_chart_source E _)
    (by rw [hi]; exact mem_chart_source E _)
  have hm : coordinates E f y (f y) (chartAt E y y) = chartAt E (f y) (f y) :=
    congrArg (fun v : Y => chartAt E (f y) (f v)) hi
  rw [hm] at h
  exact h

private lemma startDerivative (hi : ChartRegular E (id : Y → Y))
    {f : Y → Y} (hf : ChartRegular E f) (b : Y) (z : E)
    (hz : z ∈ (chartAt E b).target) :
    fderiv ℝ (coordinates E f b (f ((chartAt E b).symm z))) z =
      (tangentLinear E f ((chartAt E b).symm z)).comp
        (fderiv ℝ (coordinates E id b ((chartAt E b).symm z)) z) :=
  coordChain hi hf b ((chartAt E b).symm z) (f ((chartAt E b).symm z)) z hz
    (mem_chart_source E _) (mem_chart_source E _)

/-- The chart expression of the pullback uses the actual differential
of the map between the two specified fiber charts. -/
private lemma coefficientPull (hi : ChartRegular E (id : Y → Y))
    {f : Y → Y} (hf : ChartRegular E f) (w : Y → Bil E) (b c : Y) (z : E)
    (hz : z ∈ (chartAt E b).target)
    (hc : f ((chartAt E b).symm z) ∈ (chartAt E c).source) :
    twoChart (pullTwo w f) b z =
      reparam (twoChart w c (coordinates E f b c z))
        (fderiv ℝ (coordinates E f b c) z) := by
  let y := (chartAt E b).symm z
  let t := coordinates E f b c z
  have h₁ : fderiv ℝ (coordinates E f b (f y)) z =
      (tangentLinear E f y).comp (fderiv ℝ (coordinates E id b y) z) :=
    startDerivative hi hf b z hz
  have h₂ : fderiv ℝ (coordinates E f b (f y)) z =
      (fderiv ℝ (coordinates E id c (f y)) t).comp
        (fderiv ℝ (coordinates E f b c) z) :=
    coordChain hf hi b c (f y) z hz hc (mem_chart_source E (f y))
  have ht : (chartAt E c).symm t = f y := (chartAt E c).left_inv hc
  change reparam (pullTwo w f y) (fderiv ℝ (coordinates E id b y) z) =
    reparam (reparam (w ((chartAt E c).symm t))
      (fderiv ℝ (coordinates E id c ((chartAt E c).symm t)) t))
        (fderiv ℝ (coordinates E f b c) z)
  rw [readPull, ht, twice, twice, ← h₁, h₂]

/-- Pullback in the fiber coordinates c along the frame e. -/
def frameForm {X : Type*} (c : X → Y) (η : X → Bil E) (e : Y → X)
    (y : Y) : Bil E :=
  reparam (η (e y)) (tangentLinear E (c ∘ e) y)

private lemma frameChain {X : Type*} (c : X → Y) (η : X → Bil E)
    (e : Y → X) (f : Y → Y) (he : ChartRegular E (c ∘ e))
    (hf : ChartRegular E f) :
    frameForm c η (e ∘ f) = pullTwo (frameForm c η e) f := by
  funext y
  rw [readPull]
  change reparam (η (e (f y))) (tangentLinear E ((c ∘ e) ∘ f) y) =
    reparam (reparam (η (e (f y))) (tangentLinear E (c ∘ e) (f y)))
      (tangentLinear E f y)
  rw [tangentChain hf he y, twice]

/-- The explicit coordinate condition is exactly existence of a global
smooth primitive in the imported differential-form conventions. -/
lemma sameRealClass_iff (η w : Y → Bil E) :
    SameRealClass η w ↔
      ∃ α : Y → E →L[ℝ] ℝ, SmoothOne α ∧ η - w = exteriorOne α := by
  constructor
  · rintro ⟨α,hs,hd⟩
    refine ⟨α,hs,?_⟩
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro t
    exact hd y v t
  · rintro ⟨α,hs,hd⟩
    refine ⟨α,hs,?_⟩
    intro y v t
    exact congrArg (fun B : Y → Bil E => B y v t) hd

/-- Equation `eq:space_kah_metric` in the real de Rham convention. -/
lemma memH0_iff [NormedSpace ℂ E] (η w : Y → Bil E) :
    η ∈ H0 w ↔ IsKahler η ∧ SameRealClass η w := by
  change (IsKahler η ∧ ∃ α : Y → E →L[ℝ] ℝ,
    SmoothOne α ∧ η - w = exteriorOne α) ↔ _
  constructor
  · rintro ⟨hk,he⟩
    exact ⟨hk,(sameRealClass_iff η w).mpr he⟩
  · rintro ⟨hk,he⟩
    exact ⟨hk,(sameRealClass_iff η w).mp he⟩

end Coefficients

section JointSmoothness

variable {M : Type*} {N : Type*} {E : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]

/-- Joint smoothness at a parameter value in every fiber chart. The
coefficients are continuous bilinear maps with both vector slots in
the fixed coordinate frame of that chart. -/
def Joint (W : M → Y → Bil E) (x : M) : Prop :=
  ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
    ContDiffAt ℝ ∞ (fun q : M × E => twoChart (W q.1) b q.2) (x,z)

private lemma jointCongr {W W' : M → Y → Bil E} {x : M}
    (h : Joint W x) (he : W' =ᶠ[𝓝 x] W) : Joint W' x := by
  intro b z hz
  apply (h b z hz).congr_of_eventuallyEq
  have hf : ContinuousAt (fun q : M × E => q.1) (x,z) :=
    continuous_fst.continuousAt
  have hh : ∀ᶠ q in 𝓝 (x,z), W' q.1 = W q.1 := hf.eventually he
  filter_upwards [hh] with q hq
  exact congrArg (fun w : Y → Bil E => twoChart w b q.2) hq

private lemma jointPre {W : M → Y → Bil E} {x : N} {f : N → M}
    (hf : ContDiffAt ℝ ∞ f x) (h : Joint W (f x)) :
    Joint (fun t => W (f t)) x := by
  intro b z hz
  have h₁ : ContDiffAt ℝ ∞ (fun q : N × E => q.1) (x,z) :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun q : N × E => q.2) (x,z) :=
    contDiff_snd.contDiffAt
  exact (h b z hz).comp (x,z) ((hf.comp (x,z) h₁).prodMk h₂)

private lemma smoothComposition {U : Type*} {V : Type*} {W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : M} {f : M → V →L[ℝ] W} {g : M → U →L[ℝ] V}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t => (f t).comp (g t)) x := by
  have h : ContDiffAt ℝ ∞ (fun _ : M => ContinuousLinearMap.compL ℝ U V W) x :=
    contDiffAt_const
  exact (h.clm_apply hf).clm_apply hg

private lemma smoothReparam {x : M} {w : M → Bil E} {L : M → E →L[ℝ] E}
    (hw : ContDiffAt ℝ ∞ w x) (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun t => reparam (w t) (L t)) x := by
  have h : ContDiffAt ℝ ∞
      (fun _ : M => (ContinuousLinearMap.compL ℝ E E ℝ).flip) x :=
    contDiffAt_const
  exact smoothComposition (h.clm_apply hL) (smoothComposition hw hL)

end JointSmoothness

/-- Real smoothness at x in the preferred chart of the image point. -/
def InCoordinates (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : Type u} [TopologicalSpace G] [ChartedSpace A G]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (g : M → G) (x : M) : Prop :=
  ContinuousAt g x ∧ ContDiffAt ℝ ∞ (fun t => chartAt A (g x) (g t)) x

section Parameters

variable {M : Type*} {A : Type*} {E : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G Y : Type u} [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace Y] [ChartedSpace E Y]

private lemma inverseSecond (x : M) (g : G) :
    InCoordinates A (fun q : M × A => (chartAt A g).symm q.2)
      (x, chartAt A g g) := by
  have hs := mem_chart_source A g
  have ht := (chartAt A g).map_source hs
  have hp : ContDiffAt ℝ ∞ (fun q : M × A => q.2) (x, chartAt A g g) :=
    contDiff_snd.contDiffAt
  have hc : ContinuousAt (fun q : M × A => (chartAt A g).symm q.2)
      (x, chartAt A g g) :=
    continuousAlong (fun q : M × A => q.2)
      (fun t : A => (chartAt A g).symm t) (x, chartAt A g g)
      hp.continuousAt ((chartAt A g).symm.continuousAt ht)
  refine ⟨hc, ?_⟩
  change ContDiffAt ℝ ∞ (fun q : M × A =>
    chartAt A ((chartAt A g).symm (chartAt A g g)) ((chartAt A g).symm q.2))
      (x, chartAt A g g)
  rw [(chartAt A g).left_inv hs]
  apply hp.congr_of_eventuallyEq
  filter_upwards [nearOpen hp.continuousAt (chartAt A g).open_target ht] with q hq
  exact (chartAt A g).right_inv hq

private lemma graphRestriction (W : M → G → Y → Bil E) (x : M)
    (h : ∀ g : G, Joint (fun q : M × A => W q.1 ((chartAt A g).symm q.2))
      (x, chartAt A g g)) {k : M → G} (hk : InCoordinates A k x) :
    Joint (fun t => W t (k t)) x := by
  let g := k x
  let J : M → M × A := fun t => (t, chartAt A g (k t))
  have hJ : ContDiffAt ℝ ∞ J x := contDiffAt_id.prodMk hk.2
  have hb : Joint (fun q : M × A => W q.1 ((chartAt A g).symm q.2)) (J x) :=
    h g
  refine jointCongr (jointPre hJ hb) ?_
  filter_upwards [nearOpen hk.1 (chartAt A g).open_source (mem_chart_source A g)]
    with t ht
  change W t (k t) = W t ((chartAt A g).symm (chartAt A g (k t)))
  rw [(chartAt A g).left_inv ht]

private lemma rightSlice (R : A × E → E) (u : A) (z : E)
    (h : ContDiffAt ℝ ∞ R (u,z)) :
    fderiv ℝ (fun t : E => R (u,t)) z =
      (fderiv ℝ R (u,z)).comp
        ((0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)) := by
  have hc : HasFDerivAt (fun _ : E => u) (0 : E →L[ℝ] A) z := by
    apply hasFDerivAt_const
  have hp : HasFDerivAt (fun t : E => (u,t))
      ((0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)) z :=
    hc.prodMk (hasFDerivAt_id z)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp z hp).fderiv

variable [NormedSpace ℂ A] [NormedSpace ℂ E] [Group G] [MulAction G Y]

/-- The action hypothesis is precisely joint continuity and the smooth
Cauchy–Riemann criterion in both blocks of the product charts. In
particular there is no class-preservation hypothesis in this predicate. -/
lemma holomorphicAction_iff_coordinates :
    HolomorphicAction A E G Y ↔
      Continuous (fun q : G × Y => q.1 • q.2) ∧
      ∀ (a : G) (b c : Y) (u : A) (z : E),
        u ∈ (chartAt A a).target → z ∈ (chartAt E b).target →
        (chartAt A a).symm u • (chartAt E b).symm z ∈ (chartAt E c).source →
        let R : A × E → E := fun q =>
          chartAt E c ((chartAt A a).symm q.1 • (chartAt E b).symm q.2)
        ContDiffAt ℝ ∞ R (u,z) ∧
        (∀ v : A, fderiv ℝ (fun s : A => R (s,z)) u (Complex.I • v) =
          Complex.I • fderiv ℝ (fun s : A => R (s,z)) u v) ∧
        ∀ w : E, fderiv ℝ (fun t : E => R (u,t)) z (Complex.I • w) =
          Complex.I • fderiv ℝ (fun t : E => R (u,t)) z w :=
  Iff.rfl

private lemma actionRegular (h : HolomorphicAction A E G Y) (g : G) :
    ChartRegular E (fun y : Y => g • y) := by
  have ha := (holomorphicAction_iff_coordinates
    (A := A) (E := E) (G := G) (Y := Y)).mp h
  constructor
  · have hp : Continuous (fun y : Y => (g,y)) :=
      continuous_const.prodMk continuous_id
    exact ha.1.comp hp
  · intro b c z hz hc
    have hi := (chartAt A g).left_inv (mem_chart_source A g)
    have hu := (chartAt A g).map_source (mem_chart_source A g)
    have hm : (chartAt A g).symm (chartAt A g g) • (chartAt E b).symm z ∈
        (chartAt E c).source := by
      rw [hi]
      exact hc
    have H := (ha.2 g b c (chartAt A g g) z hu hz hm).1
    have hp : ContDiffAt ℝ ∞ (fun t : E => (chartAt A g g,t)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    have hd : ContDiffAt ℝ ∞ (coordinates E
        (fun y : Y => (chartAt A g).symm (chartAt A g g) • y) b c) z :=
      H.comp z hp
    rw [hi] at hd
    exact hd.differentiableAt (by simp)

private lemma identityRegular (h : HolomorphicAction A E G Y) :
    ChartRegular E (id : Y → Y) := by
  have he : (fun y : Y => (1 : G) • y) = (id : Y → Y) :=
    funext (fun y => one_smul G y)
  rw [← he]
  exact actionRegular h 1

/-- The fiber differential of the joint action is its full differential
composed with the inclusion of the second summand. Its dependence on
both the group parameter and the fiber point is therefore smooth. -/
private lemma varyingPull (h : HolomorphicAction A E G Y)
    {W : M → Y → Bil E} {k : M → G} {x : M}
    (hw : Joint W x) (hk : InCoordinates A k x) :
    Joint (fun t => pullTwo (W t) (fun y : Y => k t • y)) x := by
  intro b z hz
  let a := k x
  let c := k x • (chartAt E b).symm z
  let R : A × E → E := fun q =>
    coordinates E (fun y : Y => (chartAt A a).symm q.1 • y) b c q.2
  let P : M × E → A × E := fun q => (chartAt A a (k q.1),q.2)
  let i : E →L[ℝ] (A × E) :=
    (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  have hR (q : M × E) (hu : k q.1 ∈ (chartAt A a).source)
      (hv : q.2 ∈ (chartAt E b).target)
      (hc : k q.1 • (chartAt E b).symm q.2 ∈ (chartAt E c).source) :
      ContDiffAt ℝ ∞ R (P q) := by
    have he : (chartAt A a).symm (chartAt A a (k q.1)) •
        (chartAt E b).symm q.2 ∈ (chartAt E c).source := by
      rw [(chartAt A a).left_inv hu]
      exact hc
    exact (h.2 a b c (chartAt A a (k q.1)) q.2
      ((chartAt A a).map_source hu) hv he).1
  have hr := hR (x,z) (mem_chart_source A a) hz (mem_chart_source E c)
  have h₁ : ContDiffAt ℝ ∞ (fun q : M × E => q.1) (x,z) :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun q : M × E => q.2) (x,z) :=
    contDiff_snd.contDiffAt
  have hchart : ContDiffAt ℝ ∞
      (fun q : M × E => chartAt A a (k q.1)) (x,z) :=
    smoothAlong (fun q : M × E => q.1)
      (fun t : M => chartAt A a (k t)) (x,z) h₁ hk.2
  have hp : ContDiffAt ℝ ∞ P (x,z) := hchart.prodMk h₂
  have he : R (P (x,z)) = chartAt E c c :=
    congrArg (fun g : G => chartAt E c (g • (chartAt E b).symm z))
      ((chartAt A a).left_inv (mem_chart_source A a))
  have ht : R (P (x,z)) ∈ (chartAt E c).target := by
    rw [he]
    exact (chartAt E c).map_source (mem_chart_source E c)
  have hrp : ContDiffAt ℝ ∞ (fun q : M × E => R (P q)) (x,z) :=
    smoothAlong P R (x,z) hp hr
  have hpair : ContDiffAt ℝ ∞
      (fun q : M × E => (q.1,R (P q))) (x,z) :=
    h₁.prodMk hrp
  have hcoef : ContDiffAt ℝ ∞
      (fun q : M × E => twoChart (W q.1) c (R (P q))) (x,z) :=
    smoothAlong (fun q : M × E => (q.1,R (P q)))
      (fun t : M × E => twoChart (W t.1) c t.2)
      (x,z) hpair (hw c (R (P (x,z))) ht)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ R) (P (x,z)) :=
    hr.fderiv_right (by simp)
  have hi : ContDiffAt ℝ ∞ (fun _ : M × E => i) (x,z) := contDiffAt_const
  have hL : ContDiffAt ℝ ∞
      (fun q : M × E => (fderiv ℝ R (P q)).comp i) (x,z) :=
    smoothComposition (hd.comp (x,z) hp) hi
  apply (smoothReparam hcoef hL).congr_of_eventuallyEq
  have hg : ContinuousAt (fun q : M × E => k q.1) (x,z) :=
    hk.1.comp h₁.continuousAt
  have hy : ContinuousAt (fun q : M × E => (chartAt E b).symm q.2) (x,z) :=
    ((chartAt E b).symm.continuousAt hz).comp h₂.continuousAt
  have ha : ContinuousAt
      (fun q : M × E => k q.1 • (chartAt E b).symm q.2) (x,z) :=
    h.1.continuousAt.comp (hg.prodMk hy)
  filter_upwards [nearOpen hg (chartAt A a).open_source (mem_chart_source A a),
    nearOpen h₂.continuousAt (chartAt E b).open_target hz,
    nearOpen ha (chartAt E c).open_source (mem_chart_source E c)] with q hu hv hc
  have hs := rightSlice R (chartAt A a (k q.1)) q.2 (hR q hu hv hc)
  change fderiv ℝ (coordinates E
    (fun y : Y => (chartAt A a).symm (chartAt A a (k q.1)) • y) b c) q.2 =
      (fderiv ℝ R (P q)).comp i at hs
  rw [(chartAt A a).left_inv hu] at hs
  have ev : R (P q) = coordinates E (fun y : Y => k q.1 • y) b c q.2 :=
    congrArg (fun g : G => chartAt E c (g • (chartAt E b).symm q.2))
      ((chartAt A a).left_inv hu)
  change twoChart (pullTwo (W q.1) (fun y : Y => k q.1 • y)) b q.2 =
    reparam (twoChart (W q.1) c (R (P q))) ((fderiv ℝ R (P q)).comp i)
  rw [ev, ← hs]
  exact coefficientPull (identityRegular h) (actionRegular h (k q.1))
    (W q.1) b c q.2 hv hc

end Parameters

section Covering

variable {D S : Type u} [TopologicalSpace D] [TopologicalSpace S]

/-- A section of the covering on U. Values outside U are unused.
The covering carries the atlas pulled back from the base, so continuous
local inverses of π are smooth in this atlas. -/
def Sheet (π : D → S) (U : Set S) (σ : S → D) : Prop :=
  IsOpen U ∧ ∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s

private lemma localSheet {π : D → S} (hp : IsCoveringMap π) (a : D) :
    ∃ (U : Set S) (σ : S → D), Sheet π U σ ∧ π a ∈ U ∧
      ∀ᶠ d in 𝓝 a, σ (π d) = d := by
  obtain ⟨e,ha,he⟩ := hp.isLocalHomeomorph a
  have hπ (t : D) : π t = e t := congrFun he t
  refine ⟨e.target,e.symm,⟨e.open_target,?_⟩,?_,?_⟩
  · intro s hs
    exact ⟨e.symm.continuousAt hs,(hπ (e.symm s)).trans (e.right_inv hs)⟩
  · rw [hπ a]
    exact e.map_source ha
  · filter_upwards [e.open_source.mem_nhds ha] with d hd
    exact (congrArg (fun s : S => e.symm s) (hπ d)).trans (e.left_inv hd)

end Covering

section Tests

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S D : Type u} [TopologicalSpace S] [ChartedSpace F S] [TopologicalSpace D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]

/-- Joint coefficient regularity in the base chart at s. -/
def AtBase (W : S → Y → Bil E) (s : S) : Prop :=
  Joint (fun t : F => W ((chartAt F s).symm t)) (chartAt F s s)

/-- Smoothness on the covering times Y, tested in a covering chart
through every point of the covering. -/
def SmoothCover (π : D → S) (W : D → Y → Bil E) : Prop :=
  ∀ a : D, ∃ (U : Set S) (σ : S → D), Sheet π U σ ∧ π a ∈ U ∧
    (∀ᶠ d in 𝓝 a, σ (π d) = d) ∧ AtBase F (fun s => W (σ s)) (π a)

/-- The simultaneous test in all local inverse sheets. -/
def InSheets (π : D → S) (W : D → Y → Bil E) : Prop :=
  ∀ (U : Set S) (σ : S → D), Sheet π U σ →
    ∀ s ∈ U, AtBase F (fun t => W (σ t)) s

private lemma baseCongr {W W' : S → Y → Bil E} {s : S}
    (h : AtBase F W s) (he : W' =ᶠ[𝓝 s] W) : AtBase F W' s := by
  have hs := mem_chart_source F s
  have hi := (chartAt F s).left_inv hs
  have hc := (chartAt F s).symm.continuousAt ((chartAt F s).map_source hs)
  have he' : W' =ᶠ[𝓝 ((chartAt F s).symm (chartAt F s s))] W := by
    rw [hi]
    exact he
  unfold AtBase at h ⊢
  refine jointCongr h ?_
  exact hc.eventually he'

private lemma coverIff (π : D → S) (hp : IsCoveringMap π) (W : D → Y → Bil E) :
    SmoothCover F π W ↔ InSheets F π W := by
  constructor
  · intro h U σ hσ s hs
    obtain ⟨V,τ,_,_,hl,ht⟩ := h (σ s)
    rw [(hσ.2 s hs).2] at ht
    refine baseCongr F ht ?_
    have hh : ∀ᶠ t in 𝓝 s, τ (π (σ t)) = σ t :=
      (hσ.2 s hs).1.eventually hl
    filter_upwards [hh,hσ.1.mem_nhds hs] with t he hu
    rw [(hσ.2 t hu).2] at he
    exact congrArg W he.symm
  · intro h a
    obtain ⟨U,σ,hσ,ha,hl⟩ := localSheet hp a
    exact ⟨U,σ,hσ,ha,hl,h U σ hσ _ ha⟩

variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
  {Γ G : Type u} [Group Γ] [Group G] [MulAction Γ D]
  [TopologicalSpace G] [ChartedSpace A G]

/-- Joint smoothness in the principal charts (s,g) ↦ [σ(s),g]. -/
def SmoothPrincipal (ρ : Γ →* G) (π : D → S)
    (W : PrincipalTotal D ρ → Y → Bil E) : Prop :=
  ∀ (U : Set S) (σ : S → D), Sheet π U σ → ∀ s ∈ U, ∀ g : G,
    Joint (fun q : F × A => W (pRep ρ (σ ((chartAt F s).symm q.1))
      ((chartAt A g).symm q.2))) (chartAt F s s, chartAt A g g)

/-- The section equation and smoothness in the induced principal charts.
The local group coordinate k is an arbitrary smooth map into G. All
functions on S in this definition represent restrictions to open sets. -/
def LocalSection (ρ : Γ →* G) (π : D → S) (U : Set S)
    (p : S → PrincipalTotal D ρ) : Prop :=
  IsOpen U ∧
  (∀ s ∈ U, ∃ (d : D) (g : G), π d = s ∧ p s = pRep ρ d g) ∧
  ∀ s ∈ U, ∃ (V : Set S) (σ : S → D) (k : S → G),
    Sheet π V σ ∧ s ∈ V ∧
    InCoordinates A (fun t : F => k ((chartAt F s).symm t)) (chartAt F s s) ∧
    p =ᶠ[𝓝 s] (fun t => pRep ρ (σ t) (k t))

/-- The smoothness test along every smooth local principal section. -/
def SectionTest (ρ : Γ →* G) (π : D → S)
    (W : PrincipalTotal D ρ → Y → Bil E) : Prop :=
  ∀ (U : Set S) (p : S → PrincipalTotal D ρ), LocalSection F A ρ π U p →
    ∀ s ∈ U, AtBase F (fun t => W (p t)) s

private lemma toPrincipal [NormedSpace ℂ A] [NormedSpace ℂ E] [MulAction G Y]
    (h : HolomorphicAction A E G Y) {ρ : Γ →* G} {π : D → S}
    {T : D → Y → Bil E} {W : PrincipalTotal D ρ → Y → Bil E}
    (he : ∀ (d : D) (g : G), W (pRep ρ d g) =
      pullTwo (T d) (fun y : Y => g • y))
    (hc : InSheets F π T) : SmoothPrincipal F A ρ π W := by
  intro U σ hσ s hs g
  have ht : Joint (fun t : F => T (σ ((chartAt F s).symm t)))
      (chartAt F s s) := hc U σ hσ s hs
  have hp : ContDiffAt ℝ ∞ (fun q : F × A => q.1)
      (chartAt F s s,chartAt A g g) := contDiff_fst.contDiffAt
  have hg := inverseSecond (A := A) (chartAt F s s) g
  have hj := varyingPull h (jointPre hp ht) hg
  refine jointCongr hj ?_
  exact Filter.Eventually.of_forall fun q =>
    he (σ ((chartAt F s).symm q.1)) ((chartAt A g).symm q.2)

private lemma restrictSections {ρ : Γ →* G} {π : D → S}
    {W : PrincipalTotal D ρ → Y → Bil E}
    (h : SmoothPrincipal F A ρ π W) : SectionTest F A ρ π W := by
  intro U p hp s hs
  obtain ⟨V,σ,k,hσ,hv,hk,he⟩ := hp.2.2 s hs
  have hb : AtBase F (fun t => W (pRep ρ (σ t) (k t))) s :=
    graphRestriction (fun (t : F) (g : G) =>
      W (pRep ρ (σ ((chartAt F s).symm t)) g))
        (chartAt F s s) (h V σ hσ s hv) hk
  refine baseCongr F hb ?_
  filter_upwards [he] with t ht
  exact congrArg W ht

private lemma fromSections {ρ : Γ →* G} {π : D → S}
    {T : D → Y → Bil E} {W : PrincipalTotal D ρ → Y → Bil E}
    (he : ∀ d : D, W (pRep ρ d 1) = T d)
    (h : SectionTest F A ρ π W) : InSheets F π T := by
  intro U σ hσ s hs
  let p : S → PrincipalTotal D ρ := fun t => pRep ρ (σ t) 1
  have hp : LocalSection F A ρ π U p := by
    refine ⟨hσ.1,?_,?_⟩
    · intro t ht
      exact ⟨σ t,1,(hσ.2 t ht).2,rfl⟩
    · intro t ht
      refine ⟨U,σ,fun _ => (1 : G),hσ,ht,?_,?_⟩
      · refine ⟨continuousAt_const,?_⟩
        change ContDiffAt ℝ ∞ (fun _ : F => chartAt A (1 : G) (1 : G))
          (chartAt F t t)
        exact contDiffAt_const
      · exact Filter.Eventually.of_forall (fun _ => rfl)
  refine baseCongr F (h U p hp s hs) ?_
  exact Filter.Eventually.of_forall fun t => (he (σ t)).symm

end Tests

section Representatives

variable {Γ D S G : Type u} [Group Γ] [Group G] [MulAction Γ D]

private def baseLift {π : D → S} (hs : Function.Surjective π) (s : S) : D :=
  Classical.choose (hs s)

private lemma baseLift_spec {π : D → S} (hs : Function.Surjective π) (s : S) :
    π (baseLift hs s) = s := Classical.choose_spec (hs s)

private def deckToLift {π : D → S} (hs : Function.Surjective π)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b) (d : D) : Γ :=
  Classical.choose ((ht d (baseLift hs (π d)) (baseLift_spec hs _)).exists)

private lemma deckToLift_spec {π : D → S} (hs : Function.Surjective π)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b) (d : D) :
    deckToLift hs ht d • d = baseLift hs (π d) :=
  Classical.choose_spec ((ht d (baseLift hs (π d)) (baseLift_spec hs _)).exists)

/-- Set-theoretic fiber coordinates on the diagonal quotient. The inverse
sends (s,y) to [r(s),y]. The coordinate of [d,y] is (π(d),ρ(γ)y),
where γ carries d to the chosen lift r(π(d)). The uniqueness clause
of the deck action proves independence of the quotient representative. -/
def fiberCoordinates (ρ : Γ →* G) (π : D → S) (hs : Function.Surjective π)
    (hi : ∀ (γ : Γ) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    (Y : Type u) [MulAction G Y] : FlatTotal D ρ Y ≃ S × Y := by
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  let read : FlatTotal D ρ Y → S × Y := by
    intro x
    refine Quotient.lift (fun z : D × Y =>
      (π z.1,ρ (deckToLift hs ht z.1) • z.2)) ?_ x
    rintro ⟨a,y⟩ ⟨b,v⟩ ⟨γ,hγ⟩
    change (γ • b,ρ γ • v) = (a,y) at hγ
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hγ
    have he : deckToLift hs ht (γ • b) * γ = deckToLift hs ht b :=
      (ht b (baseLift hs (π b)) (baseLift_spec hs _)).unique
        (by rw [mul_smul,deckToLift_spec,hi]) (deckToLift_spec hs ht b)
    change (π (γ • b),ρ (deckToLift hs ht (γ • b)) • (ρ γ • v)) =
      (π b,ρ (deckToLift hs ht b) • v)
    rw [hi,smul_smul,← map_mul,he]
  refine ⟨read,fun p => xRep ρ (baseLift hs p.1) p.2,?_,?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h z =>
      change xRep ρ (baseLift hs (π z.1)) (ρ (deckToLift hs ht z.1) • z.2) =
        xRep ρ z.1 z.2
      apply Quotient.sound
      exact ⟨deckToLift hs ht z.1,Prod.ext (deckToLift_spec hs ht z.1) rfl⟩
  · rintro ⟨s,y⟩
    have hd : deckToLift hs ht (baseLift hs s) = (1 : Γ) := by
      refine (ht (baseLift hs s) (baseLift hs (π (baseLift hs s)))
        (baseLift_spec hs _)).unique (deckToLift_spec hs ht _) ?_
      rw [one_smul,baseLift_spec hs s]
    change (π (baseLift hs s),ρ (deckToLift hs ht (baseLift hs s)) • y) = (s,y)
    rw [hd,map_one,one_smul,baseLift_spec hs s]

end Representatives

section Vertical

variable {Γ D S G Y : Type u} [Group Γ] [Group G]
  [MulAction Γ D] [MulAction G Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- A(d) is the pullback along y ↦ [d,y]. -/
def flatForm (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (d : D) : Y → Bil E :=
  frameForm (fun x => (C x).2) η (xRep ρ d)

/-- B(p) uses the canonical evaluation of Lemma 5.11, which identifies
[p,y] in the associated bundle with its image in the flat quotient. -/
def principalForm (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (p : PrincipalTotal D ρ) : Y → Bil E :=
  frameForm (fun x => (C x).2) η (evaluateP ρ p)

/-- The differential of the inverse bundle chart with the base coordinate
fixed gives the vertical coefficient of the tensor on the flat quotient. -/
def verticalCoefficient (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (d : D) (b : Y) (z : E) : Bil E :=
  let e : E → FlatTotal D ρ Y := fun t => xRep ρ d ((chartAt E b).symm t)
  reparam (η (e z))
    (fderiv ℝ (fun t => chartAt E (C (e z)).2 (C (e t)).2) z)

private lemma verticalEq (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (hi : ChartRegular E (id : Y → Y))
    (d : D) (hd : ChartRegular E (fun y : Y => (C (xRep ρ d y)).2))
    (b : Y) (z : E) (hz : z ∈ (chartAt E b).target) :
    verticalCoefficient ρ C η d b z = twoChart (flatForm ρ C η d) b z := by
  let f : Y → Y := fun y => (C (xRep ρ d y)).2
  let y := (chartAt E b).symm z
  have hder : fderiv ℝ (coordinates E f b (f y)) z =
      (tangentLinear E f y).comp (fderiv ℝ (coordinates E id b y) z) :=
    startDerivative hi hd b z hz
  change reparam (η (xRep ρ d y)) (fderiv ℝ (coordinates E f b (f y)) z) =
    reparam (reparam (η (xRep ρ d y)) (tangentLinear E f y))
      (fderiv ℝ (coordinates E id b y) z)
  rw [hder,twice]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace S] [ChartedSpace F S] [TopologicalSpace D]

/-- Smoothness as a vertical two-form in the inverse bundle charts
(s,z) ↦ [σ(s),b⁻¹(z)]. The vertical differential in this definition
is taken before any identification with a covering-frame pullback. -/
def SmoothVertical (ρ : Γ →* G) (π : D → S) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) : Prop :=
  ∀ (U : Set S) (σ : S → D), Sheet π U σ → ∀ s ∈ U,
    ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
      ContDiffAt ℝ ∞ (fun q : F × E => verticalCoefficient ρ C η
        (σ ((chartAt F s).symm q.1)) b q.2) (chartAt F s s,z)

private lemma verticalCriterion (ρ : Γ →* G) (π : D → S)
    (C : FlatTotal D ρ Y ≃ S × Y) (η : FlatTotal D ρ Y → Bil E)
    (hi : ChartRegular E (id : Y → Y))
    (hr : ∀ d : D, ChartRegular E (fun y : Y => (C (xRep ρ d y)).2)) :
    InSheets F π (flatForm ρ C η) ↔ SmoothVertical F ρ π C η := by
  have he (σ : S → D) (s : S) (b : Y) (z : E)
      (hz : z ∈ (chartAt E b).target) :
      (fun q : F × E => verticalCoefficient ρ C η
        (σ ((chartAt F s).symm q.1)) b q.2) =ᶠ[𝓝 (chartAt F s s,z)]
      (fun q : F × E => twoChart
        (flatForm ρ C η (σ ((chartAt F s).symm q.1))) b q.2) := by
    have hp : ContinuousAt (fun q : F × E => q.2) (chartAt F s s,z) :=
      continuous_snd.continuousAt
    filter_upwards [nearOpen hp (chartAt E b).open_target hz] with q hq
    exact verticalEq ρ C η hi (σ ((chartAt F s).symm q.1)) (hr _) b q.2 hq
  constructor
  · intro h U σ hσ s hs b z hz
    exact (h U σ hσ s hs b z hz).congr_of_eventuallyEq (he σ s b z hz)
  · intro h U σ hσ s hs b z hz
    exact (h U σ hσ s hs b z hz).congr_of_eventuallyEq (he σ s b z hz).symm

end Vertical

/-- The frame tests in the proof of Li–Sheng, Lemma 5.12.

D is the universal cover. The hypotheses hi and ht specify the canonical
deck action, including simple transitivity on every fiber. The tensor η
is stored in the preferred tangent coordinates of the chosen frame of
its fiber. The hypothesis hη only concerns each individual fiber.

The conclusions give the pullback identity, its evaluation on tangent
vectors, equivalence of all four smoothness conditions, the Kähler
property in every frame, and the independent class tests of Definition
4.18. In particular the class implications require no base regularity.
-/
theorem smoothnessAndKahlerClass
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {S G Y D : Type u}
    [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) 1 S]
    [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S]
    [Group G] [TopologicalSpace G] [ChartedSpace A G]
    [LieGroup 𝓘(ℂ,A) ∞ G] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y]
    [T2Space Y] [SecondCountableTopology Y]
    [MulAction G Y] [FaithfulSMul G Y]
    (hact : HolomorphicAction A E G Y)
    (s₀ : S) (ρ : FundamentalGroup S s₀ →* G)
    [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S s₀) D]
    [ContinuousConstSMul (FundamentalGroup S s₀) D]
    (π : D → S) (hp : IsCoveringMap π) (hs : Function.Surjective π)
    (hi : ∀ (γ : FundamentalGroup S s₀) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S s₀, γ • a = b)
    (w : Y → Bil E) (hw : IsKahler w)
    (η : FlatTotal D ρ Y → Bil E)
    (hη : ∀ s : S, IsKahler (fun y : Y =>
      η ((fiberCoordinates ρ π hs hi ht Y).symm (s,y)))) :
    let C : FlatTotal D ρ Y ≃ S × Y := fiberCoordinates ρ π hs hi ht Y
    let a : D → Y → Bil E := flatForm ρ C η
    let b : PrincipalTotal D ρ → Y → Bil E := principalForm ρ C η
    (∀ (d : D) (g : G), b (pRep ρ d g) =
      pullTwo (a d) (fun y : Y => g • y)) ∧
    (∀ (d : D) (g : G) (y : Y) (v t : E),
      b (pRep ρ d g) y v t = a d (g • y)
        (tangentLinear E (fun z : Y => g • z) y v)
        (tangentLinear E (fun z : Y => g • z) y t)) ∧
    (SmoothCover F π a ↔ SmoothPrincipal F A ρ π b) ∧
    (SmoothPrincipal F A ρ π b ↔ SectionTest F A ρ π b) ∧
    (SmoothCover F π a ↔ SmoothVertical F ρ π C η) ∧
    (∀ d : D, IsKahler (a d)) ∧
    (∀ p : PrincipalTotal D ρ, IsKahler (b p)) ∧
    ((∀ d : D, a d ∈ H0 w) ↔ ∀ p : PrincipalTotal D ρ, b p ∈ H0 w) ∧
    ((∀ d : D, a d ∈ H0 w) ↔
      ∀ p : PrincipalTotal D ρ, SameRealClass (b p) w) ∧
    ((∀ d : D, SameRealClass (a d) w) ↔
      ∀ p : PrincipalTotal D ρ, SameRealClass (b p) w) := by
  let C := fiberCoordinates ρ π hs hi ht Y
  let a := flatForm ρ C η
  let b := principalForm ρ C η
  have reg (d : D) : ChartRegular E (fun y : Y => (C (xRep ρ d y)).2) :=
    actionRegular hact (ρ (deckToLift hs ht d))
  -- Lemma 5.11 identifies the principal frame ([d,g],y) with [d,gy].
  have formula (d : D) (g : G) : b (pRep ρ d g) =
      pullTwo (a d) (fun y : Y => g • y) := by
    exact frameChain (fun x : FlatTotal D ρ Y => (C x).2) η
      (xRep ρ d) (fun y : Y => g • y) (reg d) (actionRegular hact g)
  have values (d : D) (g : G) (y : Y) (v t : E) :
      b (pRep ρ d g) y v t = a d (g • y)
        (tangentLinear E (fun z : Y => g • z) y v)
        (tangentLinear E (fun z : Y => g • z) y t) :=
    congrArg (fun W : Y → Bil E => W y v t) (formula d g)
  have eunit (d : D) : b (pRep ρ d 1) = a d := by
    rw [formula,unitPull G]
  -- Joint smoothness passes to principal frames by the varying pullback.
  -- Restriction to sections and the unit sections recover all sheets.
  have cover := coverIff F π hp a
  have toP : InSheets F π a → SmoothPrincipal F A ρ π b :=
    toPrincipal F A hact (ρ := ρ) (π := π) (T := a) (W := b) formula
  have toS : SmoothPrincipal F A ρ π b → SectionTest F A ρ π b :=
    restrictSections F A
  have toC : SectionTest F A ρ π b → InSheets F π a :=
    fromSections F A (ρ := ρ) (π := π) (T := a) (W := b) eunit
  have vert := verticalCriterion F ρ π C η (identityRegular hact) reg
  -- Applying the connected-action theorem to a form in its own class
  -- proves the fiberwise Kähler assertion under every change of frame.
  have pullK (θ : Y → Bil E) (hθ : IsKahler θ) (g : G) :
      IsKahler (pullTwo θ (fun y : Y => g • y)) := by
    obtain ⟨α,hα,hid,_⟩ := preserveClass hact θ hθ (1 : G)
    rw [unitPull G] at hid
    have self : θ ∈ H0 θ := ⟨hθ,α,hα,hid⟩
    obtain ⟨_,_,_,hm,_⟩ := preserveClass hact θ hθ g
    exact (hm θ self).1
  have ka (d : D) : IsKahler (a d) := by
    let θ : Y → Bil E := fun y => η (C.symm (π d,y))
    let g := ρ (deckToLift hs ht d)
    have hθ : IsKahler θ := hη (π d)
    have hf : a d = pullTwo θ (fun y : Y => g • y) := by
      funext y
      rw [readPull]
      have hx : C.symm (π d,g • y) = xRep ρ d y :=
        C.symm_apply_apply (xRep ρ d y)
      change reparam (η (xRep ρ d y)) (tangentLinear E (fun t : Y => g • t) y) =
        reparam (η (C.symm (π d,g • y))) (tangentLinear E (fun t : Y => g • t) y)
      rw [hx]
    rw [hf]
    exact pullK θ hθ g
  have kb (p : PrincipalTotal D ρ) : IsKahler (b p) := by
    induction p using Quotient.inductionOn with
    | h z =>
      change IsKahler (b (pRep ρ z.1 z.2))
      rw [formula]
      exact pullK (a z.1) (ka z.1) z.2
  -- The class argument is independent of the smoothness equivalences.
  -- Forward preservation is exactly preserveClass. The reverse argument
  -- evaluates at the principal frame represented by (d,1).
  have frames : (∀ d : D, a d ∈ H0 w) ↔
      ∀ p : PrincipalTotal D ρ, b p ∈ H0 w := by
    constructor
    · intro hall p
      induction p using Quotient.inductionOn with
      | h z =>
        change b (pRep ρ z.1 z.2) ∈ H0 w
        rw [formula]
        obtain ⟨_,_,_,hm,_⟩ := preserveClass hact w hw z.2
        exact hm (a z.1) (hall z.1)
    · intro hall d
      have he := hall (pRep ρ d 1)
      rw [eunit] at he
      exact he
  have classTest {Z : Type u} (W : Z → Y → Bil E)
      (hk : ∀ z : Z, IsKahler (W z)) :
      (∀ z : Z, W z ∈ H0 w) ↔ ∀ z : Z, SameRealClass (W z) w := by
    constructor
    · intro h z
      exact ((memH0_iff (W z) w).mp (h z)).2
    · intro h z
      exact (memH0_iff (W z) w).mpr ⟨hk z,h z⟩
  have ca := classTest a ka
  have cb := classTest b kb
  exact ⟨formula,values,
    cover.trans ⟨toP,fun h => toC (toS h)⟩,
    ⟨toS,fun h => toP (toC h)⟩,
    cover.trans vert,ka,kb,frames,frames.trans cb,
    ca.symm.trans (frames.trans cb)⟩

end NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion

end
