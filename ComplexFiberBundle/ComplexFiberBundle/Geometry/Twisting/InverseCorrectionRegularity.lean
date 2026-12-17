import ComplexFiberBundle.Geometry.Twisting.ScaledTwistingIsomorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations

/- Li–Sheng, arXiv:2602.13838v3, Definition 6.3(2), line 2266.
   We study the inverse vertical correction in the real representation
   of the complex tangent bundles of Definition 6.2. A real coefficient
   suffices to recover the radius because the scaling factor is real. -/

namespace ComplexFiberBundle.Geometry.Twisting

open Set Filter
open scoped Topology Manifold ContDiff
open NzLean.ComplexGeometry.Lemma22
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NzLean.RelativelyKahlerFibrations.Definition41

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u

private theorem nonzeroNear {Z : Type*} [TopologicalSpace Z]
    {a : Z → ℝ} {p : Z} (ha : ContinuousAt a p) (hp : a p ≠ 0) :
    ∀ᶠ t in 𝓝 p, a t ≠ 0 := by
  have ho : IsOpen (({0} : Set ℝ)ᶜ) := isClosed_singleton.isOpen_compl
  exact ha.eventually (show ∀ᶠ z in 𝓝 (a p), z ≠ 0 from ho.mem_nhds hp)

/-- Recover the positive real factor from one nonzero coefficient.
    No regularity of the factor is assumed. -/
private theorem recoverRealFactor {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b r : P → ℝ} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (ha0 : a p ≠ 0) (hr : ∀ t, 0 < r t)
    (he : ∀ t, b t = (2 * r t)⁻¹ * a t) :
    ContDiffAt ℝ ∞ r p := by
  have h2r (t : P) : 2 * r t ≠ 0 := mul_ne_zero two_ne_zero (hr t).ne'
  have hb0 : b p ≠ 0 := by
    rw [he p]
    exact mul_ne_zero (inv_ne_zero (h2r p)) ha0
  have h2 : ContDiffAt ℝ ∞ (fun _ : P => (2 : ℝ)) p := contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (fun t => a t / (2 * b t)) p :=
    ha.div (h2.mul hb) (mul_ne_zero two_ne_zero hb0)
  have heq : r =ᶠ[𝓝 p] (fun t => a t / (2 * b t)) := by
    filter_upwards [nonzeroNear hb.continuousAt hb0] with t ht
    apply (eq_div_iff (mul_ne_zero two_ne_zero ht)).mpr
    rw [← mul_assoc, mul_comm (r t) (2 : ℝ), he t, ← mul_assoc,
      mul_inv_cancel₀ (h2r t), one_mul]
  exact hq.congr_of_eventuallyEq heq

private theorem chartCancellation (W : Type*) [TopologicalSpace W]
    {M : Type*} [TopologicalSpace M] [ChartedSpace W M] (x : M) :
    (fun t : W => chartAt W x ((chartAt W x).symm t)) =ᶠ[𝓝 (chartAt W x x)]
      (id : W → W) := by
  let c := chartAt W x
  have hp : c x ∈ c.target := c.map_source (mem_chart_source W x)
  filter_upwards [c.open_target.mem_nhds hp] with t ht
  exact c.right_inv ht

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]

private theorem inverseChartSmooth (x : X) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun z : E => (chartAt E x).symm z) (chartAt E x x) := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  rw [contMDiffAt_iff]
  refine ⟨c.continuousOn_symm.continuousAt
    (c.open_target.mem_nhds (c.map_source hx)), ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun z : E => chartAt E (c.symm (c x)) (c.symm z))
    (Set.range (id : E → E)) (c x)
  rw [c.left_inv hx]
  have hi : ContDiffAt ℝ ∞ (id : E → E) (c x) := contDiffAt_id
  exact (hi.congr_of_eventuallyEq (chartCancellation E x)).contDiffWithinAt

private theorem scalarSmoothOfChart (x : X) (a : X → ℝ)
    (h : ContDiffAt ℝ ∞ (fun z : E => a ((chartAt E x).symm z))
      (chartAt E x x)) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ a x := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hc : ContinuousAt (fun y : X => c y) x :=
    c.continuousOn.continuousAt (c.open_source.mem_nhds hx)
  have hh : ContinuousAt (fun y : X => a (c.symm (c y))) x :=
    h.continuousAt.comp hc
  have he : (fun y : X => a (c.symm (c y))) =ᶠ[𝓝 x] a := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg a (c.left_inv hy)
  rw [contMDiffAt_iff]
  have ha : Tendsto a (𝓝 x) (𝓝 (a (c.symm (c x)))) :=
    (tendsto_congr' he).mp hh
  rw [c.left_inv hx] at ha
  refine ⟨ha, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun z : E => a (c.symm z))
    (Set.range (id : E → E)) (c x)
  exact h.contDiffWithinAt

/-- A vector with components v in the fixed base chart at s₀, expressed
    in the model of the tangent space at s. This is the differential
    of the change of base coordinates. -/
noncomputable def tangentInBaseFrame (s₀ s : S) (v : F) : F :=
  fderiv ℝ (fun t : F => chartAt F s ((chartAt F s₀).symm t))
    (chartAt F s₀ s) v

private theorem tangentInBaseFrame_self (s : S) (v : F) :
    tangentInBaseFrame s s v = v := by
  have hi : HasFDerivAt (id : F → F) (ContinuousLinearMap.id ℝ F)
      (chartAt F s s) := (ContinuousLinearMap.id ℝ F).hasFDerivAt
  have hd := hi.congr_of_eventuallyEq (chartCancellation F s)
  exact congrArg (fun L : F →L[ℝ] F => L v) hd.fderiv

variable {q : SmoothFamily E F V X S Y}
variable {hproj : IsSmoothBundleProjection
  (E := E) (B := F) (V := V) (Y := Y) q.f}

/-- Kähler compatibility for the common real vertical bundle.
    The relative form g(J·,·) has smooth representatives in total-space
    charts as in Definition 4.1. Its pullbacks by parametrizations into
    individual fibers satisfy the cyclic closedness equation of
    Definition 4.2. Hermitian invariance and positivity of g give the
    required positive real (1,1)-form. -/
def FiberwiseKahlerFor
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (A : FiberwiseComplexStructure q) : Prop :=
  (∀ (x : X) (v w : vertical E F q.f x),
    g.g x (A.J x v) (A.J x w) = g.g x v w) ∧
  ∀ x : X, ∃ (U : Set X) (K : E → (E →L[ℝ] E →L[ℝ] ℝ)),
    IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E x).source ∧
    ContDiffOn ℝ ∞ K ((chartAt E x) '' U) ∧
    (∀ y ∈ U, ∀ v w : vertical E F q.f y,
      let d := realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => chartAt E x t) y
      K (chartAt E x y) (d v.val) (d w.val) = g.g y (A.J y v) w) ∧
    ∀ (s : S) (O : Set V) (φ : V → X), IsOpen O →
      ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ φ O →
      (∀ t ∈ O, φ t ∈ U ∧ q.f (φ t) = s) →
      let z : V → E := fun t => chartAt E x (φ t)
      let pulledForm : V → V → V → ℝ := fun a b t =>
        K (z t) (fderiv ℝ z t a) (fderiv ℝ z t b)
      ∀ t ∈ O, ∀ a b c : V,
        fderiv ℝ (pulledForm b c) t a + fderiv ℝ (pulledForm c a) t b +
          fderiv ℝ (pulledForm a b) t c = 0

/-- A fiberwise complex-linear map from f^*TS to the vertical bundle.
    The tangent space at f(x) is represented by its model F, with the
    coordinate changes specified by tangentInBaseFrame. -/
structure PullbackVerticalHom (A : FiberwiseComplexStructure q) where
  toReal : ∀ x : X, F →L[ℝ] (vertical E F q.f x)
  map_complex : ∀ (x : X) (z : ℂ) (v : F),
    toReal x (z • v) = z.re • toReal x v + z.im • A.J x (toReal x v)

section Hom

variable {A B : FiberwiseComplexStructure q}

noncomputable def PullbackVerticalHom.twist (D : PullbackVerticalHom A)
    (β : RelativeTwistingMap A B) : PullbackVerticalHom B where
  toReal := fun x => (β.toReal x).toContinuousLinearMap.comp (D.toReal x)
  map_complex := by
    intro x z v
    change β.toReal x (D.toReal x (z • v)) =
      z.re • β.toReal x (D.toReal x v) +
        z.im • B.J x (β.toReal x (D.toReal x v))
    rw [D.map_complex x z v, map_add, map_smul, map_smul, β.intertwines x]

noncomputable def PullbackVerticalHom.rescale (D : PullbackVerticalHom A)
    (a : X → ℝ) : PullbackVerticalHom A where
  toReal := fun x => a x • D.toReal x
  map_complex := by
    intro x z v
    change a x • D.toReal x (z • v) =
      z.re • (a x • D.toReal x v) + z.im • A.J x (a x • D.toReal x v)
    rw [D.map_complex x z v, smul_add, map_smul (A.J x),
      smul_comm (a x) z.re (D.toReal x v),
      smul_comm (a x) z.im (A.J x (D.toReal x v))]

/-- Read the output in the total-space chart centered at x, using
    the fixed base-chart components v for the input. -/
noncomputable def PullbackVerticalHom.column (D : PullbackVerticalHom A)
    (x : X) (v : F) (y : X) : E :=
  realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => chartAt E x t) y
    (D.toReal y (tangentInBaseFrame (q.f x) (q.f y) v)).val

/-- The smooth-parametrization criterion of SmoothVerticalMapOn with
    source the pullback tangent bundle. Both the point and the input
    components may vary smoothly along the parametrization. -/
def PullbackVerticalHom.SmoothOn (D : PullbackVerticalHom A) (U : Set X) : Prop :=
  ∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (f : P → X) (w : P → F) (p : P),
    f p ∈ U →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p →
    ContDiffAt ℝ ∞ w p →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
      (fun t => D.column (f p) (w t) (f t)) p

private theorem rescaleColumn (D : PullbackVerticalHom A) (a : X → ℝ)
    (x : X) (v : F) (y : X) :
    (D.rescale a).column x v y = a y • D.column x v y := by
  let d := realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => chartAt E x t) y
  let w := D.toReal y (tangentInBaseFrame (q.f x) (q.f y) v)
  change d (a y • w.val) = a y • d w.val
  exact map_smul d (a y) w.val

private theorem smoothEntry (D : PullbackVerticalHom A) {U : Set X}
    (hD : D.SmoothOn U) {x : X} (hx : x ∈ U) (v : F) (L : E →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun z : E => L (D.column x v ((chartAt E x).symm z)))
      (chartAt E x x) := by
  let f : E → X := fun z => (chartAt E x).symm z
  let p := chartAt E x x
  have he : f p = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hp : f p ∈ U := by
    rw [he]
    exact hx
  have hc : ContDiffAt ℝ ∞ (fun t : E => D.column (f p) v (f t)) p :=
    contMDiffAt_iff_contDiffAt.mp
      (hD E f (fun _ : E => v) p hp (inverseChartSmooth (E := E) x)
        contDiffAt_const)
  rw [he] at hc
  have hL : ContDiff ℝ ∞ L := L.contDiff
  exact hL.contDiffAt.comp p hc

variable {g : FiberwiseRiemannianMetric
  (E := E) (B := F) (V := V) (Y := Y) q.f hproj}

/-- The metric supplies a detecting real covector. For w ≠ 0 the
    relative Kähler form evaluates on (-Jw,w) to g(w,w) > 0.
    Freezing this covector at x gives a fixed linear coordinate on E. -/
private theorem detectingEntry (hK : FiberwiseKahlerFor g A)
    (D : PullbackVerticalHom B) {x : X} (hx : D.toReal x ≠ 0) :
    ∃ (v : F) (L : E →L[ℝ] ℝ), L (D.column x v x) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : F, D.toReal x v ≠ 0 := by
    by_contra h
    apply hx
    apply ContinuousLinearMap.ext
    intro v
    change D.toReal x v = 0
    by_contra hn
    exact h ⟨v, hn⟩
  obtain ⟨U, K, _, hxU, _, _, hform, _⟩ := hK.2 x
  let w := D.toReal x v
  let w' := -(A.J x w)
  let d := realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => chartAt E x t) x
  let L : E →L[ℝ] ℝ := K (chartAt E x x) (d w'.val)
  have hJw : A.J x w' = w := by
    change A.J x (-(A.J x w)) = w
    rw [map_neg, A.square x w, neg_neg]
  have hL : L (d w.val) = g.g x (A.J x w') w := hform x hxU w' w
  rw [hJw] at hL
  refine ⟨v, L, ?_⟩
  unfold PullbackVerticalHom.column
  rw [tangentInBaseFrame_self]
  change L (d w.val) ≠ 0
  rw [hL]
  exact (g.positive x w hv).ne'

private theorem homNonzeroNear (hK : FiberwiseKahlerFor g A)
    (D : PullbackVerticalHom B) (hD : D.SmoothOn Set.univ)
    {x : X} (hx : D.toReal x ≠ 0) :
    {y : X | D.toReal y ≠ 0} ∈ 𝓝 x := by
  obtain ⟨v, L, hv⟩ := detectingEntry hK D hx
  let a : X → ℝ := fun y => L (D.column x v y)
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ a x :=
    scalarSmoothOfChart (E := E) x a (smoothEntry D hD (Set.mem_univ x) v L)
  have hn : ∀ᶠ y in 𝓝 x, a y ≠ 0 := nonzeroNear ha.continuousAt hv
  change ∀ᶠ y in 𝓝 x, D.toReal y ≠ 0
  filter_upwards [hn] with y hy
  intro hy0
  apply hy
  change L (D.column x v y) = 0
  unfold PullbackVerticalHom.column
  rw [hy0]
  change L (realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => chartAt E x t) y 0) = 0
  rw [map_zero, map_zero]

private theorem recoverAt (hK : FiberwiseKahlerFor g A)
    (D : PullbackVerticalHom B) (hD : D.SmoothOn Set.univ)
    {r : X → ℝ} (hr : ∀ y, 0 < r y) {U : Set X}
    (hH : (D.rescale (fun y => (2 * r y)⁻¹)).SmoothOn U)
    {x : X} (hx : x ∈ U) (hDx : D.toReal x ≠ 0) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r x := by
  obtain ⟨v, L, hv⟩ := detectingEntry hK D hDx
  let H := D.rescale (fun y => (2 * r y)⁻¹)
  let f : E → X := fun z => (chartAt E x).symm z
  let p := chartAt E x x
  let a : E → ℝ := fun t => L (D.column x v (f t))
  let b : E → ℝ := fun t => L (H.column x v (f t))
  have ha : ContDiffAt ℝ ∞ a p := smoothEntry D hD (Set.mem_univ x) v L
  have hb : ContDiffAt ℝ ∞ b p := smoothEntry H hH hx v L
  have hp : f p = x := (chartAt E x).left_inv (mem_chart_source E x)
  have ha0 : a p ≠ 0 := by
    change L (D.column x v (f p)) ≠ 0
    rw [hp]
    exact hv
  have he : ∀ t : E, b t = (2 * r (f t))⁻¹ * a t := by
    intro t
    change L ((D.rescale (fun y => (2 * r y)⁻¹)).column x v (f t)) =
      (2 * r (f t))⁻¹ * L (D.column x v (f t))
    rw [rescaleColumn, map_smul, smul_eq_mul]
  exact scalarSmoothOfChart (E := E) x r
    (recoverRealFactor (r := fun t => r (f t)) ha hb ha0 (fun t => hr (f t)) he)

end Hom

/-- Local smoothness criterion for the inverse correction of Definition
    6.3(2). At every nonzero fiber of D, the family (2r)⁻¹ β ∘ D is
    smooth on a neighborhood exactly when the metric operator norm r
    is smooth on a neighborhood. -/
theorem inverseCorrectionRegularity [FiniteDimensional ℝ V]
    {A B : FiberwiseComplexStructure q}
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (hK : FiberwiseKahlerFor g A)
    (hJ : ∀ x : X, A.J x - B.J x ≠ 0)
    (β : RelativeTwistingMap A B)
    (D : PullbackVerticalHom A) (hD : D.SmoothOn Set.univ)
    (x : X) (hx : D.toReal x ≠ 0) :
    let r := twistingRadius g A B
    let H := (D.twist β).rescale (fun y => (2 * r y)⁻¹)
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ H.SmoothOn U) ↔
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r U) := by
  let r : X → ℝ := twistingRadius g A B
  let T := D.twist β
  let H := T.rescale (fun y => (2 * r y)⁻¹)
  change (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ H.SmoothOn U) ↔
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r U)
  have hscaled := scaledTwistingIsomorphism g hJ β
  have hpos : ∀ y : X, 0 < r y := hscaled.2.1
  constructor
  · rintro ⟨U, hU, hxU, hH⟩
    have hT : T.SmoothOn Set.univ := by
      intro P _ _ f w p hp hf hw
      let v : ∀ t : P, vertical E F q.f (f t) := fun t =>
        D.toReal (f t) (tangentInBaseFrame (q.f (f p)) (q.f (f t)) (w t))
      exact β.smooth P f v p hf (hD P f w p hp hf hw)
    have hTx : T.toReal x ≠ 0 := by
      intro hzero
      apply hx
      apply ContinuousLinearMap.ext
      intro v
      change D.toReal x v = 0
      apply (β.toReal x).injective
      rw [map_zero]
      exact congrArg (fun L : F →L[ℝ] (vertical E F q.f x) => L v) hzero
    obtain ⟨W, hsub, hW, hxW⟩ :=
      mem_nhds_iff.mp (homNonzeroNear hK T hT hTx)
    refine ⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, ?_⟩
    intro y hy
    have hTy : T.toReal y ≠ 0 := hsub hy.2
    exact (recoverAt hK T hT hpos hH (x := y) hy.1 hTy).contMDiffWithinAt
  · rintro ⟨U, hU, hxU, hr⟩
    refine ⟨U, hU, hxU, ?_⟩
    have hs : SmoothVerticalMapOn q U
        (fun y v => (2 * r y)⁻¹ • β.toReal y v) :=
      (hscaled.2.2.2 U hU hr).2
    intro P _ _ f w p hp hf hw
    let v : ∀ t : P, vertical E F q.f (f t) := fun t =>
      D.toReal (f t) (tangentInBaseFrame (q.f (f p)) (q.f (f t)) (w t))
    exact hs P f v p hp hf (hD P f w p (Set.mem_univ (f p)) hf hw)

end ComplexFiberBundle.Geometry.Twisting