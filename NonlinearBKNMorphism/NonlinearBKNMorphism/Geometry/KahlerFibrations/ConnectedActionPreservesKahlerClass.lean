import NonlinearBKNMorphism.Geometry.Coverings.SmoothHomotopyPrimitive
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.12,
implication (2) ⇒ (1), source line 1945.

We prove the class-preservation step used for changes of fiber frame.
Forms use the preferred tangent coordinates of SmoothHomotopyPrimitive.
The definition of H0 uses a global smooth real one-form primitive.
Holomorphicity is expressed by the smooth Cauchy–Riemann criterion in
both blocks of the product charts.

The open-and-closed argument propagates primitives along finite chains
of straight coordinate segments, using a chart at each endpoint.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive

namespace NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass

section Forms

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

/-- Coordinate expression between two specified charts. -/
def coordinates (f : Y → Y) (a b : Y) (z : E) : E :=
  chartAt E b (f ((chartAt E a).symm z))

/-- The real differential in the preferred tangent coordinates. -/
def tangentLinear (f : Y → Y) (y : Y) : E →L[ℝ] E :=
  fderiv ℝ (coordinates E f y (f y)) (chartAt E y y)

private def ChartSmooth (f : Y → Y) : Prop :=
  Continuous f ∧ ∀ (a b : Y) (x : E),
    x ∈ (chartAt E a).target →
    f ((chartAt E a).symm x) ∈ (chartAt E b).source →
    ContDiffAt ℝ ∞ (coordinates E f a b) x

variable {E}

/-- Pullback of a real covector field. -/
def pullOne (α : Y → E →L[ℝ] ℝ) (f : Y → Y) (y : Y) : E →L[ℝ] ℝ :=
  (α (f y)).comp (tangentLinear E f y)

/-- A smooth closed real two-form of type (1,1), positive on complex lines. -/
def IsKahler [NormedSpace ℂ E] (w0 : Y → Bil E) : Prop :=
  SmoothClosed w0 ∧
  (∀ (y : Y) (u v : E), w0 y (Complex.I • u) (Complex.I • v) = w0 y u v) ∧
  ∀ (y : Y) (v : E), v ≠ 0 → 0 < w0 y v (Complex.I • v)

/-- The Kähler representatives of the real de Rham class of the reference form. -/
def H0 [NormedSpace ℂ E] (w0 : Y → Bil E) : Set (Y → Bil E) :=
  {η | IsKahler η ∧ ∃ α : Y → E →L[ℝ] ℝ,
    SmoothOne α ∧ η - w0 = exteriorOne α}

private lemma addOne {α β : Y → E →L[ℝ] ℝ}
    (ha : SmoothOne α) (hb : SmoothOne β) :
    SmoothOne (α + β) ∧ exteriorOne (α + β) = exteriorOne α + exteriorOne β := by
  have hchart (a : Y) : oneChart (α + β) a =
      fun z => oneChart α a z + oneChart β a z := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rfl
  constructor
  · intro a z hz
    rw [hchart]
    exact (ha a z hz).add (hb a z hz)
  · funext y
    let p := chartAt E y y
    have hp : p ∈ (chartAt E y).target :=
      (chartAt E y).map_source (mem_chart_source E y)
    let D := fderiv ℝ (oneChart α y) p
    let L := fderiv ℝ (oneChart β y) p
    have hd : fderiv ℝ (oneChart (α + β) y) p = D + L := by
      rw [hchart]
      exact (((ha y p hp).differentiableAt (by simp)).hasFDerivAt.add
        ((hb y p hp).differentiableAt (by simp)).hasFDerivAt).fderiv
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (oneChart (α + β) y) p u v -
      fderiv ℝ (oneChart (α + β) y) p v u =
      (D u v - D v u) + (L u v - L v u)
    rw [hd]
    change D u v + L u v - (D v u + L v u) = _
    abel

private lemma negOne {α : Y → E →L[ℝ] ℝ} (ha : SmoothOne α) :
    SmoothOne (-α) ∧ exteriorOne (-α) = -exteriorOne α := by
  have hchart (a : Y) : oneChart (-α) a = fun z => -(oneChart α a z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rfl
  constructor
  · intro a z hz
    rw [hchart]
    exact (ha a z hz).neg
  · funext y
    let p := chartAt E y y
    have hp : p ∈ (chartAt E y).target :=
      (chartAt E y).map_source (mem_chart_source E y)
    let D := fderiv ℝ (oneChart α y) p
    have hd : fderiv ℝ (oneChart (-α) y) p = -D := by
      rw [hchart]
      exact ((ha y p hp).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (oneChart (-α) y) p u v -
      fderiv ℝ (oneChart (-α) y) p v u = -(D u v - D v u)
    rw [hd]
    change -(D u v) - -(D v u) = _
    abel

private lemma pullSub (θ η : Y → Bil E) (f : Y → Y) :
    pullTwo (θ - η) f = pullTwo θ f - pullTwo η f := by
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

private lemma pullId (θ : Y → Bil E) : pullTwo θ (id : Y → Y) = θ := by
  funext y
  have hp := (chartAt E y).map_source (mem_chart_source E y)
  have he : coordinates E (id : Y → Y) y y =ᶠ[𝓝 (chartAt E y y)] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp] with z hz
    exact (chartAt E y).right_inv hz
  have hd : tangentLinear E (id : Y → Y) y = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change θ y (tangentLinear E (id : Y → Y) y u)
    (tangentLinear E (id : Y → Y) y v) = θ y u v
  exact congrArg (fun L : E →L[ℝ] E => θ y (L u) (L v)) hd

/-- Postcomposition by a fixed continuous linear map preserves smoothness.
The two normed spaces are explicit so this also applies to spaces of operators. -/
private lemma smoothLinearAfter {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : E → U} {x : E} (hq : ContDiffAt ℝ ∞ q x)
    (T : U →L[ℝ] W) : ContDiffAt ℝ ∞ (fun z => T (q z)) x := by
  have hT : ContDiff ℝ ∞ (fun u : U => T u) := T.contDiff
  exact hT.contDiffAt.comp x hq

/- The coordinate product rule applies to covectors and to one slot
of a bilinear form. -/
private lemma slotRule {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : E → E →L[ℝ] W} {g : E → E} {p : E}
    (ha : ContDiffAt ℝ ∞ a (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => (a (g z)).comp (fderiv ℝ g z)) p ∧
    ∀ u v : E,
      fderiv ℝ (fun z => (a (g z)).comp (fderiv ℝ g z)) p u v =
        fderiv ℝ a (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) +
        a (g p) (fderiv ℝ (fderiv ℝ g) p u v) := by
  let L := fderiv ℝ g
  let B : E → E →L[ℝ] W := fun z => (a (g z)).comp (L z)
  have hL : ContDiffAt ℝ ∞ L p := hg.fderiv_right (by simp)
  have hB : ContDiffAt ℝ ∞ B p := (ha.comp p hg).clm_comp hL
  refine ⟨hB, ?_⟩
  intro u v
  have dB := (hB.differentiableAt (by simp)).hasFDerivAt
  have dA := (ha.differentiableAt (by simp)).hasFDerivAt.comp p
    (hg.differentiableAt (by simp)).hasFDerivAt
  have dV := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p
    (hL.differentiableAt (by simp)).hasFDerivAt
  have he := ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp p dB).unique
    (dA.clm_apply dV)
  simpa [B, L, add_comm] using DFunLike.congr_fun he u

/-- Differentiate the second slot by first evaluating the two-form
on fixed vectors and then applying the product rule. -/
private lemma lastSlotRule {P B : E → Bil E} {L : E → E →L[ℝ] E}
    {p : E} (hP : ContDiffAt ℝ ∞ P p) (hB : ContDiffAt ℝ ∞ B p)
    (hL : ContDiffAt ℝ ∞ L p)
    (hval : ∀ z v w : E, P z v w = B z v (L z w))
    (u v w : E) :
    fderiv ℝ P p u v w =
      fderiv ℝ B p u v (L p w) + B p v (fderiv ℝ L p u w) := by
  have dPv := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp p
    (hP.differentiableAt (by simp)).hasFDerivAt
  have dPvw := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p dPv
  have heval : fderiv ℝ (fun z => P z v w) p u = fderiv ℝ P p u v w :=
    congrArg (fun D : E →L[ℝ] ℝ => D u) dPvw.fderiv
  have dB := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp p
    (hB.differentiableAt (by simp)).hasFDerivAt
  have dL := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p
    (hL.differentiableAt (by simp)).hasFDerivAt
  have hprod : fderiv ℝ (fun z => B z v (L z w)) p u =
      B p v (fderiv ℝ L p u w) + fderiv ℝ B p u v (L p w) :=
    congrArg (fun D : E →L[ℝ] ℝ => D u) (dB.clm_apply dL).fderiv
  have heq : (fun z => P z v w) = (fun z => B z v (L z w)) :=
    funext (fun z => hval z v w)
  rw [← heval, heq, hprod, add_comm]

/-- The Hessian contributions cancel in the alternating derivative. -/
private lemma closedPullOnModel {θ : E → Bil E} {g : E → E} {p : E}
    (hθ : ContDiffAt ℝ ∞ θ (g p)) (hg : ContDiffAt ℝ ∞ g p)
    (halt : ∀ v w : E, θ (g p) v w = -(θ (g p) w v))
    (hd : closedAt θ (g p)) :
    ContDiffAt ℝ ∞ (pullTwo θ g) p ∧ closedAt (pullTwo θ g) p := by
  let L := fderiv ℝ g
  let B : E → Bil E := fun z => (θ (g z)).comp (L z)
  have hL : ContDiffAt ℝ ∞ L p := hg.fderiv_right (by simp)
  have H := slotRule (W := E →L[ℝ] ℝ) hθ hg
  have hB : ContDiffAt ℝ ∞ B p := H.1
  have hC : ContDiffAt ℝ ∞
      (fun z => (ContinuousLinearMap.compL ℝ E E ℝ).flip (L z)) p :=
    smoothLinearAfter (U := E →L[ℝ] E)
      (W := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) hL
      (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hP : ContDiffAt ℝ ∞ (pullTwo θ g) p := hC.clm_comp hB
  have formula (u v w : E) :
      fderiv ℝ (pullTwo θ g) p u v w =
        fderiv ℝ θ (g p) (L p u) (L p v) (L p w) +
        θ (g p) (fderiv ℝ L p u v) (L p w) +
        θ (g p) (L p v) (fderiv ℝ L p u w) := by
    have hstep := lastSlotRule hP hB hL (fun _ _ _ => rfl) u v w
    have hfirst : fderiv ℝ B p u v =
        fderiv ℝ θ (g p) (L p u) (L p v) +
        θ (g p) (fderiv ℝ L p u v) := H.2 u v
    rw [hstep, hfirst] <;> rfl
  have hsym (u v : E) : fderiv ℝ L p u v = fderiv ℝ L p v u :=
    hg.isSymmSndFDerivAt (by simp) u v
  refine ⟨hP, ?_⟩
  intro u v w
  rw [formula u v w, formula v u w, formula w u v,
    hd (L p u) (L p v) (L p w), hsym u v, hsym u w, hsym v w,
    halt (L p v) (fderiv ℝ L p w u)]
  abel

private lemma nearTarget {f : Y → Y} (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    ∀ᶠ z in 𝓝 x, f ((chartAt E a).symm z) ∈ (chartAt E b).source := by
  have h : ContinuousAt (fun z => f ((chartAt E a).symm z)) x :=
    hf.1.continuousAt.comp ((chartAt E a).symm.continuousAt hx)
  exact h ((chartAt E b).open_source.mem_nhds hb)

private lemma centerSmooth {f : Y → Y} (hf : ChartSmooth E f) (y : Y) :
    ContDiffAt ℝ ∞ (coordinates E f y (f y)) (chartAt E y y) := by
  apply hf.2 y (f y) _ ((chartAt E y).map_source (mem_chart_source E y))
  rw [(chartAt E y).left_inv (mem_chart_source E y)]
  exact mem_chart_source E _

/-- The chain rule square for passage from fixed charts to the preferred
charts at the point and its image. -/
private lemma frameSquare {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) (v : E) :
    tangentLinear E f ((chartAt E a).symm x)
      (fderiv ℝ (coordinates E (id : Y → Y) a ((chartAt E a).symm x)) x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b
      ((chartAt E b).symm (coordinates E f a b x)))
      (coordinates E f a b x) (fderiv ℝ (coordinates E f a b) x v) := by
  let y := (chartAt E a).symm x
  let r := coordinates E (id : Y → Y) a y
  let s := coordinates E (id : Y → Y) b (f y)
  let g := coordinates E f a b
  let k := coordinates E f y (f y)
  have hr : DifferentiableAt ℝ r x :=
    (hi.2 a y x hx (mem_chart_source E y)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g x :=
    (hf.2 a b x hx hb).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (r x) :=
    (centerSmooth hf y).differentiableAt (by simp)
  have hy : (chartAt E b).symm (g x) = f y := (chartAt E b).left_inv hb
  have hsrc : (chartAt E b).symm (g x) ∈ (chartAt E (f y)).source := by
    rw [hy]
    exact mem_chart_source E _
  have hs : DifferentiableAt ℝ s (g x) :=
    (hi.2 b (f y) (g x) ((chartAt E b).map_source hb) hsrc).differentiableAt
      (by simp)
  have he : k ∘ r =ᶠ[𝓝 x] s ∘ g := by
    filter_upwards [nearTarget hi a y x hx (mem_chart_source E y),
      nearTarget hf a b x hx hb] with z hz hz'
    change (chartAt E a).symm z ∈ (chartAt E y).source at hz
    change chartAt E (f y)
        (f ((chartAt E y).symm (chartAt E y ((chartAt E a).symm z)))) =
      chartAt E (f y)
        ((chartAt E b).symm (chartAt E b (f ((chartAt E a).symm z))))
    rw [(chartAt E y).left_inv hz, (chartAt E b).left_inv hz']
  have hd := (hk.hasFDerivAt.comp x hr.hasFDerivAt).fderiv.symm.trans
    (he.fderiv_eq.trans (hs.hasFDerivAt.comp x hg.hasFDerivAt).fderiv)
  change fderiv ℝ k (r x) (fderiv ℝ r x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b ((chartAt E b).symm (g x)))
      (g x) (fderiv ℝ g x v)
  rw [hy]
  exact DFunLike.congr_fun hd v

private lemma oneInCharts {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (α : Y → E →L[ℝ] ℝ) (a b : Y) (x : E)
    (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    oneChart (pullOne α f) a =ᶠ[𝓝 x]
      pullOne (oneChart α b) (coordinates E f a b) := by
  filter_upwards [(chartAt E a).open_target.mem_nhds hx,
    nearTarget hf a b x hx hb] with z hz hy
  apply ContinuousLinearMap.ext
  intro v
  have hpoint : f ((chartAt E a).symm z) =
      (chartAt E b).symm (coordinates E f a b z) :=
    ((chartAt E b).left_inv hy).symm
  exact congrArg₂ (fun (p : Y) (w : E) => α p w) hpoint
    (frameSquare hi hf a b z hz hy v)

private lemma twoInCharts {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (θ : Y → Bil E) (a b : Y) (x : E)
    (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    twoChart (pullTwo θ f) a =ᶠ[𝓝 x]
      pullTwo (twoChart θ b) (coordinates E f a b) := by
  filter_upwards [(chartAt E a).open_target.mem_nhds hx,
    nearTarget hf a b x hx hb] with z hz hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hpoint : f ((chartAt E a).symm z) =
      (chartAt E b).symm (coordinates E f a b z) :=
    ((chartAt E b).left_inv hy).symm
  have hu := congrArg₂ (fun (p : Y) (w : E) => θ p w) hpoint
    (frameSquare hi hf a b z hz hy u)
  have hv := frameSquare hi hf a b z hz hy v
  have hval := congrArg₂ (fun (l : E →L[ℝ] ℝ) (w : E) => l w) hu hv
  exact hval

private lemma pullClosed {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    {θ : Y → Bil E} (hθ : SmoothClosed θ) : SmoothClosed (pullTwo θ f) := by
  constructor
  · intro y u v
    exact hθ.1 (f y) (tangentLinear E f y u) (tangentLinear E f y v)
  intro a x hx
  let b := f ((chartAt E a).symm x)
  let g := coordinates E f a b
  have hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source :=
    mem_chart_source E b
  have hg : ContDiffAt ℝ ∞ g x := hf.2 a b x hx hb
  obtain ⟨ha, hd⟩ := hθ.2 b (g x) ((chartAt E b).map_source hb)
  have halt (u v : E) : twoChart θ b (g x) u v = -(twoChart θ b (g x) v u) := by
    let y := (chartAt E b).symm (g x)
    let T := fderiv ℝ (coordinates E (id : Y → Y) b y) (g x)
    exact hθ.1 y (T u) (T v)
  have H := closedPullOnModel ha hg halt hd
  have he := twoInCharts hi hf θ a b x hx hb
  refine ⟨H.1.congr_of_eventuallyEq he, ?_⟩
  unfold closedAt
  rw [he.fderiv_eq]
  exact H.2

/-- Naturality of the exterior derivative of a global smooth one-form. -/
private lemma pullOneLaw {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    {α : Y → E →L[ℝ] ℝ} (hα : SmoothOne α) :
    SmoothOne (pullOne α f) ∧ exteriorOne (pullOne α f) = pullTwo (exteriorOne α) f := by
  constructor
  · intro a x hx
    let b := f ((chartAt E a).symm x)
    let g := coordinates E f a b
    have hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source :=
      mem_chart_source E b
    have hg : ContDiffAt ℝ ∞ g x := hf.2 a b x hx hb
    have ha := hα b (g x) ((chartAt E b).map_source hb)
    have hs : ContDiffAt ℝ ∞ (pullOne (oneChart α b) g) x := (slotRule ha hg).1
    exact hs.congr_of_eventuallyEq (oneInCharts hi hf α a b x hx hb)
  · funext y
    let p := chartAt E y y
    let g := coordinates E f y (f y)
    have hp : p ∈ (chartAt E y).target :=
      (chartAt E y).map_source (mem_chart_source E y)
    have hy : (chartAt E y).symm p = y :=
      (chartAt E y).left_inv (mem_chart_source E y)
    have hb : f ((chartAt E y).symm p) ∈ (chartAt E (f y)).source := by
      rw [hy]
      exact mem_chart_source E _
    have hg : ContDiffAt ℝ ∞ g p := centerSmooth hf y
    have hgp : g p = chartAt E (f y) (f y) := by
      change chartAt E (f y) (f ((chartAt E y).symm p)) = _
      rw [hy]
    have ha := hα (f y) (g p) ((chartAt E (f y)).map_source hb)
    have he := oneInCharts hi hf α y (f y) p hp hb
    have d (u v : E) : fderiv ℝ (oneChart (pullOne α f) y) p u v =
        fderiv ℝ (oneChart α (f y)) (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) +
        oneChart α (f y) (g p) (fderiv ℝ (fderiv ℝ g) p u v) := by
      rw [he.fderiv_eq]
      exact (slotRule ha hg).2 u v
    have hs (u v : E) : fderiv ℝ (fderiv ℝ g) p u v =
        fderiv ℝ (fderiv ℝ g) p v u := hg.isSymmSndFDerivAt (by simp) u v
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (oneChart (pullOne α f) y) p u v -
        fderiv ℝ (oneChart (pullOne α f) y) p v u =
      fderiv ℝ (oneChart α (f y)) (chartAt E (f y) (f y))
        (fderiv ℝ g p u) (fderiv ℝ g p v) -
      fderiv ℝ (oneChart α (f y)) (chartAt E (f y) (f y))
        (fderiv ℝ g p v) (fderiv ℝ g p u)
    rw [d u v, d v u, hgp, hs u v]
    abel

private lemma tangentInjective {f k : Y → Y}
    (hf : ChartSmooth E f) (hk : ChartSmooth E k)
    (hleft : ∀ y, k (f y) = y) (y : Y) :
    Function.Injective (tangentLinear E f y) := by
  let p := chartAt E y y
  let g := coordinates E f y (f y)
  let j := coordinates E k (f y) y
  have hp : p ∈ (chartAt E y).target :=
    (chartAt E y).map_source (mem_chart_source E y)
  have hy : (chartAt E y).symm p = y :=
    (chartAt E y).left_inv (mem_chart_source E y)
  have hb : f ((chartAt E y).symm p) ∈ (chartAt E (f y)).source := by
    rw [hy]
    exact mem_chart_source E _
  have hgp : g p = chartAt E (f y) (f y) := by
    change chartAt E (f y) (f ((chartAt E y).symm p)) = _
    rw [hy]
  have dg : DifferentiableAt ℝ g p :=
    (centerSmooth hf y).differentiableAt (by simp)
  have dj : DifferentiableAt ℝ j (g p) := by
    have h := centerSmooth hk (f y)
    rw [hleft y] at h
    rw [hgp]
    exact h.differentiableAt (by simp)
  have he : j ∘ g =ᶠ[𝓝 p] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp,
      nearTarget hf y (f y) p hp hb] with z hz hfy
    change chartAt E y (k ((chartAt E (f y)).symm
      (chartAt E (f y) (f ((chartAt E y).symm z))))) = z
    rw [(chartAt E (f y)).left_inv hfy, hleft, (chartAt E y).right_inv hz]
  have hd : (fderiv ℝ j (g p)).comp (tangentLinear E f y) =
      ContinuousLinearMap.id ℝ E :=
    (dj.hasFDerivAt.comp p dg.hasFDerivAt).fderiv.symm.trans
      (he.fderiv_eq.trans (hasFDerivAt_id _).fderiv)
  have hl : Function.LeftInverse (fderiv ℝ j (g p)) (tangentLinear E f y) :=
    fun v => DFunLike.congr_fun hd v
  exact hl.injective

end Forms

section Actions

variable (A : Type*) (E : Type*) (G : Type*) (Y : Type*)
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

/-- The differential definition of a holomorphic action. In each product
chart the joint map is real smooth and each of its two partial real
differentials commutes with multiplication by i. -/
def HolomorphicAction : Prop :=
  Continuous (fun q : G × Y => q.1 • q.2) ∧
  ∀ (a : G) (b c : Y) (u : A) (z : E),
    u ∈ (chartAt A a).target → z ∈ (chartAt E b).target →
    (chartAt A a).symm u • (chartAt E b).symm z ∈ (chartAt E c).source →
    let Φ := fun s : A => coordinates E
      (fun y : Y => (chartAt A a).symm s • y) b c
    ContDiffAt ℝ ∞ (fun q : A × E => Φ q.1 q.2) (u,z) ∧
    (∀ v : A, fderiv ℝ (fun s => Φ s z) u (Complex.I • v) =
      Complex.I • fderiv ℝ (fun s => Φ s z) u v) ∧
    ∀ w : E, fderiv ℝ (Φ u) z (Complex.I • w) =
      Complex.I • fderiv ℝ (Φ u) z w

variable {A E G Y}

private lemma actionSlice (h : HolomorphicAction A E G Y) (g : G) :
    ChartSmooth E (fun y : Y => g • y) ∧
    ∀ (y : Y) (v : E),
      tangentLinear E (fun y : Y => g • y) y (Complex.I • v) =
        Complex.I • tangentLinear E (fun y : Y => g • y) y v := by
  have hinv := (chartAt A g).left_inv (mem_chart_source A g)
  have hslice (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
      (hb : g • (chartAt E a).symm x ∈ (chartAt E b).source) :
      ContDiffAt ℝ ∞ (coordinates E (fun y : Y => g • y) a b) x ∧
      ∀ v : E,
        fderiv ℝ (coordinates E (fun y : Y => g • y) a b) x (Complex.I • v) =
          Complex.I • fderiv ℝ (coordinates E (fun y : Y => g • y) a b) x v := by
    have H := h.2 g a b (chartAt A g g) x
      ((chartAt A g).map_source (mem_chart_source A g)) hx
      (by rw [hinv]; exact hb)
    have hp : ContDiffAt ℝ ∞ (fun w : E => (chartAt A g g,w)) x :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hs : ContDiffAt ℝ ∞ (coordinates E
        (fun y : Y => (chartAt A g).symm (chartAt A g g) • y) a b) x :=
      H.1.comp x hp
    rw [hinv] at hs
    refine ⟨hs, ?_⟩
    simpa only [hinv] using H.2.2
  constructor
  · constructor
    · have hp : Continuous (fun y : Y => (g,y)) :=
        continuous_const.prodMk continuous_id
      exact h.1.comp hp
    · intro a b x hx hb
      exact (hslice a b x hx hb).1
  · intro y
    have hp := (chartAt E y).map_source (mem_chart_source E y)
    have hb : g • (chartAt E y).symm (chartAt E y y) ∈
        (chartAt E (g • y)).source := by
      rw [(chartAt E y).left_inv (mem_chart_source E y)]
      exact mem_chart_source E _
    exact (hslice y (g • y) (chartAt E y y) hp hb).2

private lemma smoothIdentity (h : HolomorphicAction A E G Y) :
    ChartSmooth E (id : Y → Y) := by
  have he : (fun y : Y => (1 : G) • y) = (id : Y → Y) :=
    funext (fun y => one_smul G y)
  have H := (actionSlice h (1 : G)).1
  rw [he] at H
  exact H

/-- The inverse group element gives an injective tangent map. Complex
linearity then preserves type (1,1) and strict positivity. -/
private lemma actionKahler (h : HolomorphicAction A E G Y) (g : G)
    {η : Y → Bil E} (hη : IsKahler η) :
    IsKahler (pullTwo η (fun y : Y => g • y)) := by
  let f : Y → Y := fun y => g • y
  have hf : ChartSmooth E f := (actionSlice h g).1
  have hk := (actionSlice h g⁻¹).1
  have hc (y : Y) (v : E) : tangentLinear E f y (Complex.I • v) =
      Complex.I • tangentLinear E f y v := (actionSlice h g).2 y v
  refine ⟨pullClosed (smoothIdentity h) hf hη.1, ?_, ?_⟩
  · intro y u v
    change η (f y) (tangentLinear E f y (Complex.I • u))
        (tangentLinear E f y (Complex.I • v)) =
      η (f y) (tangentLinear E f y u) (tangentLinear E f y v)
    rw [hc y u, hc y v]
    exact hη.2.1 (f y) _ _
  · intro y v hv
    have hinj := tangentInjective hf hk (fun y => inv_smul_smul g y) y
    have hn : tangentLinear E f y v ≠ 0 := by
      intro he
      exact hv (hinj (he.trans (map_zero (tangentLinear E f y)).symm))
    change 0 < η (f y) (tangentLinear E f y v)
      (tangentLinear E f y (Complex.I • v))
    rw [hc y v]
    exact hη.2.2 (f y) _ hn

/-- A smooth coordinate curve in the group gives a jointly smooth
homotopy on the cylinder over its interval of definition. -/
private lemma smoothCylinder (h : HolomorphicAction A E G Y)
    (a : G) (s : ℝ → A) (hs : ContDiff ℝ ∞ s)
    {J : Set ℝ} (hJ : ∀ t ∈ J, s t ∈ (chartAt A a).target) :
    ContMDiffOn ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × Y => (chartAt A a).symm (s p.1) • p.2) (J ×ˢ Set.univ) := by
  let e := chartAt A a
  let F : ℝ × Y → Y := fun p => e.symm (s p.1) • p.2
  rintro ⟨t,y⟩ hp
  have ht : s t ∈ e.target := hJ t hp.1
  have hst : Continuous (fun p : ℝ × Y => s p.1) :=
    hs.continuous.comp continuous_fst
  have hsT : Tendsto (fun p : ℝ × Y => s p.1) (𝓝 (t,y)) (𝓝 (s t)) :=
    hst.continuousAt
  have hiT : Tendsto e.symm (𝓝 (s t)) (𝓝 (e.symm (s t))) :=
    e.symm.continuousAt ht
  have hfirst : ContinuousAt (fun p : ℝ × Y => e.symm (s p.1)) (t,y) := by
    have H := hiT.comp hsT
    exact H
  have hpair : ContinuousAt (fun p : ℝ × Y => (e.symm (s p.1),p.2)) (t,y) :=
    hfirst.prodMk continuous_snd.continuousAt
  have hc : ContinuousAt F (t,y) := by
    have H := h.1.continuousAt.comp hpair
    exact H
  have hy := (chartAt E y).map_source (mem_chart_source E y)
  have hb : e.symm (s t) • (chartAt E y).symm (chartAt E y y) ∈
      (chartAt E (F (t,y))).source := by
    rw [(chartAt E y).left_inv (mem_chart_source E y)]
    exact mem_chart_source E _
  let q : ℝ × E → A × E := fun p => (s p.1,p.2)
  let r : A × E → E := fun p => coordinates E
    (fun z : Y => e.symm p.1 • z) y (F (t,y)) p.2
  have hq : ContDiffAt ℝ ∞ q (t,chartAt E y y) :=
    ((hs.comp (ContinuousLinearMap.fst ℝ ℝ E).contDiff).prodMk
      (ContinuousLinearMap.snd ℝ ℝ E).contDiff).contDiffAt
  have hr : ContDiffAt ℝ ∞ r (q (t,chartAt E y y)) :=
    (h.2 a y (F (t,y)) (s t) (chartAt E y y) ht hy hb).1
  have hcomp : ContDiffAt ℝ ∞ (r ∘ q) (t,chartAt E y y) :=
    hr.comp (t,chartAt E y y) hq
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × E =>
      chartAt E (F (t,y)) (F (p.1,(chartAt E y).symm p.2)))
      (t,chartAt E y y) := hcomp
  exact contMDiffWithinAt_iff.mpr ⟨hc.continuousWithinAt, hd.contDiffWithinAt⟩

/-- Every sufficiently short chart segment extends to the open interval
(-2,2). The imported homotopy formula supplies its global primitive. -/
private lemma nearbyPrimitive [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 Y]
    (h : HolomorphicAction A E G Y) (w0 : Y → Bil E) (hw : SmoothClosed w0)
    (a : G) :
    ∀ᶠ k in 𝓝 a, ∃ β : Y → E →L[ℝ] ℝ, SmoothOne β ∧
      exteriorOne β = pullTwo w0 (fun y : Y => k • y) -
        pullTwo w0 (fun y : Y => a • y) := by
  let e := chartAt A a
  let u := e a
  have ha : a ∈ e.source := mem_chart_source A a
  have hu : u ∈ e.target := e.map_source ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hu)
  have hnear : ∀ᶠ k in 𝓝 a, e k ∈ Metric.ball u (r / 2) :=
    (e.continuousAt ha) (Metric.ball_mem_nhds u (half_pos hr))
  filter_upwards [e.open_source.mem_nhds ha, hnear] with k hk hdist
  let s : ℝ → A := fun t => u + t • (e k - u)
  have hs : ContDiff ℝ ∞ s := by
    have ht : ContDiff ℝ ∞ (fun t : ℝ => t) := contDiff_id
    have hv : ContDiff ℝ ∞ (fun _ : ℝ => e k - u) := contDiff_const
    have hu0 : ContDiff ℝ ∞ (fun _ : ℝ => u) := contDiff_const
    exact hu0.add (ht.smul hv)
  have hn := Metric.mem_ball.mp hdist
  rw [dist_eq_norm] at hn
  have hsmall : 2 * ‖e k - u‖ < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)).mp hn
  have htarget (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : s t ∈ e.target := by
    apply hball
    have ht' : ‖t‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨ht.1, ht.2⟩).le
    have he : s t - u = t • (e k - u) := by
      change u + t • (e k - u) - u = _
      abel
    rw [Metric.mem_ball, dist_eq_norm, he, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)) hsmall
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := by
    intro t ht
    exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_two) ht.1,
      lt_of_le_of_lt ht.2 one_lt_two⟩
  let F : ℝ × Y → Y := fun p => e.symm (s p.1) • p.2
  have hF : ContMDiffOn ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (Ioo (-2 : ℝ) 2 ×ˢ Set.univ) := smoothCylinder h a s hs htarget
  have hzero : e.symm (s 0) = a := by
    have he : s 0 = u := by simp [s]
    rw [he]
    exact e.left_inv ha
  have hone : e.symm (s 1) = k := by
    have he : s 1 = e k := by
      change u + (1 : ℝ) • (e k - u) = _
      rw [one_smul]
      abel
    rw [he]
    exact e.left_inv hk
  have ev0 : (fun y : Y => F (0,y)) = fun y : Y => a • y := by
    funext y
    exact congrArg (fun b : G => b • y) hzero
  have ev1 : (fun y : Y => F (1,y)) = fun y : Y => k • y := by
    funext y
    exact congrArg (fun b : G => b • y) hone
  obtain ⟨β, _, hβ, hdβ⟩ := smoothGlobalPrimitive (E := E) (Y := Y)
    (Ioo (-2 : ℝ) 2) (by infer_instance) isOpen_Ioo hI F hF w0 hw
  rw [ev1, ev0] at hdβ
  exact ⟨β, hβ, hdβ⟩

/-- Local primitives add along consecutive segments and change sign
when a segment is traversed backwards. Connectedness propagates the
existence of a primitive from the identity to every group element. -/
private lemma globalPrimitive [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 Y] [ConnectedSpace G]
    (h : HolomorphicAction A E G Y) (w0 : Y → Bil E) (hw : SmoothClosed w0)
    (g : G) :
    ∃ B : Y → E →L[ℝ] ℝ, SmoothOne B ∧
      exteriorOne B = pullTwo w0 (fun y : Y => g • y) - w0 := by
  let P : G → Prop := fun a => ∃ B : Y → E →L[ℝ] ℝ,
    SmoothOne B ∧ exteriorOne B = pullTwo w0 (fun y : Y => a • y) - w0
  have base : P 1 := by
    obtain ⟨B, hB, dB⟩ := (nearbyPrimitive h w0 hw (1 : G)).self_of_nhds
    have he : (fun y : Y => (1 : G) • y) = (id : Y → Y) :=
      funext (fun y => one_smul G y)
    refine ⟨B, hB, dB.trans ?_⟩
    rw [he, pullId]
  have step (a : G) : ∀ᶠ k in 𝓝 a, P k ↔ P a := by
    filter_upwards [nearbyPrimitive h w0 hw a] with k hk
    obtain ⟨L, hL, dL⟩ := hk
    constructor
    · rintro ⟨B, hB, dB⟩
      obtain ⟨hn, dn⟩ := negOne hL
      obtain ⟨hs, ds⟩ := addOne hB hn
      refine ⟨B + -L, hs, ?_⟩
      rw [ds, dB, dn, dL]
      abel
    · rintro ⟨B, hB, dB⟩
      obtain ⟨hs, ds⟩ := addOne hB hL
      refine ⟨B + L, hs, ?_⟩
      rw [ds, dB, dL]
      abel
  let S : Set G := {a | P a}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha =>
    (step a).mono fun _ hka => hka.mpr ha
  have hc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun a ha =>
    (step a).mono fun _ hka => fun hk => ha (hka.mp hk)
  change P g
  by_contra hn
  have H := isPreconnected_univ S Sᶜ ho hc (by simp)
    ⟨1, Set.mem_univ _, base⟩ ⟨g, Set.mem_univ _, hn⟩
  simp at H

/-- The class-preservation assertion in the proof of Lemma 5.12.
The same global primitive B works for every representative and every
choice of its primitive relative to the reference Kähler form. -/
theorem preserveClass [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ E]
    [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [T2Space Y] [SecondCountableTopology Y]
    [LieGroup 𝓘(ℂ,A) ∞ G] [IsManifold 𝓘(ℂ,E) 1 Y]
    [FaithfulSMul G Y]
    (h : HolomorphicAction A E G Y) (w0 : Y → Bil E) (hw : IsKahler w0) (g : G) :
    ∃ B : Y → E →L[ℝ] ℝ, SmoothOne B ∧
      pullTwo w0 (fun y : Y => g • y) - w0 = exteriorOne B ∧
      (∀ η ∈ H0 w0, pullTwo η (fun y : Y => g • y) ∈ H0 w0) ∧
      ∀ (η : Y → Bil E) (α : Y → E →L[ℝ] ℝ),
        SmoothOne α → η - w0 = exteriorOne α →
        SmoothOne (B + pullOne α (fun y : Y => g • y)) ∧
        pullTwo η (fun y : Y => g • y) - w0 =
          exteriorOne (B + pullOne α (fun y : Y => g • y)) := by
  let f : Y → Y := fun y => g • y
  obtain ⟨B, hB, dB⟩ := globalPrimitive h w0 hw.1 g
  have hf : ChartSmooth E f := (actionSlice h g).1
  have formula (η : Y → Bil E) (α : Y → E →L[ℝ] ℝ)
      (hα : SmoothOne α) (hd : η - w0 = exteriorOne α) :
      SmoothOne (B + pullOne α f) ∧
      pullTwo η f - w0 = exteriorOne (B + pullOne α f) := by
    obtain ⟨hp, dp⟩ := pullOneLaw (smoothIdentity h) hf hα
    obtain ⟨hs, ds⟩ := addOne hB hp
    refine ⟨hs, ?_⟩
    have db : exteriorOne B = pullTwo w0 f - w0 := dB
    rw [ds, db, dp, ← hd, pullSub]
    abel
  refine ⟨B, hB, dB.symm, ?_, formula⟩
  rintro η ⟨hη, α, hα, hd⟩
  exact ⟨actionKahler h g hη, B + pullOne α f, formula η α hα hd⟩

end Actions

end NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass

end
