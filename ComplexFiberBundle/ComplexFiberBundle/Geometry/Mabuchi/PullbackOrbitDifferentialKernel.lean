import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Filter ChartedSpace
open scoped Topology Manifold ContDiff

namespace NzLean.NonlinearHarmonicMetrics.PullbackOrbitDifferentialKernel

/- Source: §5, Harmonic maps to (H₀,g_{L²}), line 2205,
infinitesimal kernel step associated with Lemma 5.26.

The paper interprets smooth families in H₀ as smooth families of forms.
We compute their real differentials by evaluation at every point and
pair of tangent vectors. The preferred chart identifies each tangent
space with its model vector space. The kernel calculation works for
all smooth covariant two-tensors and is then specialized to H₀. -/

abbrev CovTwo (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : Type*) := Y → F →L[ℝ] F →L[ℝ] ℝ

section ActionMaps

variable {G : Type*} [Group G] {Y : Type*} [MulAction G Y]

def back (g : G) (y : Y) : Y := g⁻¹ • y

private lemma back_one : (back (1 : G) : Y → Y) = id := by
  funext y
  simp [back]

private lemma back_mul (g h : G) :
    (back (g * h) : Y → Y) = back h ∘ back g := by
  funext y
  simp only [back, mul_inv_rev, mul_smul, Function.comp_apply]

end ActionMaps

section TensorCoordinates

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

/-- A self-map expressed in the charts centered at a and b. -/
def chartMap (f : Y → Y) (a b : Y) (z : F) : F :=
  chartAt F b (f ((chartAt F a).symm z))

/-- The tangent map in the preferred source and target coordinates. -/
def dMap (f : Y → Y) (y : Y) : F →L[ℝ] F :=
  fderiv ℝ (chartMap F f y (f y)) (chartAt F y y)

/-- Pullback acts on both arguments of a covariant tensor. -/
def pull (f : Y → Y) (eta : CovTwo F Y) : CovTwo F Y :=
  fun y => (((eta (f y)).comp (dMap F f y)).flip.comp (dMap F f y)).flip

private lemma pull_apply (f : Y → Y) (eta : CovTwo F Y) (y : Y) (u v : F) :
    pull F f eta y u v = eta (f y) (dMap F f y u) (dMap F f y v) := by
  rfl

/-- Evaluation in a fixed coordinate frame. The chart transition transports
both vectors to the preferred frame at the evaluation point. -/
def chartValue (eta : CovTwo F Y) (a : Y) (p : F × F × F) : ℝ :=
  let z := (chartAt F a).symm p.1
  let L := fderiv ℝ (chartMap F id a z) p.1
  eta z (L p.2.1) (L p.2.2)

/-- Smoothness of evaluation on pairs of tangent vectors over a common
base point, expressed in local bundle coordinates. -/
def SmoothTensor (eta : CovTwo F Y) : Prop :=
  ∀ (y : Y) (u v : F),
    ContDiffAt ℝ ∞ (chartValue F eta y) (chartAt F y y, u, v)

private lemma chartMap_center (f : Y → Y) (a b : Y) :
    chartMap F f a b (chartAt F a a) = chartAt F b (f a) := by
  unfold chartMap
  rw [(chartAt F a).left_inv (mem_chart_source F a)]

private lemma dMap_id (y : Y) :
    dMap F (id : Y → Y) y = ContinuousLinearMap.id ℝ F := by
  have h : chartMap F (id : Y → Y) y y =ᶠ[𝓝 (chartAt F y y)] (id : F → F) := by
    filter_upwards [(chartAt F y).open_target.mem_nhds
      ((chartAt F y).map_source (mem_chart_source F y))] with z hz
    exact (chartAt F y).right_inv hz
  change fderiv ℝ (chartMap F id y y) (chartAt F y y) = _
  rw [h.fderiv_eq, fderiv_id]

/-- Chain rule with an arbitrary intermediate chart containing f(a). -/
private lemma dMap_chain (f k : Y → Y) (a b : Y)
    (hf : Continuous f) (hb : f a ∈ (chartAt F b).source)
    (hd : DifferentiableAt ℝ (chartMap F f a b) (chartAt F a a))
    (hk : DifferentiableAt ℝ (chartMap F k b (k (f a))) (chartAt F b (f a))) :
    dMap F (k ∘ f) a =
      (fderiv ℝ (chartMap F k b (k (f a))) (chartAt F b (f a))).comp
        (fderiv ℝ (chartMap F f a b) (chartAt F a a)) := by
  have he : ContinuousAt (chartAt F a).symm (chartAt F a a) :=
    (chartAt F a).symm.continuousAt
      ((chartAt F a).map_source (mem_chart_source F a))
  have hc : ContinuousAt (f ∘ (chartAt F a).symm) (chartAt F a a) :=
    hf.continuousAt.comp he
  have hm : (f ∘ (chartAt F a).symm) (chartAt F a a) ∈
      (chartAt F b).source := by
    rw [Function.comp_apply, (chartAt F a).left_inv (mem_chart_source F a)]
    exact hb
  have eqn : chartMap F (k ∘ f) a (k (f a)) =ᶠ[𝓝 (chartAt F a a)]
      (chartMap F k b (k (f a)) ∘ chartMap F f a b) := by
    filter_upwards [hc ((chartAt F b).open_source.mem_nhds hm)] with x hx
    change f ((chartAt F a).symm x) ∈ (chartAt F b).source at hx
    simp only [chartMap, Function.comp_apply, (chartAt F b).left_inv hx]
  have hk' : DifferentiableAt ℝ (chartMap F k b (k (f a)))
      (chartMap F f a b (chartAt F a a)) := by
    rw [chartMap_center]
    exact hk
  change fderiv ℝ (chartMap F (k ∘ f) a (k (f a))) (chartAt F a a) = _
  rw [eqn.fderiv_eq, fderiv_comp _ hk' hd, chartMap_center]

variable {G : Type*} [Group G] [MulAction G Y]

/-- The represented orbit map g ↦ (g⁻¹)*eta. -/
def orbit (eta : CovTwo F Y) (g : G) : CovTwo F Y :=
  pull F (back g) eta

/-- The stabilizer uses the direct pullback g*eta. -/
def stabilizer (eta : CovTwo F Y) : Set G :=
  {g | pull F (fun y : Y => g • y) eta = eta}

private lemma orbit_one (eta : CovTwo F Y) : orbit F eta (1 : G) = eta := by
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  unfold orbit
  rw [back_one, pull_apply, dMap_id] <;> rfl

end TensorCoordinates

section KahlerClass

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

/-- A real one-form in a fixed chart. -/
def chartOne (alpha : Y → F →L[ℝ] ℝ) (a : Y) (p : F × F) : ℝ :=
  let z := (chartAt F a).symm p.1
  let L := fderiv ℝ (chartMap F id a z) p.1
  alpha z (L p.2)

def onePartial (alpha : Y → F →L[ℝ] ℝ) (a : Y) (u v : F) : ℝ :=
  fderiv ℝ (fun x : F => chartOne F alpha a (x, v)) (chartAt F a a) u

/-- Equality of real de Rham classes expressed by a smooth primitive
of the difference. The antisymmetrized derivative is d alpha. -/
def SameClass (baseForm eta : CovTwo F Y) : Prop :=
  ∃ alpha : Y → F →L[ℝ] ℝ,
    (∀ (y : Y) (u : F),
      ContDiffAt ℝ ∞ (chartOne F alpha y) (chartAt F y y, u)) ∧
    ∀ (y : Y) (u v : F),
      eta y u v - baseForm y u v =
        onePartial F alpha y u v - onePartial F alpha y v u

def twoPartial (eta : CovTwo F Y) (a : Y) (u v w : F) : ℝ :=
  fderiv ℝ (fun x : F => chartValue F eta a (x, v, w)) (chartAt F a a) u

variable [NormedSpace ℂ F]

/-- A smooth, alternating, real (1,1)-form which is positive and closed.
The final cyclic sum is the coordinate formula for its exterior derivative. -/
def IsKahler (eta : CovTwo F Y) : Prop :=
  SmoothTensor F eta ∧
  (∀ (y : Y) (u : F), eta y u u = 0) ∧
  (∀ (y : Y) (u v : F),
    eta y (Complex.I • u) (Complex.I • v) = eta y u v) ∧
  (∀ (y : Y) (u : F), u ≠ 0 → 0 < eta y u (Complex.I • u)) ∧
  ∀ (y : Y) (u v w : F),
    twoPartial F eta y u v w + twoPartial F eta y v w u +
      twoPartial F eta y w u v = 0

/-- The space H₀ of Kähler forms representing the reference class. -/
def H0 (baseForm : {b : CovTwo F Y // IsKahler F b}) : Set (CovTwo F Y) :=
  {eta | IsKahler F eta ∧ SameClass F baseForm.val eta}

/-- Codomain restriction of the pullback family for the given action on H₀.
Its underlying family of forms is definitionally `orbit`. -/
def orbitH0 {G : Type*} [Group G] [MulAction G Y]
    {baseForm : {b : CovTwo F Y // IsKahler F b}}
    (eta : H0 F baseForm)
    (hm : ∀ g : G, orbit F eta.val g ∈ H0 F baseForm) : G → H0 F baseForm :=
  fun g => ⟨orbit F eta.val g, hm g⟩

end KahlerClass

section Exponential

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The defining characterization of the Lie exponential. For each X,
the curve t ↦ exp(tX) is a one-parameter subgroup with initial velocity
X in the identity chart. Continuity at zero is part of the manifold
velocity condition. -/
def IsExponential (exp : E → G) : Prop :=
  (∀ (X : E) (s t : ℝ),
    exp ((s + t) • X) = exp (s • X) * exp (t • X)) ∧
  ∀ X : E, ContinuousAt (fun t : ℝ => exp (t • X)) 0 ∧
    HasDerivAt (fun t : ℝ => chartAt E (1 : G) (exp (t • X))) X 0

private lemma exp_zero {exp : E → G} (he : IsExponential E exp) :
    exp 0 = 1 := by
  have h := he.1 (0 : E) 0 0
  simp only [add_zero, zero_smul] at h
  exact (mul_left_cancel ((mul_one (exp 0)).trans h)).symm

private lemma inverse_time {exp : E → G} (he : IsExponential E exp)
    (X : E) (t : ℝ) : (exp (t • X))⁻¹ = exp ((-t) • X) := by
  have h : exp (t • X) * (exp (t • X))⁻¹ =
      exp (t • X) * exp ((-t) • X) := by
    rw [mul_inv_cancel, ← he.1 X t (-t), add_neg_cancel, zero_smul, exp_zero E he]
  exact mul_left_cancel h

end Exponential

section OrbitDifferential

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

def actionChart {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]
    (b : G) (a c : Y) (p : E × F) : F :=
  chartMap F (back ((chartAt E b).symm p.1)) a c p.2

/-- Joint smoothness of the inverse action in product charts. -/
def SmoothAction (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y] : Prop :=
  Continuous (fun p : G × Y => back p.1 p.2) ∧
  ∀ (b : G) (a c : Y) (g : G) (y : Y),
    g ∈ (chartAt E b).source → y ∈ (chartAt F a).source →
    back g y ∈ (chartAt F c).source →
    ContDiffAt ℝ ∞ (actionChart E F b a c) (chartAt E b g, chartAt F a y)

private lemma partial_apply (f : E × F → F) (x : E) (a w : F)
    (hf : DifferentiableAt ℝ f (x, a)) :
    fderiv ℝ (fun z : F => f (x, z)) a w = fderiv ℝ f (x, a) (0, w) := by
  have hc : HasFDerivAt (fun _ : F => x) (0 : F →L[ℝ] E) a := by
    apply hasFDerivAt_const
  have hi : HasFDerivAt (id : F → F) (ContinuousLinearMap.id ℝ F) a := by
    apply hasFDerivAt_id
  exact congrArg (fun L : F →L[ℝ] F => L w)
    (hf.hasFDerivAt.comp a (hc.prodMk hi)).fderiv

/-- Images of the base point and two fixed vertical vectors. -/
private def pairImage (f : E × F → F) (a u v : F) (x : E) : F × F × F :=
  (f (x, a), fderiv ℝ f (x, a) (0, u), fderiv ℝ f (x, a) (0, v))

private lemma pairImage_diff (f : E × F → F) (b : E) (a u v : F)
    (hf : ContDiffAt ℝ ∞ f (b, a)) :
    DifferentiableAt ℝ (pairImage E F f a u v) b := by
  have hi : DifferentiableAt ℝ (fun x : E => (x, a)) b := by
    apply DifferentiableAt.prodMk
    · apply differentiableAt_id
    · apply differentiableAt_const
  have hd : DifferentiableAt ℝ (fun x : E => fderiv ℝ f (x, a)) b :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).comp b hi
  have hv (w : F) : DifferentiableAt ℝ
      (fun x : E => fderiv ℝ f (x, a) (0, w)) b := by
    have hw : DifferentiableAt ℝ (fun _ : E => ((0 : E), w)) b := by
      apply differentiableAt_const
    exact hd.clm_apply hw
  exact ((hf.differentiableAt (by simp)).comp b hi).prodMk ((hv u).prodMk (hv v))

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]

private lemma back_cont (ha : SmoothAction E F G Y) (g : G) :
    Continuous (back g : Y → Y) := by
  have h : Continuous (fun y : Y => (g, y)) := by
    apply Continuous.prodMk
    · apply continuous_const
    · exact continuous_id
  exact ha.1.comp h

private lemma back_diff (ha : SmoothAction E F G Y) (g : G) (a c y : Y)
    (hy : y ∈ (chartAt F a).source) (hc : back g y ∈ (chartAt F c).source) :
    DifferentiableAt ℝ (chartMap F (back g) a c) (chartAt F a y) := by
  have hi : DifferentiableAt ℝ (fun z : F => (chartAt E g g, z))
      (chartAt F a y) := by
    apply DifferentiableAt.prodMk
    · apply differentiableAt_const
    · apply differentiableAt_id
  have hd := (ha.2 g a c g y (mem_chart_source E g) hy hc).differentiableAt (by simp)
  have h := hd.comp (chartAt F a y) hi
  change DifferentiableAt ℝ
    (chartMap F (back ((chartAt E g).symm (chartAt E g g))) a c)
    (chartAt F a y) at h
  rw [(chartAt E g).left_inv (mem_chart_source E g)] at h
  exact h

/-- Contravariance of pullback gives the orbit translation identity. -/
private lemma orbit_mul (ha : SmoothAction E F G Y) (eta : CovTwo F Y)
    (g h : G) (y : Y) (u v : F) :
    orbit F eta (g * h) y u v =
      orbit F eta h (back g y) (dMap F (back g) y u) (dMap F (back g) y v) := by
  have hd : dMap F (back h ∘ back g) y =
      (dMap F (back h) (back g y)).comp (dMap F (back g) y) :=
    dMap_chain F (back g) (back h) y (back g y) (back_cont E F ha g)
      (mem_chart_source F _)
      (back_diff E F ha g y (back g y) y
        (mem_chart_source F _) (mem_chart_source F _))
      (back_diff E F ha h (back g y) (back h (back g y)) (back g y)
        (mem_chart_source F _) (mem_chart_source F _))
  unfold orbit
  rw [back_mul, pull_apply, hd] <;> rfl

private lemma orbit_local (ha : SmoothAction E F G Y) (eta : CovTwo F Y)
    (g : G) (y : Y) (u v : F) (hy : back g y ∈ (chartAt F y).source) :
    orbit F eta g y u v = chartValue F eta y
      (chartAt F y (back g y),
        fderiv ℝ (chartMap F (back g) y y) (chartAt F y y) u,
        fderiv ℝ (chartMap F (back g) y y) (chartAt F y y) v) := by
  have hm : back (1 : G) (back g y) ∈ (chartAt F (back g y)).source := by
    rw [back_one]
    exact mem_chart_source F (back g y)
  have hc := back_diff E F ha (1 : G) y (back g y) (back g y) hy hm
  rw [back_one] at hc
  have hd : dMap F (back g) y =
      (fderiv ℝ (chartMap F id y (back g y)) (chartAt F y (back g y))).comp
        (fderiv ℝ (chartMap F (back g) y y) (chartAt F y y)) :=
    dMap_chain F (back g) id y y (back_cont E F ha g) hy
      (back_diff E F ha g y y y (mem_chart_source F y) hy) hc
  simp only [orbit, pull_apply, chartValue, (chartAt F y).left_inv hy, hd,
    ContinuousLinearMap.comp_apply]

/-- Evaluation of a family in the chart at the group identity. -/
def coefficient (family : G → CovTwo F Y) (y : Y) (u v : F) (x : E) : ℝ :=
  family ((chartAt E (1 : G)).symm x) y u v

/-- The differential at the identity represented by all its scalar
coefficients. Linearity follows from the Fréchet derivatives. -/
def familyDifferential (family : G → CovTwo F Y) :
    E →ₗ[ℝ] (Y → F → F → ℝ) where
  toFun := fun X y u v =>
    fderiv ℝ (coefficient E F family y u v) (chartAt E (1 : G) (1 : G)) X
  map_add' := by
    intro X Z
    funext y u v
    exact (fderiv ℝ (coefficient E F family y u v)
      (chartAt E (1 : G) (1 : G))).map_add X Z
  map_smul' := by
    intro r X
    funext y u v
    exact (fderiv ℝ (coefficient E F family y u v)
      (chartAt E (1 : G) (1 : G))).map_smul r X

/-- The differential of the pullback orbit map. -/
def dOrbit (eta : CovTwo F Y) : E →ₗ[ℝ] (Y → F → F → ℝ) :=
  familyDifferential E F (orbit F (G := G) eta)

/-- Restricting the codomain to H₀ leaves every differential coefficient
unchanged. The membership proofs do not enter the kernel calculation. -/
lemma orbitH0_differential [NormedSpace ℂ F]
    {baseForm : {b : CovTwo F Y // IsKahler F b}}
    (eta : H0 F baseForm)
    (hm : ∀ g : G, orbit F eta.val g ∈ H0 F baseForm) :
    familyDifferential E F (fun g : G => (orbitH0 F eta hm g).val) =
      dOrbit E F (G := G) eta.val := by
  rfl

/-- Differentiability follows from joint smoothness of the action and
smoothness of the tensor in a fixed coordinate frame. -/
private lemma coefficient_diff (ha : SmoothAction E F G Y)
    (eta : CovTwo F Y) (heta : SmoothTensor F eta) (y : Y) (u v : F) :
    DifferentiableAt ℝ (coefficient E F (orbit F (G := G) eta) y u v)
      (chartAt E (1 : G) (1 : G)) := by
  let e := chartAt E (1 : G)
  let b := e (1 : G)
  let a := chartAt F y y
  let f := actionChart E F (1 : G) y y
  have hb : b ∈ e.target := e.map_source (mem_chart_source E (1 : G))
  have he : e.symm b = (1 : G) := e.left_inv (mem_chart_source E (1 : G))
  have h1 : back (1 : G) y ∈ (chartAt F y).source := by
    rw [back_one]
    exact mem_chart_source F y
  have hf : ContDiffAt ℝ ∞ f (b, a) :=
    ha.2 1 y y 1 y (mem_chart_source E (1 : G)) (mem_chart_source F y) h1
  have hfb : f (b, a) = a := by
    change chartMap F (back (e.symm b)) y y a = a
    rw [he, back_one]
    exact chartMap_center F id y y
  have hw : DifferentiableAt ℝ (chartValue F eta y) (pairImage E F f a u v b) := by
    unfold pairImage
    rw [hfb]
    exact (heta y _ _).differentiableAt (by simp)
  have hj : ContinuousAt (fun x : E => (e.symm x, y)) b := by
    apply ContinuousAt.prodMk
    · exact e.symm.continuousAt hb
    · apply continuousAt_const
  have hc : ContinuousAt (fun x : E => back (e.symm x) y) b :=
    ha.1.continuousAt.comp hj
  have hm : back (e.symm b) y ∈ (chartAt F y).source := by
    rw [he]
    exact h1
  have eqn : coefficient E F (orbit F (G := G) eta) y u v =ᶠ[𝓝 b]
      (chartValue F eta y ∘ pairImage E F f a u v) := by
    filter_upwards [e.open_target.mem_nhds hb,
      hc ((chartAt F y).open_source.mem_nhds hm)] with x hx hxy
    change back (e.symm x) y ∈ (chartAt F y).source at hxy
    have hfx : DifferentiableAt ℝ f (x, a) := by
      have h := ha.2 1 y y (e.symm x) y (e.map_target hx) (mem_chart_source F y) hxy
      change ContDiffAt ℝ ∞ f (e (e.symm x), a) at h
      rw [e.right_inv hx] at h
      exact h.differentiableAt (by simp)
    have hv (w : F) :
        fderiv ℝ (chartMap F (back (e.symm x)) y y) (chartAt F y y) w =
          fderiv ℝ f (x, a) (0, w) :=
      partial_apply E F f x a w hfx
    have hval : f (x, a) = chartAt F y (back (e.symm x) y) :=
      chartMap_center F (back (e.symm x)) y y
    change orbit F eta (e.symm x) y u v = chartValue F eta y
      (f (x, a), fderiv ℝ f (x, a) (0, u), fderiv ℝ f (x, a) (0, v))
    rw [orbit_local E F ha eta (e.symm x) y u v hxy, hval, hv u, hv v]
  exact (hw.comp b (pairImage_diff E F f b a u v hf)).congr_of_eventuallyEq eqn

/-- Chain rule along the exponential curve at zero. -/
private lemma along_exp (ha : SmoothAction E F G Y)
    {exp : E → G} (he : IsExponential E exp)
    (eta : CovTwo F Y) (heta : SmoothTensor F eta) (X : E) (y : Y) (u v : F) :
    HasDerivAt (fun t : ℝ => orbit F eta (exp (t • X)) y u v)
      (dOrbit E F (G := G) eta X y u v) 0 := by
  let c : ℝ → G := fun t => exp (t • X)
  let e := chartAt E (1 : G)
  let z : ℝ → E := fun t => e (c t)
  let a := coefficient E F (orbit F (G := G) eta) y u v
  have hz : c 0 = 1 := by
    change exp ((0 : ℝ) • X) = 1
    rw [zero_smul, exp_zero E he]
  have hz' : z 0 = e (1 : G) := by
    change e (c 0) = e (1 : G)
    rw [hz]
  have hd : HasFDerivAt a (fderiv ℝ a (e (1 : G))) (z 0) := by
    rw [hz']
    exact (coefficient_diff E F ha eta heta y u v).hasFDerivAt
  have hc : ContinuousAt c 0 := (he.2 X).1
  have hx : HasDerivAt z X 0 := (he.2 X).2
  have hm : c 0 ∈ e.source := by
    rw [hz]
    exact mem_chart_source E (1 : G)
  have eqn : (fun t : ℝ => orbit F eta (c t) y u v) =ᶠ[𝓝 0] (a ∘ z) := by
    filter_upwards [hc (e.open_source.mem_nhds hm)] with t ht
    change c t ∈ e.source at ht
    change orbit F eta (c t) y u v = orbit F eta (e.symm (e (c t))) y u v
    rw [e.left_inv ht]
  change HasDerivAt (fun t : ℝ => orbit F eta (c t) y u v)
    (fderiv ℝ a (e (1 : G)) X) 0
  exact (hd.comp_hasDerivAt 0 hx).congr_of_eventuallyEq eqn

/-- A scalar curve whose translates all have zero derivative at zero
has zero derivative everywhere. The real mean value theorem then applies. -/
private lemma scalar_fixed (w : ℝ → ℝ)
    (h : ∀ r : ℝ, HasDerivAt (fun s : ℝ => w (r + s)) 0 0)
    (t : ℝ) : w t = w 0 := by
  have hd (r : ℝ) : HasDerivAt w 0 r := by
    have h₁ : HasDerivAt (fun s : ℝ => w (r + s)) 0 (-r + r) := by
      rw [neg_add_cancel]
      exact h r
    have hi : HasDerivAt (id : ℝ → ℝ) 1 r := by apply hasDerivAt_id
    have h₂ : HasDerivAt (fun s : ℝ => -r + s) 1 r := hi.const_add (-r)
    have eqn : (fun s : ℝ => w (r + s)) ∘ (fun s : ℝ => -r + s) = w := by
      funext s
      change w (r + (-r + s)) = w s
      rw [← add_assoc, add_neg_cancel, zero_add]
    rw [← eqn]
    simpa using h₁.comp r h₂
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0

/-- The kernel calculation only uses smoothness of the represented tensor.
The subgroup law transports the derivative at zero to every real time. -/
private theorem tensor_kernel_iff (ha : SmoothAction E F G Y)
    {exp : E → G} (he : IsExponential E exp)
    (eta : CovTwo F Y) (heta : SmoothTensor F eta) (X : E) :
    dOrbit E F (G := G) eta X = 0 ↔
      ∀ t : ℝ, exp (t • X) ∈ stabilizer F (G := G) eta := by
  have hflip (t : ℝ) : orbit F eta (exp (t • X)) = eta ↔
      exp ((-t) • X) ∈ stabilizer F (G := G) eta := by
    change pull F (fun y : Y => (exp (t • X))⁻¹ • y) eta = eta ↔
      pull F (fun y : Y => exp ((-t) • X) • y) eta = eta
    rw [inverse_time E he X t]
  constructor
  · intro hk
    have hfixed (t : ℝ) : orbit F eta (exp (t • X)) = eta := by
      funext y
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      let w : ℝ → ℝ := fun s => orbit F eta (exp (s • X)) y u v
      have hshift (r : ℝ) : HasDerivAt (fun s : ℝ => w (r + s)) 0 0 := by
        let g := exp (r • X)
        let p := dMap F (back g) y u
        let q := dMap F (back g) y v
        have ht : (fun s : ℝ => w (r + s)) =
            (fun s : ℝ => orbit F eta (exp (s • X)) (back g y) p q) := by
          funext s
          change orbit F eta (exp ((r + s) • X)) y u v = _
          rw [he.1 X r s]
          exact orbit_mul E F ha eta g (exp (s • X)) y u v
        rw [ht]
        have hd := along_exp E F ha he eta heta X (back g y) p q
        rw [hk] at hd
        exact hd
      simpa only [w, zero_smul, exp_zero E he, orbit_one] using
        scalar_fixed w hshift t
    intro t
    simpa only [neg_neg] using (hflip (-t)).mp (hfixed (-t))
  · intro hk
    funext y u v
    have hd := along_exp E F ha he eta heta X y u v
    have hc : (fun t : ℝ => orbit F eta (exp (t • X)) y u v) =
        (fun _ : ℝ => eta y u v) := by
      funext t
      rw [(hflip t).mpr (hk (-t))]
    rw [hc] at hd
    have hz : HasDerivAt (fun _ : ℝ => eta y u v) 0 0 := by
      apply hasDerivAt_const
    exact hd.unique hz

/-- Infinitesimal kernel of the pullback orbit map on H₀.
The real tangent space at the identity is identified with E in its
preferred chart. The calculation applies to the underlying smooth action
of the paper's connected complex Lie subgroup. The stabilizer condition
uses direct pullback at every real time, including negative times. -/
theorem kernel_iff
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ G]
    [T2Space G] [ConnectedSpace G]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,F) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (ha : SmoothAction E F G Y) {exp : E → G} (he : IsExponential E exp)
    {baseForm : {b : CovTwo F Y // IsKahler F b}}
    (eta : H0 F baseForm) (X : TangentSpace 𝓘(ℝ,E) (1 : G)) :
    dOrbit E F (G := G) eta.val (show E from X) = 0 ↔
      ∀ t : ℝ, exp (t • (show E from X)) ∈ stabilizer F (G := G) eta.val := by
  have h : IsKahler F eta.val ∧ SameClass F baseForm.val eta.val := eta.property
  exact tensor_kernel_iff E F ha he eta.val h.1.1 (show E from X)

end OrbitDifferential

end NzLean.NonlinearHarmonicMetrics.PullbackOrbitDifferentialKernel

end