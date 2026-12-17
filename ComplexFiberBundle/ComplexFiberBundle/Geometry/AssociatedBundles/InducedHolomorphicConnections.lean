import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalConnectionLocalForms
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveQuotientInfinitesimalAction
import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicActionQuotientAtlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.OrbitTest (coord uncoord)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections.Corollary32

/- Li–Sheng, arXiv 2602.13838v3, §3, Corollary 3.2, source line 1106.
   We use horizontal graphs in holomorphic principal frames refined by
   base coordinate charts. The overlap equations are the differentials
   of the group and associated-bundle coordinate changes. The effective
   group carries the quotient atlas constructed in the imported theorem.
   We identify the original principal fibers with their frame coordinates
   and prove the orbit description of the projection to the effective
   fibers. Affineness is expressed without choosing an origin, allowing
   the connection spaces to be empty.

   The parent application in Corollary 3.24 still requires general Serre
   separation, Hodge bounds and the geometry of the cover and group. -/

universe u w uE uV uG uY

private theorem continuousComp {U V W : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {f : U → V} {g : V → W} {x : U}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (g ∘ f) x := by
  exact (show Tendsto g (𝓝 (f x)) (𝓝 (g (f x))) from hg).comp
    (show Tendsto f (𝓝 x) (𝓝 (f x)) from hf)

section ChainRules

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {f : U → V} {g : V → W} {x : U} {y : V}

private theorem diffThrough (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g y) (e : f x = y) :
    DifferentiableAt ℂ (g ∘ f) x := by
  subst y
  exact hg.comp x hf

private theorem derivThrough {df : U →L[ℂ] V} {dg : V →L[ℂ] W}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg y) (e : f x = y) :
    HasFDerivAt (g ∘ f) (dg.comp df) x := by
  subst y
  exact hg.comp x hf

private theorem radialDerivative {p : U → V} (hp : DifferentiableAt ℂ p 0)
    (v : U) (a : V) (h : HasDerivAt (fun t : ℂ => p (t • v)) a 0) :
    fderiv ℂ p 0 v = a := by
  have hv : HasFDerivAt (fun t : ℂ => t • v)
      ((1 : ℂ →L[ℂ] ℂ).smulRight v) 0 :=
    ((1 : ℂ →L[ℂ] ℂ).smulRight v).hasFDerivAt
  have hc := derivThrough hv hp.hasFDerivAt (by simp)
  have hd : HasFDerivAt (p ∘ (fun t : ℂ => t • v))
      ((1 : ℂ →L[ℂ] ℂ).smulRight a) 0 := h
  have e := DFunLike.congr_fun (hc.unique hd) (1 : ℂ)
  change fderiv ℂ p 0 ((1 : ℂ) • v) = (1 : ℂ) • a at e
  simpa only [one_smul] using e

end ChainRules

section Coordinates

variable (E : Type*) [NormedAddCommGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

private theorem center (x : M) : coord E x x = 0 := by
  simp [OrbitTest.coord]

private theorem backFormula (x : M) :
    uncoord E x = fun z : E => (chartAt E x).symm (z + (chartAt E x) x) := by
  funext z
  simp only [OrbitTest.uncoord]

private theorem cancelBack (x z : M) (hz : z ∈ (chartAt E x).source) :
    uncoord E x (coord E x z) = z := by
  rw [backFormula E x]
  simp only [OrbitTest.coord, sub_add_cancel]
  exact (chartAt E x).left_inv hz

private theorem backZero (x : M) : uncoord E x 0 = x := by
  simpa only [center] using cancelBack E x x (mem_chart_source E x)

private theorem backContinuous (x : M) : ContinuousAt (uncoord E x) 0 := by
  have c : ContinuousAt (fun z : E => z + (chartAt E x) x) 0 := by fun_prop
  have h : (0 : E) + (chartAt E x) x ∈ (chartAt E x).target := by
    rw [zero_add]
    exact (chartAt E x).map_source (mem_chart_source E x)
  have hc := continuousComp (f := fun z : E => z + (chartAt E x) x)
    (g := fun t : E => (chartAt E x).symm t) c
    ((chartAt E x).symm.continuousAt h)
  rw [backFormula E x]
  exact hc

private theorem nearSource {U : Type*} [TopologicalSpace U] {f : U → M}
    {a : U} {x : M} (h : ContinuousAt f a) (e : f a = x) :
    ∀ᶠ z in 𝓝 a, f z ∈ (chartAt E x).source := by
  have k : f a ∈ (chartAt E x).source := by
    rw [e]
    exact mem_chart_source E x
  exact h ((chartAt E x).open_source.mem_nhds k)

variable [NormedSpace ℂ E]

private theorem roundD (x : M) :
    DifferentiableAt ℂ (fun z : E => coord E x (uncoord E x z)) 0 := by
  have c : ContinuousAt (fun z : E => z + (chartAt E x) x) 0 := by fun_prop
  have h : (0 : E) + (chartAt E x) x ∈ (chartAt E x).target := by
    rw [zero_add]
    exact (chartAt E x).map_source (mem_chart_source E x)
  have ev : ∀ᶠ z in 𝓝 (0 : E), z + (chartAt E x) x ∈ (chartAt E x).target :=
    c ((chartAt E x).open_target.mem_nhds h)
  have d : DifferentiableAt ℂ (id : E → E) 0 := by fun_prop
  apply d.congr_of_eventuallyEq
  filter_upwards [ev] with z hz
  simp [backFormula E x, OrbitTest.coord, (chartAt E x).right_inv hz]

/-- Express a tangent vector at z in the fixed chart centered at x. -/
def reframe (x z : M) : E →L[ℂ] E :=
  fderiv ℂ (fun v : E => coord E x (uncoord E z v)) 0

end Coordinates

section CoordinateMaps

variable (E D V : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace E M] [ChartedSpace D N] [ChartedSpace V Z]

def inPair (f : M → N → Z) (x : M) (y : N) (p : E × D) : V :=
  coord V (f x y) (f (uncoord E x p.1) (uncoord D y p.2))

variable {E D V}

private theorem pairD {f : M → N → Z} (h : OrbitTest.HolomorphicPair E D V f)
    (x : M) (y : N) : DifferentiableAt ℂ (inPair E D V f x y) 0 := by
  obtain ⟨W, ho, hz, hd⟩ := h.2 x y
  exact hd.differentiableAt (ho.mem_nhds hz)

end CoordinateMaps

section Products

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G]

private def Passes (f : U → G) (x : G) : Prop :=
  f 0 = x ∧ ContinuousAt f 0 ∧
    DifferentiableAt ℂ (fun z => coord E x (f z)) 0

private theorem passesConst (x : G) : Passes E (fun _ : U => x) x := by
  have hd : HasFDerivAt (fun _ : U => coord E x x) (0 : U →L[ℂ] E) 0 := by
    apply hasFDerivAt_const
  exact ⟨rfl, continuousAt_const, hd.differentiableAt⟩

variable {E} [Group G]

private theorem passesMul (hm : OrbitTest.HolomorphicPair E E E (fun a b : G => a * b))
    {f k : U → G} {x y : G} (hf : Passes E f x) (hk : Passes E k y) :
    Passes E (fun z => f z * k z) (x * y) := by
  refine ⟨?_, ?_, ?_⟩
  · change f 0 * k 0 = x * y
    rw [hf.1, hk.1]
  · have c := continuousComp (f := fun z : U => (f z, k z))
      (g := fun p : G × G => p.1 * p.2)
      (hf.2.1.prodMk hk.2.1) hm.1.continuousAt
    exact c
  · let w : U → E × E := fun z => (coord E x (f z), coord E y (k z))
    have dw : DifferentiableAt ℂ w 0 := hf.2.2.prodMk hk.2.2
    have ew : w 0 = 0 := by
      change (coord E x (f 0), coord E y (k 0)) = ((0 : E), (0 : E))
      simp only [hf.1, hk.1, center]
    have d := diffThrough dw (pairD hm x y) ew
    apply d.congr_of_eventuallyEq
    filter_upwards [nearSource E hf.2.1 hf.1, nearSource E hk.2.1 hk.1] with z h₁ h₂
    simp only [Function.comp_apply, inPair, w, cancelBack E x _ h₁, cancelBack E y _ h₂]

end Products

section Change

variable (E A : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  {G K : Type*} [Group G] [Group K]
  [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace K] [ChartedSpace A K]
  (q : G →* K)

/-- The principal coordinate change, followed by right translation to 1. -/
def groupChange (g : G) (p : E × A) : K :=
  (q (uncoord E g p.1) * uncoord A (1 : K) p.2) * (q g)⁻¹

def gaugeD (g : G) : (E × A) →L[ℂ] A :=
  fderiv ℂ (fun p => coord A (1 : K) (groupChange E A q g p)) 0

variable {E A q}

private theorem groupChangeD (hm : OrbitTest.HolomorphicPair A A A (fun a b : K => a * b))
    (hq : OrbitTest.ChartDiff E A q) (g : G) :
    Passes A (groupChange E A q g) 1 := by
  have df : DifferentiableAt ℂ (fun z : E × A => z.1) 0 := by fun_prop
  have ds : DifferentiableAt ℂ (fun z : E × A => z.2) 0 := by fun_prop
  have h₁ : Passes A (fun z : E × A => q (uncoord E g z.1)) (q g) := by
    refine ⟨?_, ?_, ?_⟩
    · change q (uncoord E g 0) = q g
      rw [backZero]
    · have c := continuousComp (f := fun z : E × A => z.1)
        (g := uncoord E g) df.continuousAt (backContinuous E g)
      have d := continuousComp (g := fun x : G => q x) c hq.1.continuousAt
      exact d
    · have d := diffThrough df (hq.2 g) rfl
      exact d
  have h₂ : Passes A (fun z : E × A => uncoord A (1 : K) z.2) 1 := by
    refine ⟨backZero A (1 : K), ?_, ?_⟩
    · have c := continuousComp (f := fun z : E × A => z.2)
        (g := uncoord A (1 : K)) ds.continuousAt (backContinuous A (1 : K))
      exact c
    · have d := diffThrough ds (roundD A (1 : K)) rfl
      exact d
  have h₃ : Passes A (fun _ : E × A => (q g)⁻¹) (q g)⁻¹ :=
    passesConst (U := E × A) A (q g)⁻¹
  have h := passesMul hm (passesMul hm h₁ h₂) h₃
  rw [mul_one, mul_inv_cancel] at h
  exact h

end Change

section Action

variable (E : Type uE) (V : Type uV) (G : Type uG) (Y : Type uY)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]

/-- Holomorphy in local complex coordinates, including every target
    chart containing the image point. -/
def ActionHol : Prop :=
  Continuous (fun p : G × Y => p.1 • p.2) ∧
  ∀ (g : G) (y z : Y), g • y ∈ (chartAt V z).source →
    ∃ W : Set (E × V), IsOpen W ∧ (0, 0) ∈ W ∧
      ContDiffOn ℂ ⊤ (fun p : E × V =>
        coord V z (uncoord E g p.1 • uncoord V y p.2)) W

def orb (y : Y) (t : E) : V := coord V y (uncoord E (1 : G) t • y)

def rate (y : Y) : E →L[ℂ] V := fderiv ℂ (orb E V G Y y) 0

def actD (g : G) (y : Y) : (E × V) →L[ℂ] V :=
  fderiv ℂ (inPair E V V (fun (a : G) (b : Y) => a • b) g y) 0

def rightD (g : G) : E →L[ℂ] E :=
  fderiv ℂ (fun t : E => coord E g (uncoord E (1 : G) t * g)) 0

private def actionAt (y : Y) (p : E × V) : V :=
  coord V y (uncoord E (1 : G) p.1 • uncoord V y p.2)

private theorem orbZero (y : Y) : orb E V G Y y 0 = 0 := by
  simp only [orb, backZero, one_smul, center]

variable {E V G Y}

private theorem actionPair (h : ActionHol E V G Y) :
    OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y) := by
  refine ⟨h.1, ?_⟩
  intro g y
  obtain ⟨W, ho, hz, hd⟩ := h.2 g y (g • y) (mem_chart_source V (g • y))
  exact ⟨W, ho, hz, hd.differentiableOn (by simp)⟩

private theorem orbD (ha : OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (y : Y) : DifferentiableAt ℂ (orb E V G Y y) 0 := by
  have dk : DifferentiableAt ℂ (fun t : E => (t, (0 : V))) 0 := by fun_prop
  have h := diffThrough dk (pairD ha (1 : G) y) rfl
  change DifferentiableAt ℂ (fun t : E => coord V y (uncoord E (1 : G) t • y)) 0
  simpa only [Function.comp_def, inPair, backZero, one_smul] using h

private theorem orbitContinuous
    (ha : OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) (y : Y) :
    ContinuousAt (fun t : E => uncoord E (1 : G) t • y) 0 := by
  have h : ContinuousAt (fun t : E => (uncoord E (1 : G) t, y)) 0 :=
    (backContinuous E (1 : G)).prodMk continuousAt_const
  have c := continuousComp (f := fun t : E => (uncoord E (1 : G) t, y))
    (g := fun p : G × Y => p.1 • p.2) h ha.1.continuousAt
  exact c

private theorem actD_identity
    (ha : OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (y : Y) (v : E) :
    actD E V G Y 1 y (v, 0) = rate E V G Y y v := by
  let k : E → E × V := fun z => (z, 0)
  have h₀ : HasFDerivAt (fun _ : E => (0 : V)) (0 : E →L[ℂ] V) 0 := by
    apply hasFDerivAt_const
  have dk : HasFDerivAt k ((ContinuousLinearMap.id ℂ E).prod
      (0 : E →L[ℂ] V)) 0 :=
    (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk h₀
  have e : inPair E V V (fun (a : G) (b : Y) => a • b) (1 : G) y ∘ k =
      orb E V G Y y := by
    funext z
    simp only [Function.comp_apply, inPair, k, orb, backZero, one_smul]
  have d := derivThrough dk (pairD ha (1 : G) y).hasFDerivAt rfl
  rw [e] at d
  exact DFunLike.congr_fun (d.unique (orbD ha y).hasFDerivAt) v

/-- Differentiate the balanced-product projection at an arbitrary
    representative. The vertical velocity at k is right translated. -/
private theorem actD_right
    (hm : OrbitTest.HolomorphicPair E E E (fun a b : G => a * b))
    (ha : OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (k : G) (y : Y) (v : E) :
    actD E V G Y k y (rightD E G k v, 0) = rate E V G Y (k • y) v := by
  have hu : Passes E (uncoord E (1 : G)) 1 :=
    ⟨backZero E (1 : G), backContinuous E (1 : G), roundD E (1 : G)⟩
  have hc : Passes E (fun _ : E => k) k :=
    passesConst (U := E) E k
  have hr : Passes E (fun t : E => uncoord E (1 : G) t * k) k := by
    simpa only [one_mul] using passesMul hm hu hc
  let j : E → E × V := fun t => (coord E k (uncoord E (1 : G) t * k), 0)
  have ej : j 0 = 0 := by
    change (coord E k (uncoord E (1 : G) 0 * k), (0 : V)) = ((0 : E), (0 : V))
    rw [backZero, one_mul, center]
  have h₀ : HasFDerivAt (fun _ : E => (0 : V)) (0 : E →L[ℂ] V) 0 := by
    apply hasFDerivAt_const
  have dj : HasFDerivAt j ((rightD E G k).prod (0 : E →L[ℂ] V)) 0 :=
    hr.2.2.hasFDerivAt.prodMk h₀
  have di := derivThrough dj (pairD ha k y).hasFDerivAt ej
  have e : inPair E V V (fun (a : G) (b : Y) => a • b) k y ∘ j
      =ᶠ[𝓝 (0 : E)] orb E V G Y (k • y) := by
    filter_upwards [nearSource E hr.2.1 hr.1] with t ht
    change uncoord E (1 : G) t * k ∈ (chartAt E k).source at ht
    change coord V (k • y)
      (uncoord E k (coord E k (uncoord E (1 : G) t * k)) • uncoord V y 0) =
      coord V (k • y) (uncoord E (1 : G) t • (k • y))
    rw [cancelBack E k _ ht, backZero, mul_smul]
  have de := (di.congr_of_eventuallyEq e.symm).unique
    (orbD ha (k • y)).hasFDerivAt
  exact DFunLike.congr_fun de v

/-- Identify the coordinate derivative with the infinitesimal action
    of the effective-quotient theorem. The last four universe parameters
    concern its separate bundle realization assertion. -/
private theorem rateRho [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ, E) 1 G] [IsManifold 𝓘(ℂ, V) 1 Y]
    (hm : OrbitTest.HolomorphicPair E E E (fun a b : G => a * b))
    (hi : OrbitTest.ChartDiff E E (fun a : G => a⁻¹))
    (ha : OrbitTest.HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (v : E) (y : Y) :
    rate E V G Y y v = OrbitTest.rho E V G Y v y := by
  obtain ⟨_, _, R, hR, hd, _⟩ :=
    effectiveQuotientInfinitesimalAction.{uE, uV, uG, uY, 0, 0, 0, 0}
      (E := E) (V := V) (G := G) (Y := Y) hm hi ha
  have h := hd v y
  rw [hR v] at h
  exact radialDerivative (orbD ha y) v (OrbitTest.rho E V G Y v y) h

private theorem reframeD (ha : ActionHol E V G Y) (y z : Y)
    (hz : z ∈ (chartAt V y).source) :
    DifferentiableAt ℂ (fun t : V => coord V y (uncoord V z t)) 0 := by
  obtain ⟨W, ho, hw, hd⟩ := ha.2 (1 : G) z y (by rwa [one_smul])
  have d := (hd.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hw)
  have k : DifferentiableAt ℂ (fun t : V => ((0 : E), t)) 0 := by fun_prop
  have c := diffThrough k d rfl
  simpa only [Function.comp_def, backZero, one_smul] using c

private theorem rateNear (ha : ActionHol E V G Y) (y : Y) (w : V)
    (hw : uncoord V y w ∈ (chartAt V y).source)
    (hd : DifferentiableAt ℂ (actionAt E V G Y y) (0, w)) (v : E) :
    reframe V y (uncoord V y w) (rate E V G Y (uncoord V y w) v) =
      fderiv ℂ (actionAt E V G Y y) (0, w) (v, 0) := by
  let z := uncoord V y w
  let j : V → V := fun t => coord V y (uncoord V z t)
  let k : E → E × V := fun t => (t, w)
  have h₀ : HasFDerivAt (fun _ : E => w) (0 : E →L[ℂ] V) 0 := by
    apply hasFDerivAt_const
  have dk : HasFDerivAt k ((ContinuousLinearMap.id ℂ E).prod
      (0 : E →L[ℂ] V)) 0 :=
    (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk h₀
  have dj : HasFDerivAt j (reframe V y z) 0 :=
    (reframeD ha y z hw).hasFDerivAt
  have a := actionPair ha
  have hz : (fun t : E => uncoord E (1 : G) t • z) 0 = z := by
    simp only [backZero, one_smul]
  have eq : j ∘ orb E V G Y z =ᶠ[𝓝 (0 : E)] actionAt E V G Y y ∘ k := by
    filter_upwards [nearSource V (orbitContinuous a z) hz] with t ht
    exact congrArg (coord V y) (cancelBack V z _ ht)
  have lhs := derivThrough (orbD a z).hasFDerivAt dj (orbZero E V G Y z)
  have rhs := derivThrough dk hd.hasFDerivAt rfl
  have e := (lhs.congr_of_eventuallyEq eq.symm).unique rhs
  exact DFunLike.congr_fun e v

end Action

section Intertwining

variable {E A V G K Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group K] [TopologicalSpace K] [ChartedSpace A K]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [MulAction G Y] [MulAction K Y]

/-- Differentiate (q(g)kq(g₀)⁻¹) • (g₀ • y) = g • (k • y).
    This identity gives compatibility of the induced horizontal graphs. -/
private theorem actionChain (q : G →* K)
    (hG : OrbitTest.HolomorphicPair E V V (fun (a : G) (b : Y) => a • b))
    (hK : OrbitTest.HolomorphicPair A V V (fun (a : K) (b : Y) => a • b))
    (hm : OrbitTest.HolomorphicPair A A A (fun a b : K => a * b))
    (hq : OrbitTest.ChartDiff E A q) (ha : ∀ (g : G) (y : Y), q g • y = g • y)
    (g : G) (y : Y) (v : E) (a : A) :
    actD E V G Y g y (v, rate A V K Y y a) =
      rate A V K Y (g • y) (gaugeD E A q g (v, a)) := by
  let r : E × A → Y := fun z => uncoord A (1 : K) z.2 • y
  let l : E × A → E × V := fun z => (z.1, orb A V K Y y z.2)
  let d : E × A → A := fun z => coord A (1 : K) (groupChange E A q g z)
  have hp := groupChangeD (q := q) hm hq g
  have cs : ContinuousAt (fun z : E × A => z.2) 0 := continuous_snd.continuousAt
  have cr : ContinuousAt r 0 := by
    have c := continuousComp (f := fun z : E × A => z.2)
      (g := fun w : A => uncoord A (1 : K) w • y) cs (orbitContinuous hK y)
    exact c
  have er : r 0 = y := by
    change uncoord A (1 : K) 0 • y = y
    rw [backZero, one_smul]
  have el : l 0 = 0 := Prod.ext rfl (orbZero A V K Y y)
  have d₁ : HasFDerivAt (fun z : E × A => z.1)
      (ContinuousLinearMap.fst ℂ E A) 0 :=
    (ContinuousLinearMap.fst ℂ E A).hasFDerivAt
  have d₂ : HasFDerivAt (fun z : E × A => z.2)
      (ContinuousLinearMap.snd ℂ E A) 0 :=
    (ContinuousLinearMap.snd ℂ E A).hasFDerivAt
  have dl₂ := derivThrough d₂ (orbD hK y).hasFDerivAt rfl
  have dl : HasFDerivAt l ((ContinuousLinearMap.fst ℂ E A).prod
      ((rate A V K Y y).comp (ContinuousLinearMap.snd ℂ E A))) 0 :=
    d₁.prodMk dl₂
  have dd : HasFDerivAt d (gaugeD E A q g) 0 := hp.2.2.hasFDerivAt
  have ed : d 0 = 0 := by
    dsimp only [d]
    rw [hp.1, center]
  have df := derivThrough dl (pairD hG g y).hasFDerivAt el
  have db := derivThrough dd (orbD hK (g • y)).hasFDerivAt ed
  have eq : inPair E V V (fun (b : G) (z : Y) => b • z) g y ∘ l
      =ᶠ[𝓝 (0 : E × A)] orb A V K Y (g • y) ∘ d := by
    filter_upwards [nearSource V cr er, nearSource A hp.2.1 hp.1] with z hz hz'
    change coord V (g • y) (uncoord E g z.1 • uncoord V y (coord V y (r z))) =
      coord V (g • y) (uncoord A (1 : K)
        (coord A (1 : K) (groupChange E A q g z)) • (g • y))
    rw [cancelBack V y _ hz, cancelBack A (1 : K) _ hz']
    apply congrArg (coord V (g • y))
    dsimp only [r, groupChange]
    rw [← ha g y, mul_smul, inv_smul_smul, mul_smul, ha]
  have e := (df.congr_of_eventuallyEq eq.symm).unique db
  exact DFunLike.congr_fun e (v, a)

end Intertwining

section HolomorphicCoefficients

variable (B Y : ComplexManifold.{u})
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Extension by zero records sections on U without extraneous choices
    outside U. Differentiability is required only on U. -/
def BaseHol (U : Set B.carrier) (p : B.carrier → A) : Prop :=
  (∀ s, s ∉ U → p s = 0) ∧
  ∀ s ∈ U, DifferentiableAt ℂ (fun t : B.model => p (uncoord B.model s t)) 0

/-- Holomorphic vertical vector fields on U × Y. At every evaluation
    point the vector is expressed in a fixed fiber coordinate chart. -/
def VerticalHol (U : Set B.carrier) (p : B.carrier → Y.carrier → Y.model) : Prop :=
  (∀ s, s ∉ U → ∀ y, p s y = 0) ∧
  ∀ s ∈ U, ∀ y : Y.carrier, DifferentiableAt ℂ
    (fun z : B.model × Y.model =>
      reframe Y.model y (uncoord Y.model y z.2)
        (p (uncoord B.model s z.1) (uncoord Y.model y z.2))) 0

variable {B Y} {U : Set B.carrier}

private theorem negHol {p : B.carrier → A} (hp : BaseHol B U p) :
    BaseHol B U (fun s => -p s) := by
  refine ⟨?_, fun s hs => (hp.2 s hs).neg⟩
  intro s hs
  change -(p s) = 0
  rw [hp.1 s hs, neg_zero]

private theorem baseMix {p k : B.carrier → A}
    (hp : BaseHol B U p) (hk : BaseHol B U k) (r t : ℂ) :
    BaseHol B U (fun s => r • p s + t • k s) := by
  constructor
  · intro s hs
    change r • p s + t • k s = 0
    simp only [hp.1 s hs, hk.1 s hs, smul_zero, zero_add]
  · intro s hs
    have hr : DifferentiableAt ℂ (fun _ : B.model => r) 0 := by fun_prop
    have ht : DifferentiableAt ℂ (fun _ : B.model => t) 0 := by fun_prop
    exact (hr.smul (hp.2 s hs)).add (ht.smul (hk.2 s hs))

private theorem verticalMix {p k : B.carrier → Y.carrier → Y.model}
    (hp : VerticalHol B Y U p) (hk : VerticalHol B Y U k) (r t : ℂ) :
    VerticalHol B Y U (fun s y => r • p s y + t • k s y) := by
  constructor
  · intro s hs y
    change r • p s y + t • k s y = 0
    simp only [hp.1 s hs y, hk.1 s hs y, smul_zero, zero_add]
  · intro s hs y
    have hr : DifferentiableAt ℂ (fun _ : B.model × Y.model => r) 0 := by fun_prop
    have ht : DifferentiableAt ℂ (fun _ : B.model × Y.model => t) 0 := by fun_prop
    simp only [map_add, map_smul]
    exact (hr.smul (hp.2 s hs y)).add (ht.smul (hk.2 s hs y))

private theorem verticalRate {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [MulAction G Y.carrier]
    (ha : ActionHol E Y.model G Y.carrier) {p : B.carrier → E}
    (hp : BaseHol B U p) :
    VerticalHol B Y U (fun s y => rate E Y.model G Y.carrier y (p s)) := by
  constructor
  · intro s hs y
    change rate E Y.model G Y.carrier y (p s) = 0
    rw [hp.1 s hs, map_zero]
  · intro s hs y
    obtain ⟨W, ho, hw, hf⟩ := ha.2 (1 : G) y y (by
      rw [one_smul]
      exact mem_chart_source Y.model y)
    have hc : ContDiffOn ℂ ⊤ (actionAt E Y.model G Y.carrier y) W := hf
    have hd : ContDiffAt ℂ 1 (fderiv ℂ (actionAt E Y.model G Y.carrier y)) 0 :=
      (hc.contDiffAt (ho.mem_nhds hw)).fderiv_right (by simp)
    let j : B.model × Y.model → E × Y.model := fun z => (0, z.2)
    have dj : DifferentiableAt ℂ j 0 := by
      unfold j
      fun_prop
    have df : DifferentiableAt ℂ (fun z : B.model × Y.model => z.1) 0 := by fun_prop
    have dz : DifferentiableAt ℂ (fun _ : B.model × Y.model => (0 : Y.model)) 0 := by
      fun_prop
    have dp₁ := diffThrough df (hp.2 s hs) rfl
    have dp : DifferentiableAt ℂ (fun z : B.model × Y.model =>
        (p (uncoord B.model s z.1), (0 : Y.model))) 0 := dp₁.prodMk dz
    have dcomp := diffThrough dj (hd.differentiableAt (by simp)) rfl
    have d : DifferentiableAt ℂ (fun z : B.model × Y.model =>
        fderiv ℂ (actionAt E Y.model G Y.carrier y) (j z)
          (p (uncoord B.model s z.1), 0)) 0 := dcomp.clm_apply dp
    have ew : ∀ᶠ z in 𝓝 (0 : B.model × Y.model), j z ∈ W :=
      dj.continuousAt (ho.mem_nhds hw)
    have cs : ContinuousAt (fun z : B.model × Y.model => z.2) 0 :=
      continuous_snd.continuousAt
    have cy : ContinuousAt (fun z : B.model × Y.model => uncoord Y.model y z.2) 0 := by
      have c := continuousComp (f := fun z : B.model × Y.model => z.2)
        (g := uncoord Y.model y) cs (backContinuous Y.model y)
      exact c
    have ey : (fun z : B.model × Y.model => uncoord Y.model y z.2) 0 = y :=
      backZero Y.model y
    apply d.congr_of_eventuallyEq
    filter_upwards [ew, nearSource Y.model cy ey] with z hz hy
    exact rateNear ha y z.2 hy
      ((hc.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz))
      (p (uncoord B.model s z.1))

end HolomorphicCoefficients

section LinearAlgebra

variable {E A V Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem liftLinear [FiniteDimensional ℂ A]
    (R : Y → E →L[ℂ] V) (S : Y → A →L[ℂ] V)
    (h : ∀ a, ∃ x, ∀ y, R y x = S y a) :
    ∃ l : A →L[ℂ] E, ∀ a y, R y (l a) = S y a := by
  classical
  choose k hk using h
  let b := Module.finBasis ℂ A
  let l : A →ₗ[ℂ] E := b.constr ℂ (fun i => k (b i))
  refine ⟨l.toContinuousLinearMap, ?_⟩
  intro a y
  have e : (R y).toLinearMap.comp l = (S y).toLinearMap := by
    apply b.ext
    intro i
    change R y (l (b i)) = S y (b i)
    dsimp only [l]
    rw [Module.Basis.constr_basis]
    exact hk (b i) y
  exact DFunLike.congr_fun e a

def Separates (R : Y → A →L[ℂ] V) : Prop :=
  ∀ a b, (∀ y, R y a = R y b) → a = b

private theorem mixPair (r t : ℂ) (h : r + t = 1) (x : E) (a b : A) :
    (x, r • a + t • b) = r • (x, a) + t • (x, b) := by
  apply Prod.ext
  · change x = r • x + t • x
    rw [← add_smul, h, one_smul]
  · rfl

private theorem negMix (r t : ℂ) (a b : A) :
    -(r • a + t • b) = r • (-a) + t • (-b) := by
  simp only [smul_neg]
  abel

end LinearAlgebra

section Bundles

variable {R B G : ComplexManifold.{u}} [Group G.carrier]
  {ι : Type w} {P : PrincipalGeometry R B G}
  (F : PrincipalAtlas P ι) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]

abbrev Frame (s : B.carrier) := {i : ι // s ∈ F.U i}

private theorem frameExists (s : B.carrier) : Nonempty (Frame F s) := by
  obtain ⟨i, hi⟩ := F.cover s
  exact ⟨⟨i, hi⟩⟩

def edge {s : B.carrier} (i j : Frame F s) : G.carrier :=
  F.transition i.val j.val s

private theorem sigmaRead {s : B.carrier} (i j : Frame F s) :
    F.fiber i.val (F.sigma j.val s) = edge F i j := by
  have hp : P.projection.toFun (F.sigma i.val s) ∈ F.U i.val := by
    rw [(F.localFormsAndDescent.1 i.val s i.property).1]
    exact i.property
  have e : F.sigma j.val s = (P.right (edge F i j)).toFun (F.sigma i.val s) :=
    (F.localFormsAndDescent.2.1 i.val j.val s i.property j.property).1
  rw [e, F.act i.val (F.sigma i.val s) hp, F.fiberSigma i.val s i.property, one_mul]

private theorem edgeSelf {s : B.carrier} (i : Frame F s) : edge F i i = 1 :=
  (sigmaRead F i i).symm.trans (F.fiberSigma i.val s i.property)

private theorem edgeMul {s : B.carrier} (i j k : Frame F s) :
    edge F i k = edge F i j * edge F j k := by
  have hp : P.projection.toFun (F.sigma j.val s) ∈ F.U i.val := by
    rw [(F.localFormsAndDescent.1 j.val s j.property).1]
    exact i.property
  have e : F.sigma k.val s = (P.right (edge F j k)).toFun (F.sigma j.val s) :=
    (F.localFormsAndDescent.2.1 j.val k.val s j.property k.property).1
  rw [← sigmaRead F i k, e, F.act i.val (F.sigma j.val s) hp, sigmaRead F i j]

private theorem readPoint {s : B.carrier} (i j : Frame F s) (g : G.carrier) :
    F.fiber i.val (F.point j.val (s, g)) = edge F i j * g := by
  have hp : P.projection.toFun (F.sigma j.val s) ∈ F.U i.val := by
    rw [(F.localFormsAndDescent.1 j.val s j.property).1]
    exact i.property
  have e := (F.localFormsAndDescent.1 j.val s j.property).2.2 g
  rw [e, F.act i.val (F.sigma j.val s) hp g, sigmaRead F i j]

/-- These coordinate identities use the balanced quotient of the given P. -/
def FrameAgreement : Prop :=
  ∀ (s : B.carrier) (i j : Frame F s) (g : G.carrier) (y : Y.carrier),
    MDifferentiableAt (MI B) (MI G) (F.transition i.val j.val) s ∧
    F.fiber i.val (F.point j.val (s, g)) = edge F i j * g ∧
    AssociatedLiftChartChange.bundleQ P Y (F.point j.val (s, g), y) =
      AssociatedLiftChartChange.bundleQ P Y (F.sigma j.val s, g • y)

private theorem frameAgreement : FrameAgreement F Y := by
  intro s i j g y
  refine ⟨(F.localFormsAndDescent.2.1 i.val j.val s i.property j.property).2,
    readPoint F i j g, ?_⟩
  symm
  apply Quot.sound
  exact ⟨g, (F.localFormsAndDescent.1 j.val s j.property).2.2 g, rfl⟩

variable {K : Type*} [Group K] (q : G.carrier →* K)

/-- Principal fibers glued by q(gᵢⱼ). Their dependent sum is the total
    space in principal product coordinates. -/
abbrev PrincipalFiber (s : B.carrier) :=
  {p : Frame F s → K // Nonempty (Frame F s) ∧
    ∀ i j, p i = q (edge F i j) * p j}

/-- The associated fiber glued by the original action of gᵢⱼ. -/
abbrev AssociatedFiber (s : B.carrier) :=
  {p : Frame F s → Y.carrier // Nonempty (Frame F s) ∧
    ∀ i j, p i = edge F i j • p j}

abbrev OverPoint (D : PrincipalGeometry R B G) (s : B.carrier) :=
  {x : R.carrier // D.projection.toFun x = s}

private theorem pointRead {s : B.carrier} (i : Frame F s) (x : OverPoint P s) :
    F.point i.val (s, F.fiber i.val x.val) = x.val := by
  have hx : P.projection.toFun x.val ∈ F.U i.val := by
    rw [x.property]
    exact i.property
  have e := F.pointBack i.val x.val hx
  rw [x.property] at e
  exact e

/-- Coordinates of an actual point in the original principal fiber. -/
def pointCoordinates (s : B.carrier) (x : OverPoint P s) :
    PrincipalFiber F (MonoidHom.id G.carrier) s :=
  ⟨fun i => F.fiber i.val x.val, frameExists F s, by
    intro i j
    change F.fiber i.val x.val = edge F i j * F.fiber j.val x.val
    exact (congrArg (F.fiber i.val) (pointRead F j x)).symm.trans
      (readPoint F i j (F.fiber j.val x.val))⟩

private theorem pointCoordinatesBijective (s : B.carrier) :
    Function.Bijective (pointCoordinates F s) := by
  constructor
  · intro x z h
    obtain ⟨i⟩ := frameExists F s
    have e : F.fiber i.val x.val = F.fiber i.val z.val :=
      congrArg (fun p : PrincipalFiber F (MonoidHom.id G.carrier) s => p.val i) h
    apply Subtype.ext
    exact (pointRead F i x).symm.trans
      ((congrArg (fun g => F.point i.val (s, g)) e).trans (pointRead F i z))
  · intro p
    obtain ⟨j⟩ := p.property.1
    let x : OverPoint P s :=
      ⟨F.point j.val (s, p.val j), F.over j.val (s, p.val j) j.property⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext i
    exact (readPoint F i j (p.val j)).trans (p.property.2 i j).symm

/-- Original principal coordinates are realized by points of P.
    Associated coordinates give a common balanced-product class. -/
def RealizesFibers : Prop :=
  (∀ (s : B.carrier) (p : PrincipalFiber F (MonoidHom.id G.carrier) s),
    ∃ x : R.carrier, P.projection.toFun x = s ∧
      (∀ i : Frame F s, F.fiber i.val x = p.val i) ∧
      ∀ (i : Frame F s) (y : Y.carrier),
        AssociatedLiftChartChange.bundleQ P Y (x, y) =
          AssociatedLiftChartChange.bundleQ P Y (F.sigma i.val s, p.val i • y)) ∧
  ∀ (s : B.carrier) (p : AssociatedFiber F Y s),
    ∃! z : Quot (AssociatedLiftChartChange.balanced P Y),
      ∀ i : Frame F s,
        AssociatedLiftChartChange.bundleQ P Y (F.sigma i.val s, p.val i) = z

private theorem realizesFibers : RealizesFibers F Y := by
  constructor
  · intro s p
    obtain ⟨j⟩ := p.property.1
    refine ⟨F.point j.val (s, p.val j), F.over j.val (s, p.val j) j.property, ?_, ?_⟩
    · intro i
      exact (readPoint F i j (p.val j)).trans (p.property.2 i j).symm
    · intro i y
      have e : p.val i = edge F i j * p.val j := p.property.2 i j
      refine (frameAgreement F Y s i j (p.val j) y).2.2.trans ?_
      rw [e, mul_smul]
      symm
      apply Quot.sound
      exact ⟨edge F i j,
        (F.localFormsAndDescent.2.1 i.val j.val s i.property j.property).1, rfl⟩
  · intro s p
    obtain ⟨j⟩ := p.property.1
    refine ⟨AssociatedLiftChartChange.bundleQ P Y (F.sigma j.val s, p.val j), ?_, ?_⟩
    · intro i
      rw [p.property.2 i j]
      apply Quot.sound
      exact ⟨edge F i j,
        (F.localFormsAndDescent.2.1 i.val j.val s i.property j.property).1, rfl⟩
    · intro z hz
      exact (hz j).symm

def principalChart {s : B.carrier} (i : Frame F s) : PrincipalFiber F q s ≃ K where
  toFun p := p.val i
  invFun a := ⟨fun j => q (edge F j i) * a, ⟨i⟩, by
    intro j k
    change q (edge F j i) * a = q (edge F j k) * (q (edge F k i) * a)
    rw [edgeMul F j k i, map_mul, mul_assoc]⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    exact (p.property.2 j i).symm
  right_inv a := by
    change q (edge F i i) * a = a
    rw [edgeSelf, map_one, one_mul]

def associatedChart {s : B.carrier} (i : Frame F s) : AssociatedFiber F Y s ≃ Y.carrier where
  toFun p := p.val i
  invFun a := ⟨fun j => edge F j i • a, ⟨i⟩, by
    intro j k
    change edge F j i • a = edge F j k • (edge F k i • a)
    rw [edgeMul F j k i, mul_smul]⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    exact (p.property.2 j i).symm
  right_inv a := by
    change edge F i i • a = a
    rw [edgeSelf, one_smul]

private theorem rightDifference {s : B.carrier} (p p' : PrincipalFiber F q s)
    (i j : Frame F s) :
    p'.val j = p.val j * ((p.val i)⁻¹ * p'.val i) := by
  rw [p.property.2 j i, mul_assoc, mul_inv_cancel_left]
  exact p'.property.2 j i

def projectFiber (s : B.carrier)
    (p : PrincipalFiber F (MonoidHom.id G.carrier) s) : PrincipalFiber F q s :=
  ⟨fun i => q (p.val i), p.property.1, by
    intro i j
    have h : p.val i = edge F i j * p.val j := p.property.2 i j
    exact (congrArg q h).trans (map_mul q _ _)⟩

/-- The fibers of the projection are exactly the right N-orbits. -/
def IsReduction (N : Subgroup G.carrier) : Prop :=
  ∀ s : B.carrier, Function.Surjective (projectFiber F q s) ∧
    ∀ p p' : PrincipalFiber F (MonoidHom.id G.carrier) s,
      projectFiber F q s p = projectFiber F q s p' ↔
        ∃ n ∈ N, ∀ i, p'.val i = p.val i * n

private theorem reduction (N : Subgroup G.carrier) (hs : Function.Surjective q)
    (hk : ∀ g, q g = 1 ↔ g ∈ N) : IsReduction F q N := by
  intro s
  constructor
  · intro p
    obtain ⟨i⟩ := p.property.1
    obtain ⟨g, hg⟩ := hs (p.val i)
    refine ⟨(principalChart F (MonoidHom.id G.carrier) i).symm g, ?_⟩
    apply (principalChart F q i).injective
    change q (edge F i i * g) = p.val i
    rw [edgeSelf, one_mul, hg]
  · intro p p'
    constructor
    · intro e
      obtain ⟨i⟩ := p.property.1
      have ei : q (p.val i) = q (p'.val i) :=
        congrArg (fun z : PrincipalFiber F q s => z.val i) e
      refine ⟨(p.val i)⁻¹ * p'.val i, (hk _).mp ?_,
        rightDifference F (MonoidHom.id G.carrier) p p' i⟩
      rw [map_mul, map_inv, ei, inv_mul_cancel]
    · rintro ⟨n, hn, e⟩
      apply Subtype.ext
      funext i
      change q (p.val i) = q (p'.val i)
      rw [e i, map_mul, (hk n).mpr hn, mul_one]

/-- The effective projection on actual points of P. -/
def fromPrincipal (s : B.carrier) (x : OverPoint P s) : PrincipalFiber F q s :=
  projectFiber F q s (pointCoordinates F s x)

def QuotientOfPrincipal (N : Subgroup G.carrier) : Prop :=
  ∀ s : B.carrier, Function.Surjective (fromPrincipal F q s) ∧
    ∀ x z : OverPoint P s,
      fromPrincipal F q s x = fromPrincipal F q s z ↔
        ∃ n ∈ N, ∀ i : Frame F s,
          z.val = F.point i.val (s, F.fiber i.val x.val * n)

private theorem quotientOfPrincipal (N : Subgroup G.carrier)
    (hr : IsReduction F q N) : QuotientOfPrincipal F q N := by
  intro s
  constructor
  · intro z
    obtain ⟨p, hp⟩ := (hr s).1 z
    obtain ⟨x, hx⟩ := (pointCoordinatesBijective F s).2 p
    refine ⟨x, ?_⟩
    unfold fromPrincipal
    rw [hx, hp]
  · intro x z
    unfold fromPrincipal
    rw [(hr s).2 (pointCoordinates F s x) (pointCoordinates F s z)]
    constructor
    · rintro ⟨n, hn, e⟩
      refine ⟨n, hn, ?_⟩
      intro i
      have hi : F.fiber i.val z.val = F.fiber i.val x.val * n := e i
      rw [← hi]
      exact (pointRead F i z).symm
    · rintro ⟨n, hn, e⟩
      refine ⟨n, hn, ?_⟩
      intro i
      exact (congrArg (F.fiber i.val) (e i)).trans
        (F.fiberPoint i.val (s, F.fiber i.val x.val * n) i.property)

variable [MulAction K Y.carrier]

def associateFiber (hd : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y)
    (s : B.carrier) (z : PrincipalFiber F q s × Y.carrier) : AssociatedFiber F Y s :=
  ⟨fun i => z.1.val i • z.2, z.1.property.1, by
    intro i j
    change z.1.val i • z.2 = edge F i j • (z.1.val j • z.2)
    rw [z.1.property.2 i j, mul_smul, hd]⟩

/-- The balanced-product projection is onto and identifies exactly
    the pairs related by (pk,y) ∼ (p,k • y). -/
def IsAssociated (hd : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y) : Prop :=
  ∀ s : B.carrier, Function.Surjective (associateFiber F Y q hd s) ∧
    ∀ z z' : PrincipalFiber F q s × Y.carrier,
      associateFiber F Y q hd s z = associateFiber F Y q hd s z' ↔
        ∃ k : K, (∀ i, z'.1.val i = z.1.val i * k) ∧ z.2 = k • z'.2

private theorem associated (hd : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y) :
    IsAssociated F Y q hd := by
  intro s
  constructor
  · intro p
    obtain ⟨i⟩ := p.property.1
    refine ⟨((principalChart F q i).symm 1, p.val i), ?_⟩
    apply (associatedChart F Y i).injective
    change (q (edge F i i) * 1) • p.val i = p.val i
    rw [edgeSelf, map_one, one_mul, one_smul]
  · intro z z'
    constructor
    · intro e
      obtain ⟨i⟩ := z.1.property.1
      have ei : z.1.val i • z.2 = z'.1.val i • z'.2 :=
        congrArg (fun p : AssociatedFiber F Y s => p.val i) e
      refine ⟨(z.1.val i)⁻¹ * z'.1.val i, rightDifference F q z.1 z'.1 i, ?_⟩
      rw [mul_smul, ← ei, inv_smul_smul]
    · rintro ⟨k, hk, hy⟩
      apply Subtype.ext
      funext i
      change z.1.val i • z.2 = z'.1.val i • z'.2
      rw [hk i, mul_smul, hy]

private theorem samePoint (hd : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y)
    (s : B.carrier) (p : PrincipalFiber F (MonoidHom.id G.carrier) s) (y : Y.carrier) :
    associateFiber F Y q hd s (projectFiber F q s p, y) =
      associateFiber F Y (MonoidHom.id G.carrier) (fun _ _ => rfl) s (p, y) := by
  apply Subtype.ext
  funext i
  exact hd (p.val i) y

private theorem coversBalancedProduct :
    ∀ z : Quot (AssociatedLiftChartChange.balanced P Y),
      ∃ (s : B.carrier) (p : AssociatedFiber F Y s),
        ∀ i : Frame F s,
          AssociatedLiftChartChange.bundleQ P Y (F.sigma i.val s, p.val i) = z := by
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, y⟩
  let s := P.projection.toFun x
  let a : OverPoint P s := ⟨x, rfl⟩
  let p := pointCoordinates F s a
  refine ⟨s, associateFiber F Y (MonoidHom.id G.carrier) (fun _ _ => rfl) s (p, y), ?_⟩
  intro i
  change AssociatedLiftChartChange.bundleQ P Y (F.sigma i.val s, F.fiber i.val x • y) =
    AssociatedLiftChartChange.bundleQ P Y (x, y)
  apply Quot.sound
  exact ⟨F.fiber i.val x, (pointRead F i a).symm.trans
    ((F.localFormsAndDescent.1 i.val s i.property).2.2 (F.fiber i.val x)), rfl⟩

end Bundles

section Affinity

variable {M N : Type*} [Add M] [SMul ℂ M] [Add N] [SMul ℂ N]
  {p : M → Prop} {q : N → Prop}

/-- Preservation of complex affine combinations together with closure
    of the source under those combinations. -/
def KeepsMix (L : Subtype p → Subtype q) : Prop :=
  ∀ (a b : Subtype p) (r t : ℂ), r + t = 1 →
    ∃ c : Subtype p, c.val = r • a.val + t • b.val ∧
      (L c).val = r • (L a).val + t • (L b).val

def HasAffineInverse (L : Subtype p → Subtype q) : Prop :=
  ∃ J : Subtype q → Subtype p,
    Function.LeftInverse J L ∧ Function.RightInverse J L ∧ KeepsMix J

private theorem affineInverse (L : Subtype p → Subtype q) (h : KeepsMix L)
    (hb : Function.Bijective L) : HasAffineInverse L := by
  classical
  choose J hJ using hb.2
  have hl : Function.LeftInverse J L := fun a => hb.1 (hJ (L a))
  refine ⟨J, hl, hJ, ?_⟩
  intro a b r t hrt
  obtain ⟨c, hc, he⟩ := h (J a) (J b) r t hrt
  refine ⟨L c, ?_, ?_⟩
  · rw [hJ a, hJ b] at he
    exact he
  · rw [hl c]
    exact hc

end Affinity

section Graphs

variable {R B G : ComplexManifold.{u}} [Group G.carrier]
  {ι : Type w} {P : PrincipalGeometry R B G}
  (F : PrincipalAtlas P ι) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]
  (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace A K]

/-- Refine the principal frames by base coordinate domains. This permits
    testing a one-form on fixed coordinate vectors throughout a patch. -/
def patch (i : ι × B.carrier) : Set B.carrier :=
  F.U i.1 ∩ (chartAt B.model i.2).source

private theorem patchOpen (i : ι × B.carrier) : IsOpen (patch F i) :=
  (AssociatedLiftChartChange.domain_open F i.1).inter (chartAt B.model i.2).open_source

private theorem patchCover (s : B.carrier) : ∃ i : ι × B.carrier, s ∈ patch F i := by
  obtain ⟨i, hi⟩ := F.cover s
  exact ⟨(i, s), hi, mem_chart_source B.model s⟩

def transition (i j : ι × B.carrier) (s : B.carrier) : G.carrier :=
  F.transition i.1 j.1 s

def transitionD (i j : ι × B.carrier) (s : B.carrier) : B.model →L[ℂ] G.model :=
  modelD B G (F.transition i.1 j.1) s

abbrev Forms (_F : PrincipalAtlas P ι) (D : Type*)
    [NormedAddCommGroup D] [NormedSpace ℂ D] :=
  (ι × B.carrier) → B.carrier → B.model →L[ℂ] D

abbrev Slopes (_F : PrincipalAtlas P ι) (Z : ComplexManifold.{u}) :=
  (ι × B.carrier) → B.carrier → Z.carrier → B.model →L[ℂ] Z.model

/-- Holomorphic principal connection forms. The vertical component of
    the horizontal graph at the identity is -a. Right translation gives
    the graph elsewhere. The second clause is the differential of the
    transition followed by translation back to the identity. -/
def PrincipalRule (q : G.carrier →* K) (a : Forms F A) : Prop :=
  (∀ i v, BaseHol B (patch F i) (fun s => a i s v)) ∧
  ∀ i j s, s ∈ patch F i → s ∈ patch F j → ∀ v : B.model,
    gaugeD G.model A q (transition F i j s)
      (transitionD F i j s v, -(a j s (reframe B.model j.2 s v))) =
      -(a i s (reframe B.model i.2 s v))

abbrev PrincipalConnections (q : G.carrier →* K) :=
  {a : Forms F A // PrincipalRule F A q a}

/-- The equivariant horizontal graph in a principal product frame. -/
def principalHorizontal (q : G.carrier →* K) (a : PrincipalConnections F A q)
    (i : ι × B.carrier) (s : B.carrier) (k : K) :
    B.model →L[ℂ] (B.model × A) :=
  (ContinuousLinearMap.id ℂ B.model).prod
    ((rightD A K k).comp ((-(a.val i s)).comp (reframe B.model i.2 s)))

/-- Holomorphic splittings in the product charts of the associated
    bundle. The overlap equation differentiates (s,y) ↦ (s,gᵢⱼ(s) • y). -/
def SplittingRule (z : Slopes F Y) : Prop :=
  (∀ i v, VerticalHol B Y (patch F i) (fun s y => z i s y v)) ∧
  ∀ i j s, s ∈ patch F i → s ∈ patch F j → ∀ (y : Y.carrier) (v : B.model),
    actD G.model Y.model G.carrier Y.carrier (transition F i j s) y
      (transitionD F i j s v, z j s y (reframe B.model j.2 s v)) =
      z i s (transition F i j s • y) (reframe B.model i.2 s v)

abbrev HolomorphicSplittings := {z : Slopes F Y // SplittingRule F Y z}

def horizontal (D : HolomorphicSplittings F Y) (i : ι × B.carrier)
    (s : B.carrier) (y : Y.carrier) : B.model →L[ℂ] (B.model × Y.model) :=
  (ContinuousLinearMap.id ℂ B.model).prod
    ((D.val i s y).comp (reframe B.model i.2 s))

def changeTangent (i j : ι × B.carrier) (s : B.carrier) (y : Y.carrier)
    (v : B.model × Y.model) : B.model × Y.model :=
  (v.1, actD G.model Y.model G.carrier Y.carrier (transition F i j s) y
    (transitionD F i j s v.1, v.2))

def Splits (D : HolomorphicSplittings F Y) : Prop :=
  (∀ i s y v, (horizontal F Y D i s y v).1 = v) ∧
  ∀ i j s, s ∈ patch F i → s ∈ patch F j → ∀ (y : Y.carrier) (v : B.model),
    changeTangent F Y i j s y (horizontal F Y D j s y v) =
      horizontal F Y D i s (transition F i j s • y) v

private theorem graphSplits (D : HolomorphicSplittings F Y) : Splits F Y D := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro i j s hi hj y v
  exact Prod.ext rfl (D.property.2 i j s hi hj y v)

private theorem principalMix (q : G.carrier →* K) {a b : Forms F A}
    (ha : PrincipalRule F A q a) (hb : PrincipalRule F A q b)
    (r t : ℂ) (hrt : r + t = 1) : PrincipalRule F A q (r • a + t • b) := by
  constructor
  · intro i v
    exact baseMix (ha.1 i v) (hb.1 i v) r t
  · intro i j s hi hj v
    change gaugeD G.model A q (transition F i j s)
        (transitionD F i j s v,
          -(r • a j s (reframe B.model j.2 s v) + t • b j s (reframe B.model j.2 s v))) =
      -(r • a i s (reframe B.model i.2 s v) + t • b i s (reframe B.model i.2 s v))
    simp only [negMix]
    rw [mixPair r t hrt, map_add, map_smul, map_smul,
      ha.2 i j s hi hj v, hb.2 i j s hi hj v]

private theorem splittingMix {a b : Slopes F Y} (ha : SplittingRule F Y a)
    (hb : SplittingRule F Y b) (r t : ℂ) (hrt : r + t = 1) :
    SplittingRule F Y (r • a + t • b) := by
  constructor
  · intro i v
    exact verticalMix (ha.1 i v) (hb.1 i v) r t
  · intro i j s hi hj y v
    change actD G.model Y.model G.carrier Y.carrier (transition F i j s) y
        (transitionD F i j s v,
          r • a j s y (reframe B.model j.2 s v) + t • b j s y (reframe B.model j.2 s v)) =
      r • a i s (transition F i j s • y) (reframe B.model i.2 s v) +
      t • b i s (transition F i j s • y) (reframe B.model i.2 s v)
    rw [mixPair r t hrt, map_add, map_smul, map_smul,
      ha.2 i j s hi hj y v, hb.2 i j s hi hj y v]

variable [MulAction K Y.carrier]

/-- The sheaf morphism induced by the infinitesimal action, tested on
    every open subset of every frame domain. In these frames the source
    consists of holomorphic Lie-algebra-valued functions and the target
    consists of holomorphic vertical fields over U × Y. -/
def TauIso (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace A H]
    [MulAction H Y.carrier] : Prop :=
  ∀ (i : ι × B.carrier) (U : Set B.carrier), IsOpen U → U ⊆ patch F i →
    ∀ p : B.carrier → Y.carrier → Y.model, VerticalHol B Y U p →
      ∃! a : B.carrier → A, BaseHol B U a ∧
        ∀ s y, rate A Y.model H Y.carrier y (a s) = p s y

def induced (_q : G.carrier →* K) (a : Forms F A) : Slopes F Y :=
  fun i s y => (rate A Y.model K Y.carrier y).comp (-(a i s))

/-- The associated construction satisfies the affine law and the signed
    infinitesimal-action formula. Its graph is the quotient differential
    of the principal horizontal graph at every representative. -/
def IsConstruction (q : G.carrier →* K)
    (L : PrincipalConnections F A q → HolomorphicSplittings F Y) : Prop :=
  KeepsMix L ∧ (∀ a, (L a).val = induced F Y A q a.val) ∧
    (∀ (a : PrincipalConnections F A q) i s y v,
      (L a).val i s y v = actD A Y.model K Y.carrier 1 y (-(a.val i s v), 0)) ∧
    (∀ (a : PrincipalConnections F A q) i s (k : K) y v,
      (L a).val i s (k • y) v = actD A Y.model K Y.carrier k y
        (rightD A K k (-(a.val i s v)), 0)) ∧
    (∀ (U : Set B.carrier) (p : B.carrier → A), BaseHol B U p →
      VerticalHol B Y U (fun s y => rate A Y.model K Y.carrier y (p s))) ∧
    ∀ (a : PrincipalConnections F A q) (i : ι × B.carrier) (s : B.carrier)
        (k : K) (y : Y.carrier) (v : B.model),
      let w := principalHorizontal F A q a i s k v
      horizontal F Y (L a) i s (k • y) v =
        (w.1, actD A Y.model K Y.carrier k y (w.2, 0))

private def Intertwines (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (D : Type*)
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace D H]
    [MulAction H Y.carrier] (q : G.carrier →* H) : Prop :=
  ∀ (g : G.carrier) (y : Y.carrier) (v : G.model) (a : D),
    actD G.model Y.model G.carrier Y.carrier g y (v, rate D Y.model H Y.carrier y a) =
      rate D Y.model H Y.carrier (g • y) (gaugeD G.model D q g (v, a))

private theorem buildMap (q : G.carrier →* K)
    (hm : OrbitTest.HolomorphicPair A A A (fun a b : K => a * b))
    (ha : OrbitTest.HolomorphicPair A Y.model Y.model (fun (k : K) (y : Y.carrier) => k • y))
    (hc : Intertwines G Y A q)
    (hh : ∀ (U : Set B.carrier) (p : B.carrier → A), BaseHol B U p →
      VerticalHol B Y U (fun s y => rate A Y.model K Y.carrier y (p s))) :
    ∃ L : PrincipalConnections F A q → HolomorphicSplittings F Y,
      IsConstruction F Y A q L := by
  have good (a : PrincipalConnections F A q) :
      SplittingRule F Y (induced F Y A q a.val) := by
    constructor
    · intro i v
      exact hh (patch F i) (fun s => -(a.val i s v)) (negHol (a.property.1 i v))
    · intro i j s hi hj y v
      change actD G.model Y.model G.carrier Y.carrier (transition F i j s) y
        (transitionD F i j s v, rate A Y.model K Y.carrier y
          (-(a.val j s (reframe B.model j.2 s v)))) =
        rate A Y.model K Y.carrier (transition F i j s • y)
          (-(a.val i s (reframe B.model i.2 s v)))
      rw [hc _ _ _ _, a.property.2 i j s hi hj v]
  let L : PrincipalConnections F A q → HolomorphicSplittings F Y :=
    fun a => ⟨induced F Y A q a.val, good a⟩
  refine ⟨L, ?_, fun _ => rfl, ?_, ?_, hh, ?_⟩
  · intro a b r t hrt
    refine ⟨⟨r • a.val + t • b.val,
      principalMix F A q a.property b.property r t hrt⟩, rfl, ?_⟩
    funext i s y
    apply ContinuousLinearMap.ext
    intro v
    change rate A Y.model K Y.carrier y (-(r • a.val i s v + t • b.val i s v)) =
      r • rate A Y.model K Y.carrier y (-(a.val i s v)) +
      t • rate A Y.model K Y.carrier y (-(b.val i s v))
    rw [negMix, map_add, map_smul, map_smul]
  · intro a i s y v
    exact (actD_identity ha y (-(a.val i s v))).symm
  · intro a i s k y v
    exact (actD_right hm ha k y (-(a.val i s v))).symm
  · intro a i s k y v
    exact Prod.ext rfl
      (actD_right hm ha k y (-(a.val i s (reframe B.model i.2 s v)))).symm

private theorem injectiveMap (q : G.carrier →* K)
    (L : PrincipalConnections F A q → HolomorphicSplittings F Y)
    (hL : IsConstruction F Y A q L)
    (hs : Separates (rate A Y.model K Y.carrier)) : Function.Injective L := by
  intro a b h
  have e := congrArg (fun z : HolomorphicSplittings F Y => z.val) h
  rw [hL.2.1 a, hL.2.1 b] at e
  apply Subtype.ext
  funext i s
  apply ContinuousLinearMap.ext
  intro v
  apply neg_inj.mp
  apply hs
  intro y
  exact DFunLike.congr_fun (congrFun (congrFun (congrFun e i) s) y) v

/-- Recover the local form using the infinitesimal-action sheaf
    isomorphism. Separation gives linearity in the base vector and the
    principal overlap equation, so the recovered forms glue globally. -/
private theorem surjectiveMap [FiniteDimensional ℂ B.model]
    (q : G.carrier →* K)
    (L : PrincipalConnections F A q → HolomorphicSplittings F Y)
    (hL : IsConstruction F Y A q L)
    (hc : Intertwines G Y A q)
    (hs : Separates (rate A Y.model K Y.carrier))
    (ht : TauIso F Y A K) : Function.Surjective L := by
  classical
  intro D
  have recover (i : ι × B.carrier) (v : B.model) :
      ∃ p : B.carrier → A, BaseHol B (patch F i) p ∧
        ∀ s y, rate A Y.model K Y.carrier y (p s) = D.val i s y v :=
    (ht i (patch F i) (patchOpen F i) (Set.Subset.refl _)
      (fun s y => D.val i s y v) (D.property.1 i v)).exists
  choose p hp using recover
  let l (i : ι × B.carrier) (s : B.carrier) : B.model →ₗ[ℂ] A := {
    toFun := fun v => p i v s
    map_add' := by
      intro v w
      apply hs
      intro y
      simp only [(hp i (v + w)).2 s y, (hp i v).2 s y, (hp i w).2 s y, map_add]
    map_smul' := by
      intro r v
      change p i (r • v) s = r • p i v s
      apply hs
      intro y
      simp only [(hp i (r • v)).2 s y, (hp i v).2 s y, map_smul]
  }
  let a : Forms F A := fun i s => -(l i s).toContinuousLinearMap
  have hv (i : ι × B.carrier) (s : B.carrier) (y : Y.carrier) (v : B.model) :
      rate A Y.model K Y.carrier y (-(a i s v)) = D.val i s y v := by
    change rate A Y.model K Y.carrier y (- -(p i v s)) = D.val i s y v
    rw [neg_neg]
    exact (hp i v).2 s y
  have ga : PrincipalRule F A q a := by
    constructor
    · intro i v
      exact negHol (hp i v).1
    · intro i j s hi hj v
      apply hs
      intro z
      obtain ⟨y, hy⟩ : ∃ y : Y.carrier, transition F i j s • y = z :=
        ⟨(transition F i j s)⁻¹ • z, smul_inv_smul _ _⟩
      rw [← hy, ← hc _ _ _ _, hv, hv]
      exact D.property.2 i j s hi hj y v
  refine ⟨⟨a, ga⟩, ?_⟩
  apply Subtype.ext
  rw [hL.2.1]
  funext i s y
  apply ContinuousLinearMap.ext
  intro v
  exact hv i s y v

end Graphs

/-- Li–Sheng, Corollary 3.2. The original principal bundle and its
    effective quotient give natural affine maps into the same space of
    holomorphic splittings. The effective map is injective. When the
    infinitesimal-action morphism of sheaves is an isomorphism, the
    effective map is bijective and has a two-sided affine inverse. -/
theorem associatedHolomorphicConnectionMaps
    {R B G : ComplexManifold.{u}} [Group G.carrier]
    {ι : Type w} {P : PrincipalGeometry R B G}
    (F : PrincipalAtlas P ι) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier]
    [FiniteDimensional ℂ B.model] [FiniteDimensional ℂ G.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ, G.model) 1 G.carrier]
    [IsManifold 𝓘(ℂ, Y.model) 1 Y.carrier]
    (hm : OrbitTest.HolomorphicPair G.model G.model G.model (fun a b : G.carrier => a * b))
    (hi : OrbitTest.ChartDiff G.model G.model (fun a : G.carrier => a⁻¹))
    (ha : ActionHol G.model Y.model G.carrier Y.carrier) :
    let N := CosetChart.ineffective G.carrier Y.carrier
    let A := Fin (Module.finrank ℂ G.model -
      Module.finrank ℂ ↥(OrbitTest.commonKernel G.model Y.model G.carrier Y.carrier 1)) → ℂ
    (∀ g : G.carrier, g ∈ N ↔ ∀ y : Y.carrier, g • y = y) ∧
    FrameAgreement F Y ∧ RealizesFibers F Y ∧
    (∀ s : B.carrier, Function.Bijective (pointCoordinates F s)) ∧
    (∀ z : Quot (AssociatedLiftChartChange.balanced P Y),
      ∃ (s : B.carrier) (p : AssociatedFiber F Y s),
        ∀ i : Frame F s,
          AssociatedLiftChartChange.bundleQ P Y (F.sigma i.val s, p.val i) = z) ∧
    (∀ s : B.carrier, ∃ i : ι × B.carrier, s ∈ patch F i) ∧
    (∀ D : HolomorphicSplittings F Y, Splits F Y D) ∧
    (∀ (D D' : HolomorphicSplittings F Y) (r t : ℂ), r + t = 1 →
      SplittingRule F Y (r • D.val + t • D'.val)) ∧
    IsAssociated F Y (MonoidHom.id G.carrier) (fun _ _ => rfl) ∧
    (∃ L : PrincipalConnections F G.model (MonoidHom.id G.carrier) →
        HolomorphicSplittings F Y,
      IsConstruction F Y G.model (MonoidHom.id G.carrier) L) ∧
    ∃ hn : N.Normal,
      letI : N.Normal := hn
      let K := G.carrier ⧸ N
      let q : G.carrier →* K := QuotientGroup.mk' N
      ∃ (C : ChartedSpace A K) (act : MulAction K Y.carrier),
        letI : ChartedSpace A K := C
        letI : MulAction K Y.carrier := act
        IsManifold 𝓘(ℂ, A) 1 K ∧ IsClosed (N : Set G.carrier) ∧
        IsTopologicalGroup K ∧ T2Space K ∧ IsOpenMap q ∧ Function.Surjective q ∧
        OrbitTest.HolomorphicPair A A A (fun a b : K => a * b) ∧
        OrbitTest.ChartDiff A A (fun a : K => a⁻¹) ∧ OrbitTest.ChartDiff G.model A q ∧
        OrbitTest.HolomorphicPair A Y.model Y.model (fun (k : K) (y : Y.carrier) => k • y) ∧
        (∀ k : K, (∀ y : Y.carrier, k • y = y) → k = 1) ∧
        ∃ hd : (∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y),
          IsReduction F q N ∧ QuotientOfPrincipal F q N ∧ IsAssociated F Y q hd ∧
          (∀ (s : B.carrier) (p : PrincipalFiber F (MonoidHom.id G.carrier) s)
              (y : Y.carrier),
            associateFiber F Y q hd s (projectFiber F q s p, y) =
              associateFiber F Y (MonoidHom.id G.carrier) (fun _ _ => rfl) s (p, y)) ∧
          ∃ L : PrincipalConnections F A q → HolomorphicSplittings F Y,
            IsConstruction F Y A q L ∧ Function.Injective L ∧
            (TauIso F Y A K → Function.Bijective L ∧ HasAffineInverse L) := by
  classical
  let N := CosetChart.ineffective G.carrier Y.carrier
  let A := Fin (Module.finrank ℂ G.model -
    Module.finrank ℂ ↥(OrbitTest.commonKernel G.model Y.model G.carrier Y.carrier 1)) → ℂ
  have hact := actionPair ha
  have hN : ∀ g : G.carrier, g ∈ N ↔ ∀ y : Y.carrier, g • y = y :=
    (effectiveQuotientInfinitesimalAction.{u, u, u, u, 0, 0, 0, 0}
      (E := G.model) (V := Y.model) (G := G.carrier) (Y := Y.carrier) hm hi hact).1
  have hid : OrbitTest.ChartDiff G.model G.model (MonoidHom.id G.carrier) :=
    ⟨continuous_id, fun g => roundD G.model g⟩
  have horig : Intertwines G Y G.model (MonoidHom.id G.carrier) :=
    actionChain (MonoidHom.id G.carrier) hact hact hm hid (fun _ _ => rfl)
  have original := buildMap F Y G.model (MonoidHom.id G.carrier) hm hact horig
    (fun _ _ h => verticalRate (B := B) (Y := Y) ha h)
  refine ⟨hN, frameAgreement F Y, realizesFibers F Y, pointCoordinatesBijective F,
    coversBalancedProduct F Y, patchCover F, graphSplits F Y, ?_,
    associated F Y (MonoidHom.id G.carrier) (fun _ _ => rfl), original, ?_⟩
  · intro D D' r t hrt
    exact splittingMix F Y D.property D'.property r t hrt
  obtain ⟨hn, hclosed, _, hopen, hsur, htop, ht2, _, C, act, hM,
    hLie, hq, _, hqd, hdesc, haction, _, hcomm, hfaithful⟩ :=
    holomorphicActionQuotientAtlas (E := G.model) (V := Y.model)
      (G := G.carrier) (Y := Y.carrier) ⟨hm, hi⟩ hact
  let _ : N.Normal := hn
  let K := G.carrier ⧸ N
  let q : G.carrier →* K := QuotientGroup.mk' N
  let _ : ChartedSpace A K := C
  let _ : MulAction K Y.carrier := act
  let _ : IsManifold 𝓘(ℂ, A) 1 K := hM
  have hmulK : OrbitTest.HolomorphicPair A A A (fun a b : K => a * b) := hLie.1
  have hinvK : OrbitTest.ChartDiff A A (fun a : K => a⁻¹) := hLie.2
  have hproj : OrbitTest.ChartDiff G.model A q := hq
  have hactK : OrbitTest.HolomorphicPair A Y.model Y.model
      (fun (k : K) (y : Y.carrier) => k • y) := haction
  have hd : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y := hdesc
  have hk (g : G.carrier) : q g = 1 ↔ g ∈ N := by
    change (g : G.carrier ⧸ N) = 1 ↔ g ∈ N
    rw [QuotientGroup.eq_one_iff]
  have effective : ∀ k : K, (∀ y : Y.carrier, k • y = y) → k = 1 := by
    intro k h
    obtain ⟨g, rfl⟩ := hsur k
    apply (hk g).mpr
    apply (hN g).mpr
    intro y
    exact (hd g y).symm.trans (h y)
  have sep : Separates (rate A Y.model K Y.carrier) := by
    intro a b h
    have e : OrbitTest.rho A Y.model K Y.carrier a =
        OrbitTest.rho A Y.model K Y.carrier b := by
      funext y
      exact ((rateRho hmulK hinvK hactK a y).symm.trans (h y)).trans
        (rateRho hmulK hinvK hactK b y)
    have hzero : a - b ∈ (OrbitTest.rho A Y.model K Y.carrier).ker := by
      change OrbitTest.rho A Y.model K Y.carrier (a - b) = 0
      rw [map_sub, e, sub_self]
    rw [hfaithful] at hzero
    simpa [sub_eq_zero] using hzero
  have lifting : ∀ a : A, ∃ v : G.model, ∀ y : Y.carrier,
      rate G.model Y.model G.carrier Y.carrier y v =
        rate A Y.model K Y.carrier y a := by
    intro a
    obtain ⟨v, hv⟩ := hqd (1 : G.carrier) a
    refine ⟨v, ?_⟩
    intro y
    rw [← hv, rateRho hm hi hact, rateRho hmulK hinvK hactK]
    exact (congrFun (DFunLike.congr_fun hcomm v) y).symm
  obtain ⟨l, hl⟩ := liftLinear (rate G.model Y.model G.carrier Y.carrier)
    (rate A Y.model K Y.carrier) lifting
  have hhol : ∀ (U : Set B.carrier) (p : B.carrier → A), BaseHol B U p →
      VerticalHol B Y U (fun s y => rate A Y.model K Y.carrier y (p s)) := by
    intro U p hp
    have hp' : BaseHol B U (fun s => l (p s)) := by
      constructor
      · intro s hs
        change l (p s) = 0
        rw [hp.1 s hs, map_zero]
      · intro s hs
        have dl : DifferentiableAt ℂ (fun a : A => l a)
            (p (uncoord B.model s 0)) := l.hasFDerivAt.differentiableAt
        have dc := diffThrough (hp.2 s hs) dl rfl
        exact dc
    have h := verticalRate (B := B) (Y := Y) ha hp'
    have he : (fun s y => rate G.model Y.model G.carrier Y.carrier y (l (p s))) =
        (fun s y => rate A Y.model K Y.carrier y (p s)) := by
      funext s y
      exact hl (p s) y
    rw [he] at h
    exact h
  have hchange : Intertwines G Y A q :=
    actionChain q hact hactK hmulK hproj hd
  obtain ⟨L, hL⟩ := buildMap F Y A q hmulK hactK hchange hhol
  have hinj := injectiveMap F Y A q L hL sep
  have hred := reduction F q N hsur hk
  refine ⟨hn, C, act, hM, hclosed, htop, ht2, hopen, hsur, hmulK, hinvK,
    hproj, hactK, effective, hd, hred, quotientOfPrincipal F q N hred,
    associated F Y q hd, samePoint F Y q hd, L, hL, hinj, ?_⟩
  intro ht
  have hb : Function.Bijective L :=
    ⟨hinj, surjectiveMap F Y A q L hL hchange sep ht⟩
  exact ⟨hb, affineInverse L hL.1 hb⟩

end NzLean.HolomorphicConnections.Corollary32

end
