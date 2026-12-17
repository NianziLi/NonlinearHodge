import ComplexFiberBundle.Algebra.LieGroups.InfinitesimalAction
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-
Li–Sheng, Holomorphic connections, Corollary 3.2, source line 1106.
This is the finite orbit differential argument in the proof of the
auxiliary infinitesimal-kernel assertion.

We use centered charts on the two complex manifolds. The model E at
one is Lie(G), and the model V at y represents the tangent space at y.
The exponential is needed only as a germ. We construct it by the local
ODE for the right-invariant field, using real time and complex tangent
maps. A finite set s indexes the product of s.card copies of Y, including
the empty product. The infinitesimal section is recorded by all its
values in the centered charts, which preserves its kernel.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs

namespace NzLean.HolomorphicConnections
namespace OrbitTest

section Charts

variable (E : Type*) [NormedAddCommGroup E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

def coord (x z : X) : E := chartAt E x z - chartAt E x x

def uncoord (x : X) (u : E) : X :=
  (chartAt E x).symm (u + chartAt E x x)

theorem uncoord_zero (x : X) : uncoord E x 0 = x := by
  unfold uncoord
  rw [zero_add, (chartAt E x).left_inv (mem_chart_source E x)]

theorem uncoord_coord (x : X) {z : X} (hz : z ∈ (chartAt E x).source) :
    uncoord E x (coord E x z) = z := by
  unfold uncoord coord
  rw [sub_add_cancel, (chartAt E x).left_inv hz]

private theorem shift_tendsto (x : X) :
    Tendsto (fun u : E => u + chartAt E x x) (𝓝 0) (𝓝 (chartAt E x x)) := by
  have h : Continuous (fun u : E => u + chartAt E x x) :=
    continuous_id.add continuous_const
  simpa only [zero_add] using h.tendsto (0 : E)

theorem uncoord_tendsto (x : X) : Tendsto (uncoord E x) (𝓝 0) (𝓝 x) := by
  have h : Tendsto (chartAt E x).symm (𝓝 (chartAt E x x))
      (𝓝 ((chartAt E x).symm (chartAt E x x))) :=
    (chartAt E x).symm.continuousAt
      ((chartAt E x).map_source (mem_chart_source E x))
  rw [(chartAt E x).left_inv (mem_chart_source E x)] at h
  exact h.comp (shift_tendsto E x)

theorem coord_uncoord (x : X) :
    (fun u : E => coord E x (uncoord E x u)) =ᶠ[𝓝 (0 : E)] id := by
  have h : ∀ᶠ u in 𝓝 (0 : E), u + chartAt E x x ∈ (chartAt E x).target :=
    (shift_tendsto E x) ((chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x)))
  refine h.mono ?_
  intro u hu
  change chartAt E x ((chartAt E x).symm (u + chartAt E x x)) - chartAt E x x = u
  rw [(chartAt E x).right_inv hu]
  simp

end Charts

section Differentials

variable (E V W : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace Z] [ChartedSpace W Z]

def localMap (f : X → Y) (x : X) (u : E) : V :=
  coord V (f x) (f (uncoord E x u))

def chartD (f : X → Y) (x : X) : E →ₗ[ℂ] V :=
  (fderiv ℂ (localMap E V f x) 0).toLinearMap

def ChartDiff (f : X → Y) : Prop :=
  Continuous f ∧ ∀ x, DifferentiableAt ℂ (localMap E V f x) 0

def jointCoords (a : X → Y → Z) (x : X) (y : Y) (p : E × V) : W :=
  coord W (a x y) (a (uncoord E x p.1) (uncoord V y p.2))

/-- Joint holomorphy in the centered product charts. -/
def HolomorphicPair (a : X → Y → Z) : Prop :=
  Continuous (fun p : X × Y => a p.1 p.2) ∧
  ∀ x y, ∃ U : Set (E × V), IsOpen U ∧ (0, 0) ∈ U ∧
    DifferentiableOn ℂ (jointCoords E V W a x y) U

omit [NormedSpace ℂ E] [NormedSpace ℂ V] in
theorem localMap_zero (f : X → Y) (x : X) : localMap E V f x 0 = 0 := by
  unfold localMap
  rw [uncoord_zero]
  exact sub_self _

theorem chartD_id (x : X) : chartD E E (id : X → X) x = LinearMap.id := by
  have h : localMap E E (id : X → X) x =ᶠ[𝓝 (0 : E)] id := coord_uncoord E x
  unfold chartD
  rw [h.fderiv_eq, (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).fderiv]
  rfl

omit [NormedSpace ℂ E] [NormedSpace ℂ V] [NormedSpace ℂ W] in
theorem first_slice (a : X → Y → Z) (x : X) (y : Y) :
    localMap E W (fun z => a z y) x =
      jointCoords E V W a x y ∘ (fun u : E => (u, (0 : V))) := by
  funext u
  simp only [localMap, Function.comp_apply, jointCoords, uncoord_zero]

variable {E V W}

theorem chartD_comp {f : X → Y} {k : Y → Z}
    (hf : ChartDiff E V f) (hk : ChartDiff V W k) (x : X) :
    chartD E W (k ∘ f) x = (chartD V W k (f x)).comp (chartD E V f x) := by
  have he : localMap E W (k ∘ f) x =ᶠ[𝓝 (0 : E)]
      (localMap V W k (f x) ∘ localMap E V f x) := by
    have ht : Tendsto (fun u : E => f (uncoord E x u)) (𝓝 0) (𝓝 (f x)) :=
      (hf.1.tendsto x).comp (uncoord_tendsto E x)
    have hu : ∀ᶠ u in 𝓝 (0 : E),
        f (uncoord E x u) ∈ (chartAt V (f x)).source :=
      ht ((chartAt V (f x)).open_source.mem_nhds (mem_chart_source V (f x)))
    refine hu.mono ?_
    intro u h
    simp only [localMap, Function.comp_apply, uncoord_coord V (f x) h]
  have dk : HasFDerivAt (localMap V W k (f x))
      (fderiv ℂ (localMap V W k (f x)) 0) (localMap E V f x 0) := by
    rw [localMap_zero]
    exact (hk.2 (f x)).hasFDerivAt
  have hd := dk.comp (0 : E) (hf.2 x).hasFDerivAt
  unfold chartD
  rw [he.fderiv_eq, hd.fderiv]
  rfl

theorem chartD_leftInverse {f : X → Y} {k : Y → X}
    (hf : ChartDiff E V f) (hk : ChartDiff V E k)
    (h : Function.LeftInverse k f) (x : X) :
    Function.LeftInverse (chartD V E k (f x)) (chartD E V f x) := by
  have he : k ∘ f = (id : X → X) := funext (fun z => h z)
  have hd := chartD_comp hf hk x
  rw [he, chartD_id] at hd
  intro v
  exact (congrArg (fun T : E →ₗ[ℂ] E => T v) hd).symm

theorem chartD_bijective {f : X → Y} {k : Y → X}
    (hf : ChartDiff E V f) (hk : ChartDiff V E k)
    (hl : Function.LeftInverse k f) (hr : Function.LeftInverse f k) (x : X) :
    Function.Bijective (chartD E V f x) := by
  refine ⟨(chartD_leftInverse hf hk hl x).injective, ?_⟩
  have h := chartD_leftInverse hk hf hr (f x)
  rw [hl x] at h
  intro v
  exact ⟨chartD V E k (f x) v, h v⟩

theorem pair_at {a : X → Y → Z} (ha : HolomorphicPair E V W a) (x : X) (y : Y) :
    DifferentiableAt ℂ (jointCoords E V W a x y) (0, 0) := by
  obtain ⟨U, ho, h0, hd⟩ := ha.2 x y
  exact hd.differentiableAt (ho.mem_nhds h0)

theorem firstHolo {a : X → Y → Z} (ha : HolomorphicPair E V W a) (y : Y) :
    ChartDiff E W (fun x => a x y) := by
  constructor
  · have hc : Continuous (fun x : X => (x, y)) := continuous_id.prodMk continuous_const
    exact ha.1.comp hc
  · intro x
    rw [first_slice E V W a x y]
    have hi : DifferentiableAt ℂ (fun u : E => (u, (0 : V))) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const (0 : V))
    exact (pair_at ha x y).comp (0 : E) hi

theorem secondHolo {a : X → Y → Z} (ha : HolomorphicPair E V W a) (x : X) :
    ChartDiff V W (fun y => a x y) := by
  constructor
  · have hc : Continuous (fun y : Y => (x, y)) := continuous_const.prodMk continuous_id
    exact ha.1.comp hc
  · intro y
    have he : localMap V W (fun z => a x z) y =
        jointCoords E V W a x y ∘ (fun u : V => ((0 : E), u)) := by
      funext u
      simp only [localMap, Function.comp_apply, jointCoords, uncoord_zero]
    rw [he]
    have hi : DifferentiableAt ℂ (fun u : V => ((0 : E), u)) 0 :=
      (differentiableAt_const (0 : E)).prodMk differentiableAt_id
    exact (pair_at ha x y).comp (0 : V) hi

/-- The first-variable derivative is the fundamental field of the
companion project's infinitesimal-action construction. -/
theorem fundamental_chartD {a : X → Y → Y} (ha : HolomorphicPair E V V a)
    (x : X) (y : Y) (ξ : E) :
    fundamental (jointCoords E V V a x y) 0 ξ = chartD E V (fun z => a z y) x ξ := by
  have hi : HasFDerivAt (fun u : E => (u, (0 : V)))
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] V)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_const (0 : V) (0 : E))
  have hd := (pair_at ha x y).hasFDerivAt.comp (0 : E) hi
  unfold chartD
  rw [first_slice E V V a x y, hd.fderiv]
  rfl

end Differentials

/-- Real-time differentiation with the canonical restricted scalar structure. -/
def HasRealDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ → E) (v : E) (t : ℝ) : Prop :=
  letI := NormedSpace.restrictScalars ℝ ℂ E
  HasDerivAt c v t

private theorem realTower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    letI := NormedSpace.restrictScalars ℝ ℂ E
    IsScalarTower ℝ ℂ E := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  constructor
  intro r a x
  change (r • a : ℂ) • x = (algebraMap ℝ ℂ r) • (a • x)
  rw [Algebra.smul_def r a, mul_smul]

/-- Picard–Lindelöf supplies a solution of the autonomous equation
on a neighborhood of the initial time. -/
private theorem shortFlow {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] {v : D → D} (hv : ContDiffAt ℝ 1 v (0 : D)) :
    ∃ c : ℝ → D, c 0 = 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (v (c t)) t := by
  obtain ⟨c, hc, hd⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  simp_rw [← Real.ball_eq_Ioo, ← Metric.eventually_nhds_iff_ball] at hd
  exact ⟨c, hc, hd⟩

section Exponential

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- In the identity chart this is the derivative in the first variable
of multiplication, hence the right-invariant field with initial value ξ. -/
def rightField (ξ z : E) : E :=
  fundamental (jointCoords E E E (fun (g h : G) => g * h) 1 1) z ξ

def IsExpPath (ξ : E) (c : ℝ → E) : Prop :=
  c 0 = 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), HasRealDerivAt c (rightField E G ξ (c t)) t

variable {E G}

theorem rightField_zero (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : rightField E G ξ 0 = ξ := by
  have h : (fun g : G => g * 1) = (id : G → G) := funext (fun g => mul_one g)
  unfold rightField
  rw [fundamental_chartD hm, h, chartD_id]
  rfl

theorem expPath_initial (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    {ξ : E} {c : ℝ → E} (hc : IsExpPath E G ξ c) : HasRealDerivAt c ξ 0 := by
  have h := hc.2.self_of_nhds
  rw [hc.1, rightField_zero hm] at h
  exact h

variable [FiniteDimensional ℂ E]

theorem rightField_smooth (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : ContDiffAt ℂ 1 (rightField E G ξ) 0 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  obtain ⟨U, ho, h0, hd⟩ := hm.2 1 1
  have h : ContDiffAt ℂ ⊤ (jointCoords E E E (fun (g k : G) => g * k) 1 1) (0, 0) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho hd).contDiffOn
      ho.uniqueDiffOn).contDiffAt (ho.mem_nhds h0)
  have hi : ContDiffAt ℂ 1 (fun z : E => ((0 : E), z)) 0 := by fun_prop
  have hx : ContDiffAt ℂ 1 (fun _ : E => (ξ, (0 : E))) 0 := by fun_prop
  exact ((h.fderiv_right (m := 1) le_top).comp (0 : E) hi).clm_apply hx

theorem expPath_exists (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : ∃ c : ℝ → E, IsExpPath E G ξ c := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ : IsScalarTower ℝ ℂ E := realTower E
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := rightField_smooth hm ξ
  have hr : ContDiffAt ℝ 1 (rightField E G ξ) 0 := h.restrict_scalars ℝ
  exact shortFlow hr

def expCoords (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : ℝ → E := Classical.choose (expPath_exists hm ξ)

theorem expCoords_spec (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : IsExpPath E G ξ (expCoords hm ξ) :=
  Classical.choose_spec (expPath_exists hm ξ)

/-- A representative of the germ t ↦ exp(tξ). -/
def expCurve (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) (t : ℝ) : G := uncoord E (1 : G) (expCoords hm ξ t)

theorem expCurve_zero (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : expCurve hm ξ 0 = 1 := by
  unfold expCurve
  rw [(expCoords_spec hm ξ).1, uncoord_zero]

theorem expCurve_chart (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ξ : E) : (fun t : ℝ => coord E (1 : G) (expCurve hm ξ t))
      =ᶠ[𝓝 (0 : ℝ)] expCoords hm ξ := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  have hd : HasDerivAt (expCoords hm ξ) ξ 0 :=
    expPath_initial hm (expCoords_spec hm ξ)
  have ht : Tendsto (expCoords hm ξ) (𝓝 (0 : ℝ)) (𝓝 (expCoords hm ξ 0)) :=
    hd.continuousAt
  rw [(expCoords_spec hm ξ).1] at ht
  have he : ∀ᶠ u in 𝓝 (0 : E), coord E (1 : G) (uncoord E (1 : G) u) = u :=
    coord_uncoord E (1 : G)
  exact ht.eventually he

end Exponential

section Action

variable (E V : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G Y : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]

def leftD (g : G) : E →ₗ[ℂ] E := chartD E E (fun h : G => g * h) 1

def orbitD (g : G) (y : Y) : E →ₗ[ℂ] V := chartD E V (fun h : G => h • y) g

def testMap (s : Finset Y) (g : G) (i : ↥s) : Y := g • i.val

/-- The actual finite evaluation map written in the product chart at F(g). -/
def testCoords (s : Finset Y) (g : G) (u : E) (i : ↥s) : V :=
  coord V (testMap s g i) (testMap s (uncoord E g u) i)

def testD (s : Finset Y) (g : G) : E →ₗ[ℂ] (↥s → V) :=
  (fderiv ℂ (testCoords E V s g) 0).toLinearMap

variable (G Y)

def commonKernel (g : G) : Submodule ℂ E :=
  ⨅ y : Y, LinearMap.ker (orbitD E V g y)

/-- The complex-linear infinitesimal action, with the section represented
by its values in the respective tangent charts. -/
def rho : E →ₗ[ℂ] (Y → V) :=
  LinearMap.pi fun y : Y =>
    ((fderiv ℂ (jointCoords E V V (fun (g : G) (z : Y) => g • z) 1 y) (0, 0)).comp
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] V))).toLinearMap

theorem mem_common (g : G) (v : E) :
    v ∈ commonKernel E V G Y g ↔ ∀ y : Y, orbitD E V g y v = 0 := by
  simp only [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker]

variable {E V G Y}

theorem rho_orbit (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (ξ : E) (y : Y) : rho E V G Y ξ y = orbitD E V (1 : G) y ξ :=
  fundamental_chartD ha (1 : G) y ξ

/-- The derivative formula holds for every local solution of the
exponential ODE, so the choice of representative has no effect. -/
theorem rho_expPath (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    {ξ : E} {c : ℝ → E} (hc : IsExpPath E G ξ c) (y : Y) :
    HasRealDerivAt (fun t : ℝ => coord V y (uncoord E (1 : G) (c t) • y))
      (rho E V G Y ξ y) 0 := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := NormedSpace.restrictScalars ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ E := realTower E
  let _ : IsScalarTower ℝ ℂ V := realTower V
  let f : E → V := localMap E V (fun g : G => g • y) (1 : G)
  have hf : DifferentiableAt ℂ f 0 := (firstHolo ha y).2 1
  have df : HasFDerivAt f ((fderiv ℂ f 0).restrictScalars ℝ) (c 0) := by
    rw [hc.1]
    exact hf.hasFDerivAt.restrictScalars ℝ
  have dc : HasDerivAt c ξ 0 := expPath_initial hm hc
  have hd : HasDerivAt
      (fun t : ℝ => coord V ((1 : G) • y) (uncoord E (1 : G) (c t) • y))
      (orbitD E V (1 : G) y ξ) 0 :=
    df.comp_hasDerivAt (0 : ℝ) dc
  rw [one_smul] at hd
  rw [rho_orbit ha]
  exact hd

theorem ker_rho (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    commonKernel E V G Y 1 = LinearMap.ker (rho E V G Y) := by
  apply Submodule.ext
  intro v
  rw [mem_common, LinearMap.mem_ker]
  constructor
  · intro h
    funext y
    exact (rho_orbit ha v y).trans (h y)
  · intro h y
    exact (rho_orbit ha v y).symm.trans (congrFun h y)

theorem testD_apply (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (s : Finset Y) (g : G) (v : E) (i : ↥s) :
    testD E V s g v i = orbitD E V g i.val v := by
  have hd : DifferentiableAt ℂ (testCoords E V s g) 0 := by
    apply differentiableAt_pi.mpr
    intro j
    exact (firstHolo ha j.val).2 g
  let P : (↥s → V) →L[ℂ] V := ContinuousLinearMap.proj i
  have hp : HasFDerivAt (localMap E V (fun h : G => h • i.val) g)
      (P.comp (fderiv ℂ (testCoords E V s g) 0)) (0 : E) :=
    P.hasFDerivAt.comp (0 : E) hd.hasFDerivAt
  unfold orbitD chartD
  rw [hp.fderiv]
  rfl

theorem mem_test_kernel (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (s : Finset Y) (g : G) (v : E) :
    v ∈ LinearMap.ker (testD E V s g) ↔ ∀ y ∈ s, orbitD E V g y v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y hy
    exact (testD_apply ha s g v ⟨y, hy⟩).symm.trans (congrFun h (⟨y, hy⟩ : ↥s))
  · intro h
    funext i
    exact (testD_apply ha s g v i).trans (h i.val i.property)

theorem left_bijective (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (g : G) : Function.Bijective (leftD E g) := by
  unfold leftD
  refine chartD_bijective (secondHolo hm g) (secondHolo hm g⁻¹) ?_ ?_ (1 : G)
  · intro z
    change g⁻¹ * (g * z) = z
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  · intro z
    change g * (g⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem move_injective (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (g : G) (y : Y) : Function.Injective (chartD V V (fun z : Y => g • z) y) := by
  have h : Function.LeftInverse (fun z : Y => g⁻¹ • z) (fun z : Y => g • z) := by
    intro z
    change g⁻¹ • (g • z) = z
    rw [← mul_smul, inv_mul_cancel, one_smul]
  exact (chartD_leftInverse (secondHolo ha g) (secondHolo ha g⁻¹) h y).injective

/-- Differentiate a_y ∘ L_g = (g • ·) ∘ a_y at one and cancel the
injective differential of the action by g. -/
theorem translated_zero (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (g : G) (y : Y) (v : E) :
    orbitD E V g y (leftD E g v) = 0 ↔ orbitD E V (1 : G) y v = 0 := by
  have he : ((fun a : G => a • y) ∘ (fun b : G => g * b)) =
      ((fun z : Y => g • z) ∘ (fun b : G => b • y)) :=
    funext (fun b => mul_smul g b y)
  have hd := chartD_comp (secondHolo hm g) (firstHolo ha y) (1 : G)
  rw [he, chartD_comp (firstHolo ha y) (secondHolo ha g) (1 : G)] at hd
  simp only [mul_one, one_smul] at hd
  have hv : orbitD E V g y (leftD E g v) =
      chartD V V (fun z : Y => g • z) y (orbitD E V (1 : G) y v) :=
    (congrArg (fun T : E →ₗ[ℂ] V => T v) hd).symm
  rw [hv]
  constructor
  · intro h
    apply move_injective ha g y
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

theorem translated_common (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) (g : G) :
    commonKernel E V G Y g = (commonKernel E V G Y 1).map (leftD E g) := by
  have hv (v : E) : leftD E g v ∈ commonKernel E V G Y g ↔
      v ∈ commonKernel E V G Y 1 := by
    simp only [mem_common, translated_zero hm ha]
  apply Submodule.ext
  intro w
  rw [Submodule.mem_map]
  constructor
  · intro hw
    obtain ⟨v, rfl⟩ := (left_bijective hm g).2 w
    exact ⟨v, (hv v).1 hw, rfl⟩
  · rintro ⟨v, h, rfl⟩
    exact (hv v).2 h

end Action

/-- Minimize the dimension of the intersection over finite selections.
Adjoining a point detecting a remaining vector would decrease this
minimum. The starting selection may be empty. -/
theorem selectFinite {A I : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (p : I → Submodule ℂ A) :
    ∃ s : Finset I, ∀ v : A, (∀ i ∈ s, v ∈ p i) ↔ ∀ i, v ∈ p i := by
  classical
  let Q : Finset I → Submodule ℂ A := fun s => ⨅ i ∈ s, p i
  have mem (s : Finset I) (v : A) : v ∈ Q s ↔ ∀ i ∈ s, v ∈ p i := by
    simp only [Q, Submodule.mem_iInf]
  let P : ℕ → Prop := fun n => ∃ s : Finset I, Module.finrank ℂ (Q s) = n
  have hp : ∃ n, P n := ⟨_, (∅ : Finset I), rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hp
  refine ⟨s, fun v => ⟨?_, fun h i _ => h i⟩⟩
  intro h i
  have hle : Q (insert i s) ≤ Q s := by
    intro w hw
    exact (mem s w).2 fun j hj =>
      (mem (insert i s) w).1 hw j (Finset.mem_insert.mpr (Or.inr hj))
  have hmin : Nat.find hp ≤ Module.finrank ℂ (Q (insert i s)) :=
    Nat.find_min' hp ⟨insert i s, rfl⟩
  have he : Q (insert i s) = Q s :=
    Submodule.eq_of_le_of_finrank_le hle (le_trans (le_of_eq hs) hmin)
  have hv : v ∈ Q (insert i s) := by
    rw [he]
    exact (mem s v).2 h
  exact (mem (insert i s) v).1 hv i (Finset.mem_insert_self i s)

/-- Rank-nullity after transporting the kernel by an injective map. -/
theorem rankWithKernel {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
    (T : A →ₗ[ℂ] B) (L : A →ₗ[ℂ] A) (K : Submodule ℂ A)
    (hi : Function.Injective L) (hk : LinearMap.ker T = K.map L) :
    Module.finrank ℂ (LinearMap.range T) = Module.finrank ℂ A - Module.finrank ℂ K := by
  have hd : Module.finrank ℂ K = Module.finrank ℂ (K.map L) :=
    (K.equivMapOfInjective L hi).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker T
  rw [hk, ← hd] at h
  rw [← h, Nat.add_sub_cancel]

end OrbitTest

open OrbitTest

/-- Finite detection of the common kernel of orbit differentials.
The complex Lie group hypothesis is written out as holomorphic multiplication
and inversion on the complex manifold. The kernel is a complex submodule
by construction. The same finite collection of orbit maps works at every g. -/
theorem finiteOrbitDifferentialTest
    {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    (∀ ξ : E, expCurve hG.1 ξ 0 = 1 ∧
      ∀ y : Y, HasRealDerivAt (fun t : ℝ => coord V y (expCurve hG.1 ξ t • y))
        (rho E V G Y ξ y) 0 ∧ rho E V G Y ξ y = orbitD E V (1 : G) y ξ) ∧
    commonKernel E V G Y 1 = LinearMap.ker (rho E V G Y) ∧
    ∃ s : Finset Y, ∀ g : G,
      LinearMap.ker (testD E V s g) = commonKernel E V G Y g ∧
      commonKernel E V G Y g = (commonKernel E V G Y 1).map (leftD E g) ∧
      Module.finrank ℂ (LinearMap.range (testD E V s g)) =
        Module.finrank ℂ E - Module.finrank ℂ (commonKernel E V G Y 1) := by
  refine ⟨fun ξ => ⟨expCurve_zero hG.1 ξ, fun y =>
    ⟨rho_expPath hG.1 ha (expCoords_spec hG.1 ξ) y, rho_orbit ha ξ y⟩⟩,
    ker_rho ha, ?_⟩
  obtain ⟨s, hs⟩ := selectFinite (fun y : Y => LinearMap.ker (orbitD E V (1 : G) y))
  refine ⟨s, ?_⟩
  intro g
  have hk : LinearMap.ker (testD E V s g) = commonKernel E V G Y g := by
    apply Submodule.ext
    intro w
    obtain ⟨v, rfl⟩ := (left_bijective hG.1 g).2 w
    rw [mem_test_kernel ha, mem_common]
    simpa only [LinearMap.mem_ker, translated_zero hG.1 ha] using hs v
  have ht := translated_common hG.1 ha g
  exact ⟨hk, ht, rankWithKernel (testD E V s g) (leftD E g)
    (commonKernel E V G Y 1) (left_bijective hG.1 g).1 (hk.trans ht)⟩

end NzLean.HolomorphicConnections

end
