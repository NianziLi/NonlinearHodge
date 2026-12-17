import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
import ComplexFiberBundle.Geometry.Mabuchi.SmoothOrbitPotentials
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.Mabuchi.OrbitIntegralMinimum
import ComplexFiberBundle.Geometry.Mabuchi.AubinSegment

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open HamiltonianFlow GeodesicTrace.SmoothOrbit

open private smoothFunction formRegular pulledSmooth movingRate momentGradient realDiff
  realPotential ray shiftTime ray_add from ComplexFiberBundle.Geometry.Mabuchi.HamiltonianImaginaryFlowGeodesic
open private smooth_evaluation from ComplexFiberBundle.Geometry.Mabuchi.SmoothOrbitPotentials

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E}
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

variable {Ω : Forms n Y} {A : HolAction P n Y}
    (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (L : P.Exponential)

def axisVelocity : P.lie (A.stabilizer Ω) →ₗ[ℝ] (Y → ℝ) :=
  (M.tangent R h).comp (P.axisMap (A.stabilizer Ω))

def trajectory (g : G) (ξ : P.lie (A.stabilizer Ω)) (t : ℝ) :=
  g * L.exp (t • P.axisMap (A.stabilizer Ω) ξ)

def movingVelocity (g : G) (ξ : P.lie (A.stabilizer Ω)) (t : ℝ) (y : Y) :=
  axisVelocity h R M ξ ((A.back (trajectory (A := A) (Ω := Ω) L g ξ t)).e y)

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
theorem trajectory_zero (g : G) (ξ : P.lie (A.stabilizer Ω)) :
    trajectory (A := A) (Ω := Ω) L g ξ 0 = g := by
  have e := (L.tangent (P.axisMap (A.stabilizer Ω) ξ)).start
  exact (congrArg (g * ·) e).trans (mul_one g)

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
theorem axis_injective : Function.Injective (axisVelocity h R M) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro ξ hξ
  let X := P.axisMap (A.stabilizer Ω) ξ
  have hz : M.tangent R h X = 0 := hξ
  have e : X ∈ P.lie (A.stabilizer Ω) := by
    apply (M.diagonal_zero R h X).mp
    rw [M.B_apply,hz]
    simp
  exact (imaginary_axis R ξ).symm.trans ((imaginary_zero R X).mpr e)

omit [T2Space G] [ConnectedSpace G] in
theorem axis_continuous : Continuous (Function.uncurry (fun ξ => axisVelocity h R M ξ)) := by
  have he := (smooth_evaluation (M.tangent R h) (M.tangent_smooth R h)).1
  have hp : Continuous (fun p : P.lie (A.stabilizer Ω) × Y =>
      (P.axisMap (A.stabilizer Ω) p.1,p.2)) :=
    ((P.axisMap (A.stabilizer Ω)).continuous_of_finiteDimensional.comp continuous_fst).prodMk
      continuous_snd
  have hm := he.comp hp
  simp only [Function.comp_def] at hm
  simp only [axisVelocity,LinearMap.comp_apply]
  exact hm

omit [ConnectedSpace Y] in
theorem moving_smooth (g : G) (ξ : P.lie (A.stabilizer Ω)) :
    SmoothAlong (n := n) univ (movingVelocity h R M L g ξ) :=
  smoothFunction A L g _ (M.tangent_smooth R h (P.axisMap (A.stabilizer Ω) ξ))

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
theorem moving_normal (g : G) (ξ : P.lie (A.stabilizer Ω)) (t : ℝ) :
    (∫ y, movingVelocity h R M L g ξ t y ∂volumeOf
      (A.orbit Ω (trajectory (A := A) (Ω := Ω) L g ξ t))) = 0 :=
  (integral_move (A.back (trajectory (A := A) (Ω := Ω) L g ξ t)) Ω
    (M.tangent_smooth R h (P.axisMap (A.stabilizer Ω) ξ)).1).trans
      (M.tangent_normalized R h _)

omit [ConnectedSpace Y] in
theorem moving_form (g : G) (ξ : P.lie (A.stabilizer Ω)) (t : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    HasDerivAt (fun s => A.orbit Ω (trajectory (A := A) (Ω := Ω) L g ξ s) c z a b)
      (ddc (movingVelocity h R M L g ξ t) c z a b) t := by
  let X := P.axisMap (A.stabilizer Ω) ξ
  change HasDerivAt (fun s => A.orbit Ω (ray L g X s) c z a b) _ t
  apply shiftTime
  simp only [ray_add,A.orbit_mul]
  exact M.orbit_velocity R h (L.tangent X) (move (A.back (ray L g X t)) c) z hz a b

omit [ConnectedSpace Y] in
theorem moving_increasing (g : G) (ξ : P.lie (A.stabilizer Ω)) (y : Y) :
    Monotone (fun t => movingVelocity h R M L g ξ t y) := by
  obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
  let z := realFrame n x
  let X := P.axisMap (A.stabilizer Ω) ξ
  let d := fun t => move (A.back (ray L g X t)) c
  let W := fun t => A.field (d t) X z
  let H := M.tangent R h X
  have hH := M.tangent_smooth R h X
  apply monotone_of_hasDerivAt_nonneg
    (f' := fun t => fderiv ℝ (H ∘ (d t).param) z (W t))
  · exact fun t => movingRate A L g X hH t c z hx
  intro t
  have eq := momentGradient A h R M ξ 0 (d t) z hx
  rw [realDiff (M.potential_smooth R (Complex.I • (ξ:E))) 0 (d t) z hx] at eq
  have e := DFunLike.congr_fun eq (W t)
  change metricOf n (Ω (d t) z) (W t) (W t) = (1/2 : ℝ) * fderiv ℝ
    (H ∘ (d t).param) z (W t) at e
  have hp : 0 ≤ metricOf n (Ω (d t) z) (W t) (W t) := by
    by_cases hz : W t = 0
    · simp [hz]
    rw [metricOf_apply]
    exact ((Orbit.local_facts h (d t) z hx).2.2.1 (W t) hz).le
  change 0 ≤ fderiv ℝ (H ∘ (d t).param) z (W t)
  linarith


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end


noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open HamiltonianFlow GeodesicTrace.SmoothOrbit

open private SmoothFamily mean_smooth timeMean timeMeasure from ComplexFiberBundle.Geometry.Mabuchi.SmoothOrbitPotentials

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Integrate the full velocity potential, starting at a fixed representative. -/
def primitive (u : Y → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) (y : Y) :=
  u y + ∫ r in (0:ℝ)..t, v r y

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] in
theorem primitive_zero (u : Y → ℝ) (v : ℝ → Y → ℝ) : primitive u v 0 = u := by
  funext y
  simp [primitive]

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] in
theorem primitive_derivative (u : Y → ℝ) (v : ℝ → Y → ℝ) (y : Y)
    (hc : Continuous (fun t => v t y)) (t : ℝ) :
    HasDerivAt (fun s => primitive u v s y) (v t y) t :=
  (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] in
theorem primitive_rescale (v : ℝ → Y → ℝ) (t : ℝ) (y : Y) :
    (∫ r in (0:ℝ)..t, v r y) = ∫ r in (0:ℝ)..1, t * v (r*t) y := by
  by_cases ht : t = 0
  · simp [ht]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right (fun r => v r y) ht,
    zero_mul,one_mul,smul_eq_mul,mul_inv_cancel_left₀ ht]

omit [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem primitive_smooth {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    {v : ℝ → Y → ℝ} (hv : SmoothAlong (n := n) univ v) :
    SmoothAlong (n := n) univ (primitive u v) := by
  intro c
  let S := (Set.univ : Set ℝ) ×ˢ c.dom
  have ho : IsOpen S := isOpen_univ.prod c.openDom
  let F := fun (s : ℝ) (p : ℝ × Coord n) => p.1 * v (s*p.1) (c.param p.2)
  have h : SmoothFamily ℝ S F := by
    intro s _ p hp
    refine ⟨id,fun z => F z.1 z.2,continuousAt_id,?_,EventuallyEq.rfl⟩
    have he : ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ × Coord n => (z.1 * z.2.1,z.2.2)) (s,p) := by fun_prop
    have hm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Coord n => z.2.1) (s,p) := by fun_prop
    have hn := (hv c).contDiffAt (ho.mem_nhds (show (s*p.1,p.2) ∈ S from ⟨trivial,hp.2⟩))
    have hc := hn.comp (s,p) he
    exact hm.mul hc
  let _ : ProperSpace (ℝ × Coord n) := FiniteDimensional.proper ℝ _
  have he : (fun p : ℝ × Coord n => primitive u v p.1 (c.param p.2)) =
      fun p => u (c.param p.2) + timeMean F p := by
    funext p
    rw [primitive,primitive_rescale,intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [he]
  have hu' : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => u (c.param p.2)) S :=
    (hu.2 c).comp (s := S) contDiffOn_snd (fun _ hx => hx.2)
  exact hu'.add (mean_smooth ho h)

omit [ConnectedSpace Y] in
theorem smooth_slice {u : ℝ → Y → ℝ} (hu : SmoothAlong (n := n) univ u) (t : ℝ) :
    SmoothPotential (n := n) (u t) := by
  apply smoothFromPatches
  intro c z hz
  have h := (hu c).contDiffAt
    ((isOpen_univ.prod c.openDom).mem_nhds (show (t,z) ∈ _ from ⟨trivial,hz⟩))
  exact h.comp z (contDiffAt_const.prodMk contDiffAt_id)

omit [ConnectedSpace Y] in
theorem primitive_ddc {Ω : Forms n Y} {A : ℝ → Forms n Y}
    {u : Y → ℝ} {v : ℝ → Y → ℝ}
    (hu : SmoothPotential (n := n) u) (hv : SmoothAlong (n := n) univ v)
    (hc : ∀ y, Continuous (fun t => v t y))
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A 0 c z a b = Ω c z a b + ddc u c z a b)
    (hd : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      HasDerivAt (fun s => A s c z a b) (ddc (v t) c z a b) t)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    A t c z a b = Ω c z a b + ddc (primitive u v t) c z a b := by
  let F := fun s => 2 * A s c z a b - 2 * ddc (primitive u v s) c z a b
  have h (s : ℝ) : HasDerivAt F 0 s := by
    have h₁ := hasDerivAt_realDDC (primitive_smooth hu hv) (t:=s) univ_mem c z hz a b
    have h₂ : timePotential (primitive u v) s = v s :=
      funext fun y => (primitive_derivative u v y (hc y) s).deriv
    rw [h₂] at h₁
    have hf := ((hd s c z hz a b).const_mul (2:ℝ)).sub h₁
    rw [sub_self] at hf
    exact hf
  have eq : F t = F 0 := is_const_of_deriv_eq_zero
    (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  unfold F at eq
  rw [primitive_zero,he c z hz a b] at eq
  linarith


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end


noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open HamiltonianFlow GeodesicTrace.SmoothOrbit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E}
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

variable {Ω : Forms n Y} {A : HolAction P n Y}
    (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (L : P.Exponential)

omit [T2Space G] [ConnectedSpace G] in
theorem axis_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ y, |axisVelocity h R M ξ y| ≤ C * ‖ξ‖ := by
  let V := P.lie (A.stabilizer Ω)
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hc := axis_continuous h R M
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0:V) 1).prod (isCompact_univ (X:=Y))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun ξ y => ?_⟩
  by_cases he : ξ = 0
  · simp [he]
  have hn := norm_pos_iff.mpr he
  have hx : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hb := (hC (‖ξ‖⁻¹ • ξ,y) ⟨hx,trivial⟩).trans (le_max_left C 0)
  change ‖axisVelocity h R M (‖ξ‖⁻¹ • ξ) y‖ ≤ max C 0 at hb
  rw [map_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs,← div_eq_inv_mul] at hb
  exact (div_le_iff₀ hn).mp hb

def endpoint (ξ : P.lie (A.stabilizer Ω)) : Y → ℝ :=
  primitive 0 (movingVelocity h R M L 1 ξ) 1

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
theorem endpoint_zero : endpoint h R M L 0 = 0 := by
  funext y
  simp [endpoint,primitive,movingVelocity]

omit [T2Space G] [ConnectedSpace G] in
theorem moving_joint (hL : Continuous L.exp) (g : G) :
    Continuous (fun p : (P.lie (A.stabilizer Ω) × Y) × ℝ =>
      movingVelocity h R M L g p.1.1 p.2 p.1.2) := by
  have hc : Continuous (fun p : (P.lie (A.stabilizer Ω) × Y) × ℝ =>
      trajectory (A:=A) (Ω:=Ω) L g p.1.1 p.2) :=
    continuous_const.mul (hL.comp (continuous_snd.smul
      ((P.axisMap (A.stabilizer Ω)).continuous_of_finiteDimensional.comp
        (continuous_fst.comp continuous_fst))))
  exact (axis_continuous h R M).comp ((continuous_fst.comp continuous_fst).prodMk
    (A.joint.comp (hc.prodMk (continuous_snd.comp continuous_fst))))

theorem moving_time (hL : Continuous L.exp) (g : G) (ξ : P.lie (A.stabilizer Ω)) (y : Y) :
    Continuous (fun t => movingVelocity h R M L g ξ t y) :=
  by
    have h₀ : Continuous (fun t : ℝ => ((ξ,y),t)) := continuous_const.prodMk continuous_id
    have ht := (moving_joint h R M L hL g).comp h₀
    simp only [Function.comp_def] at ht
    exact ht

theorem endpoint_continuous (hL : Continuous L.exp) :
    Continuous (Function.uncurry (endpoint h R M L)) := by
  let _ : ProperSpace (P.lie (A.stabilizer Ω)) := FiniteDimensional.proper ℝ _
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let F := fun p : P.lie (A.stabilizer Ω) × Y =>
    fun s => movingVelocity h R M L 1 p.1 s p.2
  have hF : Continuous (Function.uncurry F) := moving_joint h R M L hL 1
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hF
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  apply hi.congr
  intro p
  simp only [Function.uncurry,F,endpoint,primitive,Pi.zero_apply,zero_add,
    intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem endpoint_above (hL : Continuous L.exp) (ξ : P.lie (A.stabilizer Ω)) (y : Y) :
    axisVelocity h R M ξ y ≤ endpoint h R M L ξ y := by
  let F := fun s => movingVelocity h R M L 1 ξ s y
  have hc : Continuous F := moving_time h R M L hL 1 ξ y
  have h₀ : F 0 = axisVelocity h R M ξ y := by
    simp only [F,movingVelocity,trajectory_zero,A.one]
  have hb : (∫ _t in (0:ℝ)..1, F 0) ≤ (∫ t in (0:ℝ)..1, F t) :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun _ ht => moving_increasing h R M L 1 ξ y ht.1)
  rw [intervalIntegral.integral_const,sub_zero,one_smul,h₀] at hb
  simp only [endpoint,primitive,Pi.zero_apply,zero_add]
  exact hb

theorem endpoint_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ y, |endpoint h R M L ξ y| ≤ C * ‖ξ‖ := by
  obtain ⟨C,hC,hb⟩ := axis_bounded h R M
  refine ⟨C,hC,fun ξ y => ?_⟩
  simp only [endpoint,primitive,Pi.zero_apply,zero_add,← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * ‖ξ‖) (fun t _ => ?_))
  · simp
  rw [Real.norm_eq_abs]
  exact hb ξ _


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end


noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open HamiltonianFlow GeodesicTrace.SmoothOrbit

open Aubin ClassGeometry
open private formRegular from ComplexFiberBundle.Geometry.Mabuchi.HamiltonianImaginaryFlowGeodesic
open private differenceKernel from ComplexFiberBundle.Geometry.Mabuchi.PotentialClassConnection

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E}
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

variable {Ω : Forms n Y} {A : HolAction P n Y}
    (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (L : P.Exponential)

def RepresentsForm (Ω ρ : Forms n Y) (u : Y → ℝ) : Prop :=
  SmoothPotential (n := n) u ∧ Kahler ρ ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ c z a b = Ω c z a b + ddc u c z a b

def functional (Ω : Forms n Y) (μ : Measure Y) (u : Y → ℝ) :=
  (∫ y, u y ∂μ) - AM Ω u

theorem constant_difference {ρ : Forms n Y} {u v : Y → ℝ}
    (hu : RepresentsForm Ω ρ u) (hv : RepresentsForm Ω ρ v) :
    ∃ a : ℝ, u = fun y => v y + a := by
  have he : SameTangent (n:=n) u v := by
    intro c z hz a b
    linarith only [hu.2.2 c z hz a b,hv.2.2 c z hz a b]
  have hc := (ClassGeometry.kernelFromKahler ρ hu.2.1 (u-v)
    (smoothSub hu.1 hv.1)).1.mp (differenceKernel hu.1 hv.1 he)
  obtain ⟨x⟩ : Nonempty Y := inferInstance
  refine ⟨u x - v x,?_⟩
  funext y
  have e : u y - v y = u x - v x := hc x y
    ((isPreconnected_univ.subset_connectedComponent (mem_univ x)) (mem_univ y))
  linarith

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
include h in
theorem trajectory_kahler (g : G) (ξ : P.lie (A.stabilizer Ω)) (t : ℝ) :
    Kahler (A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L g ξ t)) := by
  let F := A.back (trajectory (A:=A) (Ω:=Ω) L g ξ t)
  refine ⟨fun c => h.1 (move F c),?_⟩
  intro c d z q hz hq hd he v w
  refine h.2 (move F c) (move F d) z q hz hq hd ?_ v w
  filter_upwards [he] with x hx
  exact congrArg (fun y => F.e y) hx

omit [ConnectedSpace Y] in
include h in
theorem trajectory_regular (g : G) (ξ : P.lie (A.stabilizer Ω)) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n =>
      A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L g ξ p.1) c p.2) (univ ×ˢ c.dom) :=
  formRegular A h L g (P.axisMap (A.stabilizer Ω) ξ) c

theorem trajectory_represents (hL : Continuous L.exp)
    (g : G) (ξ : P.lie (A.stabilizer Ω)) {u : Y → ℝ}
    (hu : RepresentsForm Ω (A.orbit Ω g) u) (t : ℝ) :
    RepresentsForm Ω (A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L g ξ t))
      (primitive u (movingVelocity h R M L g ξ) t) := by
  refine ⟨smooth_slice (primitive_smooth hu.1 (moving_smooth h R M L g ξ)) t,
    trajectory_kahler h L g ξ t,?_⟩
  apply primitive_ddc (A := fun s => A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L g ξ s))
    hu.1 (moving_smooth h R M L g ξ) (moving_time h R M L hL g ξ) _
    (moving_form h R M L g ξ)
  rw [trajectory_zero]
  exact hu.2.2

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
include h in
theorem zero_represents : RepresentsForm Ω (A.orbit Ω (1:G)) 0 := by
  rw [A.orbit_one]
  refine ⟨⟨continuous_const,fun _ => contDiffOn_const⟩,h,?_⟩
  intro c z hz a b
  simp [ddc,Function.comp_def]

theorem endpoint_represents (hL : Continuous L.exp) (ξ : P.lie (A.stabilizer Ω)) :
    RepresentsForm Ω (A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L 1 ξ 1))
      (endpoint h R M L ξ) :=
  trajectory_represents h R M L hL 1 ξ (zero_represents (A:=A) h) 1


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
