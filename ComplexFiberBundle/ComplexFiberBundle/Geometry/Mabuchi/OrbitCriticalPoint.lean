import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential
import ComplexFiberBundle.Geometry.Mabuchi.PotentialOscillation
import ComplexFiberBundle.Geometry.Mabuchi.CartanVelocityPotential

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

open Aubin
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

variable {μ : Measure Y} [IsFiniteMeasure μ]

/-- The two identities for the ordinary Aubin--Mabuchi functional used
by the orbit argument. They are discharged for the given base form below. -/
def EnergyRules (Ω : Forms n Y) : Prop :=
  (∀ (ρ : Forms n Y) (u : Y → ℝ), RepresentsForm Ω ρ u → ∀ r : ℝ,
    AM Ω (fun y => u y + r) = AM Ω u + r * (volumeOf Ω).real univ) ∧
  (∀ (ρ : ℝ → Forms n Y) (u : ℝ → Y → ℝ),
    SmoothAlong (n:=n) univ u →
    (∀ t, RepresentsForm Ω (ρ t) (u t)) →
    (∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => ρ p.1 c p.2) (univ ×ˢ c.dom)) →
    (∀ t, (∫ y, timePotential u t y ∂volumeOf (ρ t)) = 0) →
    ∀ t, AM Ω (u t) = AM Ω (u 0))

variable (rules : EnergyRules Ω) (hL : Continuous L.exp)
    (sur : Function.Surjective (fun ξ : P.lie (A.stabilizer Ω) =>
      cartanPath (A.stabilizer Ω) L 1 (P.axisMap (A.stabilizer Ω) ξ) 1))

include rules in
theorem functional_congr {ρ : Forms n Y} {u v : Y → ℝ}
    (mass : μ.real univ = (volumeOf Ω).real univ)
    (hu : RepresentsForm Ω ρ u) (hv : RepresentsForm Ω ρ v) :
    functional Ω μ u = functional Ω μ v := by
  obtain ⟨a,rfl⟩ := constant_difference hu hv
  rw [functional,functional,rules.1 _ _ hv a,integral_add (compactIntegral hv.1.1)
    (integrable_const a),integral_const,smul_eq_mul,mass]
  ring

include rules hL in
theorem primitive_energy (g : G) (ξ : P.lie (A.stabilizer Ω)) {u : Y → ℝ}
    (hu : RepresentsForm Ω (A.orbit Ω g) u) (t : ℝ) :
    AM Ω (primitive u (movingVelocity h R M L g ξ) t) = AM Ω u := by
  let v := movingVelocity h R M L g ξ
  have hz (s : ℝ) : (∫ y, timePotential (primitive u v) s y ∂volumeOf
      (A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L g ξ s))) = 0 := by
    have he : timePotential (primitive u v) s = v s :=
      funext fun y => (primitive_derivative u v y (moving_time h R M L hL g ξ y) s).deriv
    rw [he]
    exact moving_normal h R M L g ξ s
  have e := rules.2 _ (primitive u v) (primitive_smooth hu.1 (moving_smooth h R M L g ξ))
    (trajectory_represents h R M L hL g ξ hu) (trajectory_regular h L g ξ) hz t
  rw [primitive_zero] at e
  exact e

def OnOrbit (A : HolAction P n Y) (Ω : Forms n Y) (u : Y → ℝ) : Prop :=
  ∃ g : G, RepresentsForm Ω (A.orbit Ω g) u

include rules hL sur in
theorem minimal_representative (mass : μ.real univ = (volumeOf Ω).real univ)
    {ξ : P.lie (A.stabilizer Ω)}
    (hm : ∀ ζ, (∫ y, endpoint h R M L ξ y ∂μ) ≤ ∫ y, endpoint h R M L ζ y ∂μ)
    {u : Y → ℝ} (hu : OnOrbit A Ω u) :
    functional Ω μ (endpoint h R M L ξ) ≤ functional Ω μ u := by
  obtain ⟨g,hg⟩ := hu
  obtain ⟨ζ,hζ⟩ := sur (project (A.stabilizer Ω) g)
  have he : A.orbit Ω (trajectory (A:=A) (Ω:=Ω) L 1 ζ 1) = A.orbit Ω g := by
    exact (formOrbit_project _ _ _).symm.trans
      ((congrArg (formOrbit A Ω) hζ).trans (formOrbit_project _ _ _))
  have hv := endpoint_represents h R M L hL ζ
  rw [he] at hv
  have hE (v : P.lie (A.stabilizer Ω)) :
      AM Ω (endpoint h R M L v) = AM Ω 0 :=
    primitive_energy h R M L rules hL 1 v (zero_represents (A:=A) h) 1
  rw [functional_congr rules mass hg hv,functional,functional,hE,hE]
  exact sub_le_sub_right (hm ζ) _

include h rules hL in
theorem stationary (g : G) {u : Y → ℝ} (hu : RepresentsForm Ω (A.orbit Ω g) u)
    (hm : ∀ w, OnOrbit A Ω w → functional Ω μ u ≤ functional Ω μ w)
    (ξ : P.lie (A.stabilizer Ω)) :
    (∫ y, M.potential R (P.axisMap (A.stabilizer Ω) ξ) ((A.back g).e y) ∂μ) = 0 := by
  let v := movingVelocity h R M L g ξ
  let U := primitive u v
  have hU : ∀ t, Continuous (U t) := fun t =>
    (trajectory_represents h R M L hL g ξ hu t).1.1
  have he : U 0 = u := primitive_zero _ _
  have hv : v 0 = fun y => M.potential R (P.axisMap (A.stabilizer Ω) ξ) ((A.back g).e y) := by
    funext y
    rw [show v 0 y = movingVelocity h R M L g ξ 0 y from rfl,movingVelocity,trajectory_zero]
    rfl
  have hc : Continuous (v 0) := by
    rw [hv]
    exact (M.potential_smooth R _).1.comp (A.back g).e.continuous
  obtain ⟨B,_,hb⟩ := axis_bounded h R M
  have hdiff : HasDerivAt (fun t => ∫ y, U t y ∂μ) (∫ y, v 0 y ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=μ) (F:=U) (F':=v) (bound:=fun _ => B * ‖ξ‖) univ_mem
      (Eventually.of_forall fun t => (hU t).aestronglyMeasurable)
      (compactIntegral (hU 0)) hc.aestronglyMeasurable
      (Eventually.of_forall fun y t _ => ?_) (integrable_const _)
      (Eventually.of_forall fun y t _ =>
        primitive_derivative u v y (moving_time h R M L hL g ξ y) t)).2
    rw [Real.norm_eq_abs]
    exact hb ξ _
  have hmin : IsLocalMin (fun t => ∫ y, U t y ∂μ) 0 := by
    apply Eventually.of_forall
    intro t
    have ht := hm (U t) ⟨_,trajectory_represents h R M L hL g ξ hu t⟩
    have e : AM Ω (U t) = AM Ω u := primitive_energy h R M L rules hL g ξ hu t
    rw [functional,functional,e,sub_le_sub_iff_right] at ht
    change (∫ y, U 0 y ∂μ) ≤ ∫ y, U t y ∂μ
    rw [he]
    exact ht
  have h₀ := hmin.hasDerivAt_eq_zero hdiff
  rw [hv] at h₀
  exact h₀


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

open VolumeComparison HolomorphicVariation Albanese
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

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

variable {μ : Measure Y} [IsFiniteMeasure μ]

def Agrees (η : Forms n Y) (μ : Measure Y) : Prop :=
  ∀ (u : Scalar n Y) (Z : Patch n Y → Coord n → Coord n),
    (∀ c, ∀ z ∈ c.dom, ∀ v, η c z (Z c z) (Complex.I • v) = fderiv ℝ (u.val ∘ c.param) z v) →
    (∀ p, ContDiffOn ℂ ∞ (Z p) p.dom) →
    (∫ y, u.val y ∂μ) = ∫ y, u.val y ∂kahlerVolume η

include h in
theorem volume_positive_real : 0 < (volumeOf Ω).real univ := by
  let _ := Orbit.volume_finite h
  exact ENNReal.toReal_pos (Orbit.volume_positive h isOpen_univ univ_nonempty).ne'
    (measure_ne_top _ _)

omit [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
theorem orbit_mass (A : HolAction P n Y) (Ω : Forms n Y) (g : G) :
    (volumeOf (A.orbit Ω g)).real univ = (volumeOf Ω).real univ := by
  have he := congrArg (fun ν : Measure Y => ν univ) (volume_map (A.back g) Ω)
  change Measure.map (A.back g).e (volumeOf (A.orbit Ω g)) univ = _ at he
  rw [Measure.map_apply (A.back g).e.continuous.measurable MeasurableSet.univ,
    preimage_univ] at he
  exact congrArg ENNReal.toReal he

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
include h in
theorem agree_of_moments (hr : RealizesHamiltonians A Ω) (g : G)
    (he : Kahler (A.orbit Ω g)) (mass : μ.real univ = (volumeOf Ω).real univ)
    (hm : ∀ ξ, (∫ y, M.potential R (P.axisMap (A.stabilizer Ω) ξ) ((A.back g).e y) ∂μ) = 0) :
    Agrees (A.orbit Ω g) μ := by
  intro u Z hg hhol
  let η := A.orbit Ω g
  let _ := Orbit.volume_finite he
  let a := (∫ y, u.val y ∂volumeOf η) / (volumeOf η).real univ
  have hu : SmoothPotential (n:=n) u.val :=
    ⟨u.property.1,fun p z hz => (u.property.2 p z hz).contDiffWithinAt⟩
  let w : Scalar n Y := ⟨_,PotentialEstimate.shift_scalar hu a⟩
  have hw : (∫ y, w.val y ∂volumeOf η) = 0 := by
    change (∫ y, u.val y - a ∂volumeOf η) = 0
    rw [integral_sub (compactIntegral hu.1) (integrable_const _),
      integral_const,smul_eq_mul]
    unfold a
    rw [mul_div_cancel₀ _ (volume_positive_real he).ne',sub_self]
  have hwg : ∀ c, ∀ z ∈ c.dom, ∀ v, η c z (Z c z) (Complex.I • v) =
      fderiv ℝ (w.val ∘ c.param) z v := by
    intro c z hz v
    exact (hg c z hz v).trans
      (congrArg (fun f : Coord n →L[ℝ] ℝ => f v) (PotentialEstimate.shift_deriv hu a c hz)).symm
  obtain ⟨ξ,hξ⟩ := fullMomentVelocity A h hr R M g he w hw
    (holPoissonGradient he w Z hwg hhol)
  have hwμ : (∫ y, w.val y ∂μ) = 0 :=
    (integral_congr_ae (Eventually.of_forall hξ)).trans (hm ξ)
  rw [← dV_eq_kahlerVolume he,← volumeOf_eq_dV he]
  change (∫ y, u.val y - a ∂μ) = 0 at hwμ
  rw [integral_sub (compactIntegral hu.1) (integrable_const _),integral_const,
    smul_eq_mul,mass,← orbit_mass A Ω g] at hwμ
  change (∫ y, u.val y - a ∂volumeOf η) = 0 at hw
  rw [integral_sub (compactIntegral hu.1) (integrable_const _),integral_const,
    smul_eq_mul] at hw
  exact (sub_eq_zero.mp hwμ).trans (sub_eq_zero.mp hw).symm

theorem axis_minimum (hL : Continuous L.exp) {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ) :
    ∃ ξ, ∀ ζ, (∫ y, endpoint h R M L ξ y ∂μ) ≤ ∫ y, endpoint h R M L ζ y ∂μ := by
  let _ := Orbit.volume_finite h
  let _ : (volumeOf Ω).IsOpenPosMeasure := ⟨fun _ h₁ h₂ => (Orbit.volume_positive h h₁ h₂).ne'⟩
  apply minimum_integral hd mass (volume_positive_real h)
    (axisVelocity h R M) (axis_continuous h R M) (axis_injective h R M)
    (fun ξ => M.tangent_normalized R h (P.axisMap (A.stabilizer Ω) ξ))
    _ (endpoint_continuous h R M L hL) (endpoint_zero h R M L) (endpoint_above h R M L hL)
  obtain ⟨B,hB,hvar⟩ := potential_oscillation h
  obtain ⟨C,hC,hbound⟩ := endpoint_bound h R M L
  refine ⟨B*C,mul_nonneg hB.le hC,fun ξ => ?_⟩
  have hrep := endpoint_represents h R M L hL ξ
  rw [volumeOf_eq_dV h,mul_assoc]
  exact hvar _ hrep.1 _ hrep.2.1 hrep.2.2 _ (hbound ξ)

include h R M L in
theorem minimize_of_energy (rules : EnergyRules Ω)
    (hL : Continuous L.exp) (sur : Function.Surjective (fun ξ : P.lie (A.stabilizer Ω) =>
      cartanPath (A.stabilizer Ω) L 1 (P.axisMap (A.stabilizer Ω) ξ) 1))
    (hr : RealizesHamiltonians A Ω) {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ) :
    ∃ (g : G) (u : Y → ℝ), RepresentsForm Ω (A.orbit Ω g) u ∧
      (∀ w, OnOrbit A Ω w → functional Ω μ u ≤ functional Ω μ w) ∧
      Agrees (A.orbit Ω g) μ := by
  obtain ⟨ξ,hξ⟩ := axis_minimum h R M L hL hd mass
  let g := trajectory (A:=A) (Ω:=Ω) L 1 ξ 1
  let u := endpoint h R M L ξ
  have hu : RepresentsForm Ω (A.orbit Ω g) u := endpoint_represents h R M L hL ξ
  have hm : ∀ w, OnOrbit A Ω w → functional Ω μ u ≤ functional Ω μ w :=
    fun _ hw => minimal_representative h R M L rules hL sur mass hξ hw
  exact ⟨g,u,hu,hm,agree_of_moments h R M hr g hu.2.1 mass
    (stationary h R M L rules hL g hu hm)⟩


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
