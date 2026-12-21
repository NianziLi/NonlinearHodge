import NonlinearBKNMorphism.Geometry.Coupling.RealPush
import NonlinearBKNMorphism.Geometry.Coupling.InducedCorrection

/-!
# Horizontal correction by exterior powers of an inducing form

Compactness of the typical fiber suffices for the pointwise formulas.
Connectedness is only used on the base, where it identifies the local
volume constants. All measures and frames are determined by the given
metric and connection.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance fiberPushBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance fiberPushRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fiberPushModelMeasure : MeasurableSpace V := borel V
local instance fiberPushFiberMeasure : MeasurableSpace Y := borel Y
local instance fiberPushModelBorel : BorelSpace V := ⟨rfl⟩
local instance fiberPushFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V


namespace RealFiber

local notation "m" => Module.finrank ℝ V / 2

variable (Ω : Subfibrations.TwoForm (B × V) X)

def lifted (x : X) := LinearMap.toContinuousLinearMap (H.lift x)

/-- The pushforward of the top vertical exterior power. -/
def topPush (s : S) : ℝ :=
  let F := slice P g H s
  ∫ y, exteriorPower m (val Ω (F.incl y)) (D V E F.incl y ∘ F.topVectors y) /
    exteriorPower m (val F.omega y) (F.topVectors y) ∂F.measure

def mixedPush (s : S) (a b : B) :=
  (slice P g H s).mixedPush Ω (lifted P H) a b

def powerPush (s : S) (a b : B) :=
  (slice P g H s).powerPush Ω (lifted P H) a b

def MeanZero (C : X → Coupling.TwoForm B) : Prop :=
  ∀ (s : S) (a b : B),
    let F := slice P g H s
    (∫ y, C (F.incl y) ![a,b] ∂F.measure) = 0

variable {Ω} (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

include ind in
private theorem restricts (x : X) (a b : E) (ha : D E B P.f x a = 0)
    (hb : D E B P.f x b = 0) :
    val Ω x ![a,b] = val (connectionTwo g H) x ![a,b] :=
  (ind.restricts x ⟨a,ha⟩ ⟨b,hb⟩).trans
    ((connectionTwo_induces g H).restricts _ ⟨a,ha⟩ ⟨b,hb⟩).symm

include ind in
theorem topPush_eq (s : S) : topPush P g H Ω s = (slice P g H s).volume := by
  let F := slice P g H s
  have h (y : Y) :=
    (F.vertical_top Ω P.smooth (restricts P g H ind) y (F.topVectors y)).symm
  refine Eq.trans (b := ∫ _ : Y, (1 : ℝ) ∂F.measure) ?_ ?_
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact (div_eq_one_iff_eq (F.top_ne y)).mpr (h y)
  · rw [integral_const,smul_eq_mul,mul_one]
    rfl

variable [CompactSpace Y]

include ind in
theorem topPush_pos (s : S) : 0 < topPush P g H Ω s := by
  obtain ⟨x,hx⟩ := P.surjective s
  have : Nonempty Y := ⟨(slice P g H s).e.symm ⟨x,hx⟩⟩
  rw [topPush_eq P g H ind]
  exact (slice P g H s).volume_pos

include ind hs hc in
theorem topPush_locally_constant : IsLocallyConstant (topPush P g H Ω) := by
  have hp := Subfibrations.RestrictedMetric.preserves_of_closed P Ω hs hc ind
  have hw : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hm : Graphs.MixedClosed E B P.f (connectionTwo g H) :=
    hp.mixed_closed (connectionTwo_induces g H) hw
  rw [show topPush P g H Ω = fun s => (slice P g H s).volume from funext (topPush_eq P g H ind)]
  exact volume_locally_constant_of_mixed P.smooth hw hm (bundle_symplectic_covers P _)

include hs in
private theorem integrable_block (s : S) (a b : B) :
    let F := slice P g H s
    Integrable (F.blockValue Ω (lifted P H) a b) F.measure := by
  let F := slice P g H s
  have := F.finite
  let c := chartAt B s
  let i := D B B c s
  have h (v : B) (y : Y) : horizontalAxis H s (i v) (F.incl y) = H.lift (F.incl y) v := by
    unfold horizontalAxis
    apply congrArg (H.lift _)
    rw [F.projects]
    exact chartInverse_forward c contMDiffOn_chart contMDiffOn_chart_symm _ (mem_chart_source _ _) v
  have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (F.blockValue Ω (lifted P H) a b) := by
    intro y
    have hy : P.f (F.incl y) ∈ (chartAt B s).source := by rw [F.projects];exact mem_chart_source _ _
    have h₁ := horizontal_smooth (P := P) (K := H) hy (i a)
    have h₂ := horizontal_smooth (P := P) (K := H) hy (i b)
    have h₃ := smooth_pair_at (U := horizontalAxis H s (i a)) (T := horizontalAxis H s (i b))
      hs h₁ h₂
    apply (h₃.comp (f := F.incl) y (F.smooth y)).congr_of_eventuallyEq
    filter_upwards with z
    simp only [Function.comp_apply,h]
    rfl
  exact hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include ind hs in
theorem correction_at {C : X → Coupling.TwoForm B} {ζ : Subfibrations.TwoForm B S}
    (hm : MeanZero P g H C) (he : Corrects P H Ω C ζ) (s : S) (a b : B) :
    val ζ s ![a,b] = (topPush P g H Ω s)⁻¹ * mixedPush P g H Ω s a b ∧
    val ζ s ![a,b] = ((((m : ℕ) : ℝ) + 1) * topPush P g H Ω s)⁻¹ *
      powerPush P g H Ω s a b := by
  let F := slice P g H s
  have := F.finite
  have h₀ := (topPush_pos P g H ind s).ne'
  have hmixed := F.mixedPush_eq Ω (lifted P H) P.smooth (restricts P g H ind) H.right a b
  have hpower := F.powerPush_eq Ω (lifted P H) P.smooth (restricts P g H ind) H.right
    (fun x u v hv => ind.orthogonal x u ⟨v,hv⟩) a b
  let A := F.blockValue Ω (lifted P H) a b
  have hA : Integrable A F.measure := integrable_block P g H hs s a b
  have e : (fun y => C (F.incl y) ![a,b]) = fun y => val ζ s ![a,b] - A y := by
    funext y
    have hh := he (F.incl y) a b
    rw [F.projects] at hh
    exact eq_sub_of_add_eq' hh
  have hz : (∫ y, C (F.incl y) ![a,b] ∂F.measure) = 0 := hm s a b
  rw [e,integral_sub (integrable_const _) hA, integral_const,smul_eq_mul,sub_eq_zero] at hz
  have h : mixedPush P g H Ω s a b = topPush P g H Ω s * val ζ s ![a,b] := by
    rw [topPush_eq P g H ind]
    exact hmixed.trans hz.symm
  have k : powerPush P g H Ω s a b = (((m : ℕ) : ℝ) + 1) * mixedPush P g H Ω s a b := hpower
  have hp : (((m : ℕ) : ℝ) + 1) * topPush P g H Ω s ≠ 0 :=
    mul_ne_zero (by positivity) h₀
  constructor
  · rw [h,inv_mul_cancel_left₀ h₀]
  · rw [k,h,← mul_assoc _ (topPush P g H Ω s),inv_mul_cancel_left₀ hp]

end RealFiber
end NonlinearBKNMorphism.Coupling.Global
