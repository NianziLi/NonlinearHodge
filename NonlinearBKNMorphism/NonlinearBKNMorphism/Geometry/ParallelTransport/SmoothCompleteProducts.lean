import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueSegments
import NonlinearBKNMorphism.Analysis.ODE.PlaquePathODE
import NonlinearBKNMorphism.Geometry.ParallelTransport.ConnectionChartCompleteness

/-! # Smooth connection completeness suffices for the product construction -/

noncomputable section
open Set Filter Topology CategoryTheory
open scoped Manifold Topology unitInterval ContDiff

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)
  (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

local instance flatODErealBase : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
local instance flatODErealTotal : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
local instance flatODEfiniteBase (b : B.carrier) :
    FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B.model) b) :=
  inferInstanceAs (FiniteDimensional ℂ B.model)

/-- The differential equation for the lift of a real-parameter base path. -/
def horizontalVelocity (γ : ℝ → B.carrier) (t : ℝ) (x : X.carrier) :
    ℝ →L[ℝ] X.model :=
  ((split x).val.toContinuousLinearMap.restrictScalars ℝ).comp
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) γ t)

/-- Completeness for smooth paths as in Definition 3.12, expressed using
the real connection derivative. A smooth path on a closed interval is
tested by local smooth extension at each point of the interval. -/
def SmoothComplete : Prop :=
  ∀ γ : ℝ → B.carrier,
    (∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) ∞ γ t) →
    ∀ x : X.carrier, f x = γ 0 →
      ProperHorizontalLift.LiftTo («I» := 𝓘(ℝ,X.model)) f γ (horizontalVelocity split γ) 0 1 x

/-- Extension of the straight segment beyond the two endpoints by the
same affine formula in the chart. -/
def chartLine (s : B.carrier) (a b : B.carrier) (t : ℝ) : B.carrier :=
  let e := chartAt B.model s
  e.symm (e a + t • (e b - e a))

theorem chartLine_smooth (s a b : B.carrier) {t : ℝ}
    (inside : (chartAt B.model s a) + t • ((chartAt B.model s b) - (chartAt B.model s a))
      ∈ (chartAt B.model s).target) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) ∞ (chartLine s a b) t := by
  let e := chartAt B.model s
  let k (r : ℝ) := e a + r • (e b - e a)
  have hd : ∀ q ∈ e.target, MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) e.symm q :=
    fun _ h => (mdifferentiable_chart s).mdifferentiableAt_symm h
  have hs := Submersion.smoothAt_of_holomorphicCoordinate e.open_target hd (k t) inside
  have hk : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) ∞ k t := by
    apply contMDiffAt_iff_contDiffAt.mpr
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact hs.comp t hk

/-- In a preferred chart ball all of the segment paths extend smoothly
as maps from a neighborhood of the closed real interval. -/
theorem ballSegment_smooth (s : B.carrier) {r : ℝ} (hr : 0 < r)
    (inside : Metric.ball (chartAt B.model s s) r ⊆ (chartAt B.model s).target)
    (a b : (RadialPatch.ofBall s hr inside).baseSet) (t : I) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) ∞ (chartLine s a.val b.val) t.val := by
  apply chartLine_smooth
  let e := chartAt B.model s
  have ha : e a.val ∈ Metric.ball (e s) r := a.property.2
  have hb : e b.val ∈ Metric.ball (e s) r := b.property.2
  apply inside
  have cv := (convex_ball (e s) r) ha hb (unitInterval.one_sub_nonneg t) (unitInterval.nonneg t)
    (show 1 - (t : ℝ) + (t : ℝ) = 1 by ring)
  convert cv using 1
  simp only [sub_smul,smul_sub,one_smul]
  abel

/-- Smooth completeness yields all the needed straight segment lifts
from the actual real differential equation. -/
theorem ballSegment_lifts (hs : P.HorizontalFor split) (complete : SmoothComplete split)
    (s : B.carrier) {r : ℝ} (hr : 0 < r)
    (inside : Metric.ball (chartAt B.model s s) r ⊆ (chartAt B.model s).target) :
    P.HasSegmentLifts (RadialPatch.ofBall s hr inside) := by
  intro a b x hx
  let R := RadialPatch.ofBall s hr inside
  let γ := chartLine s a.val b.val
  have eq (t : I) : γ t.val = R.line a b t := rfl
  have h₀ : f x = γ 0 := hx.trans (((eq (0 : I)).trans (R.line a b).source).symm)
  obtain ⟨c,hinit,hc⟩ := complete γ (fun t ht => ballSegment_smooth s hr inside a b ⟨t,ht⟩) x h₀
  exact ⟨P.pathLift_of_ode split hs (R.line a b).toContinuousMap x c hinit
    (fun t => (hc t.val t.property).1.trans (eq t))
    (fun t => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) γ t) (fun t ht => (hc t ht).2)⟩

/-- Pointwise holomorphic Frobenius charts and smooth completeness
suffice for the full horizontal product atlas of the original bundle. -/
def horizontalProducts_of_smoothComplete (hs : P.HorizontalFor split)
    (complete : SmoothComplete split) (centers : ∀ b, CenterFiber X B Y f b) :
    HorizontalProducts X B Y f split B.carrier := by
  have H (s : B.carrier) : ∃ r, 0 < r ∧
      Metric.ball (chartAt B.model s s) r ⊆ (chartAt B.model s).target :=
    Metric.isOpen_iff.mp (chartAt B.model s).open_target
      ((chartAt B.model s) s) ((chartAt B.model s).map_source (mem_chart_source _ _))
  let R (s : B.carrier) := RadialPatch.ofBall s (H s).choose_spec.1 (H s).choose_spec.2
  exact P.horizontalProducts_of_segments split hs R (fun _ => rfl) centers
    (fun s => P.ballSegment_lifts split hs complete s (H s).choose_spec.1 (H s).choose_spec.2)

/-- The monodromy functor of the original complete connection, computed
using the product charts constructed by smooth horizontal continuation. -/
def monodromy_of_smoothComplete (hs : P.HorizontalFor split)
    (complete : SmoothComplete split) (centers : ∀ b, CenterFiber X B Y f b) :
    FundamentalGroupoid B.carrier ⥤ ComplexManifold.{u} :=
  let charts := P.horizontalProducts_of_smoothComplete split hs complete centers
  atlasTransport Y charts.core charts.flat charts.fiberHolomorphic

open Suspension CategoryTheory

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (e : CoverFiber p s), ∃ a : Γ, a • (frame s).val = e.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier] (D : DeckAtlas p invariant)

/-- The suspension of the resulting representation is biholomorphic to
the original total space. The input charts are only pointwise Frobenius
charts. The whole-fiber atlas is built from smooth completeness. -/
def suspensionIso_of_smoothComplete (hs : P.HorizontalFor split)
    (complete : SmoothComplete split) (centers : ∀ b, CenterFiber X B Y f b) :=
  let charts := P.horizontalProducts_of_smoothComplete split hs complete centers
  charts.reconstructedBundleIso cover invariant frame free transitive D

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
