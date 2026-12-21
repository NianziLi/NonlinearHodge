import NonlinearBKNMorphism.Geometry.ComplexBundles.ProductDerivative
import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalQuotientCharts

/-! Li–Sheng, §2, Lemma 2.4, line 434. Real and complex lifts for the
given smooth trivialization of the entire preimage of the base open.
Smoothness is tested on all smooth germs, including nonconstant inputs.
The base chart in such a test need not be the chart centred at f(x). -/

noncomputable section

open Filter Set TopologicalSpace ChartedSpace IsManifold
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Geometry.ComplexBundles.Trivialization

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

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

variable (P : ComplexFiberBundleOver B V X S Y) {W : Set S}
  {e : OpenPartialHomeomorph X (S × Y)}
  (he : SmoothTrivialization (B := B) (V := V) P.f W e)

open QuotientCoordinates

/-- The same tangent-chart test on the real pullback. -/
def SmoothRealBaseAt (a : X → B) (x : X) : Prop :=
  ∃ s : S, P.f x ∈ (chartAt B s).source ∧
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞
      (fun y => inChartD ℂ (chartAt B s) (P.f y) (a y)) x

include he in
theorem smoothH {x : X} (hx : x ∈ e.source) (a : X → B)
    (ha : SmoothRealBaseAt P a x) :
    SmoothTangentAt B V (fun y => H B V e y (a y)) x := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨s, hs, h⟩ := ha
  let p := patch P he s (e x).2
  have hp : x ∈ p.c.source := inPatch P he hx hs
  let A := fun y => (chartD B V x y).comp (p.horizontal y)
  have columns (b : B) : SmoothValueAt 𝓘(ℝ,B × V) (fun y => A y b) x :=
    p.smoothInvD hp (b, 0)
  have q := smoothEvaluationAt A columns h
  unfold SmoothTangentAt
  apply q.congr_of_eventuallyEq
  filter_upwards [p.c.open_source.mem_nhds hp] with y hy
  change chartD B V x y (H B V e y (a y)) =
    chartD B V x y (p.horizontal y (inChartD ℂ (chartAt B p.s) (P.f y) (a y)))
  obtain ⟨b, hb⟩ := (p.baseInfo hy).1.2 (a y)
  rw [← hb, (p.baseInfo hy).2 b, inFrame P he _ _ hy]

/-- Real and imaginary parts of a vector are lifted independently. -/
def h (e : OpenPartialHomeomorph X (S × Y)) (x : X) :
    CVec B →ₗ[ℂ] ComplexTangent B V x :=
  complexExtension (H B V e x)

include he in
theorem smoothLift {x : X} (hx : x ∈ e.source)
    (a : X → CVec B) (ha : SmoothBaseAt B V P.f a x) :
    SmoothComplexAt B V (fun y => h (B := B) (V := V) e y (a y)) x := by
  obtain ⟨s, hs, hr, hi⟩ := ha
  exact ⟨smoothH P he hx (fun y => vr (a y)) ⟨s, hs, hr⟩,
    smoothH P he hx (fun y => vi (a y)) ⟨s, hs, hi⟩⟩

include he in
theorem liftRightInverse {x : X} (hx : x ∈ e.source) (z : CVec B) :
    fiberDifferential P x (h (B := B) (V := V) e x z) = z :=
  vec_ext (rightInverse P he hx (vr z)) (rightInverse P he hx (vi z))

include he in
/-- The differential formula, both right inverse laws and both
smoothness tests hold on exactly the source of the trivialization. -/
theorem productHorizontalLift :
    ∀ x ∈ e.source,
      (∀ v : B, H B V e x v =
        mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) e.symm (e x) (v, 0)) ∧
      (∀ v : B, bundleD (B := B) (V := V) P.f x (H B V e x v) = v) ∧
      (∀ a : X → B, SmoothRealBaseAt P a x →
        SmoothTangentAt B V (fun y => H B V e y (a y)) x) ∧
      (h (B := B) (V := V) e x = complexExtension (H B V e x)) ∧
      (∀ z : CVec B, fiberDifferential P x (h (B := B) (V := V) e x z) = z) ∧
      (∀ a : X → CVec B, SmoothBaseAt B V P.f a x →
        SmoothComplexAt B V (fun y => h (B := B) (V := V) e y (a y)) x) :=
  fun _ hx => ⟨fun _ => rfl, rightInverse P he hx, smoothH P he hx,
    rfl, liftRightInverse P he hx, smoothLift P he hx⟩

end ComplexFiberBundle.Geometry.ComplexBundles.Trivialization

end
