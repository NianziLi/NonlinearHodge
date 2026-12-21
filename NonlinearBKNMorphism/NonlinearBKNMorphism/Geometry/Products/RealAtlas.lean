import NonlinearBKNMorphism.Geometry.Products.Projection
import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth atlas of the fiber product

The smooth chart data come from the local trivializations in
`ComplexFiberBundleOver`. We use the existing subspace topology.
-/
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Products
noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]

variable (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

/-- A smooth coordinate neighborhood adapted to the projection, with
the base chart prescribed. -/
structure AdaptedSmooth (x : X) (s : S) where
  a : OpenPartialHomeomorph X (B × V)
  mem : x ∈ a.source
  over : ∀ y ∈ a.source, P.f y ∈ (chartAt B s).source ∧ (a y).1 = chartAt B s (P.f y)
  forward : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ a a.source
  backward : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ a.symm a.target

theorem adaptedSmooth_exists (x : X) (s : S) (hx : P.f x = s) :
    Nonempty (AdaptedSmooth P x s) := by
  obtain ⟨A,e,hs,h⟩ := P.locallyTrivial s
  have he : x ∈ e.source := by rw [h.source_eq, Set.mem_preimage, hx]; exact hs
  let y := (e x).2
  let a := e.trans ((chartAt B s).prod (chartAt V y))
  refine ⟨⟨a, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨he, ?_, mem_chart_source V y⟩
    change (e x).1 ∈ (chartAt B s).source
    rw [h.over_base _ he, hx]
    exact mem_chart_source B s
  · intro u hu
    have hv : (e u).1 = P.f u := h.over_base _ hu.1
    exact ⟨hv ▸ (show (e u).1 ∈ (chartAt B s).source from hu.2.1), congrArg _ hv⟩
  · exact h.forward_smooth s y
  · exact (h.inverse_smooth s y).mono fun _ hw => ⟨hw.1.1,hw.1.2,hw.2⟩

theorem adaptedSmooth_transition {x x' : X} {s s' : S}
    (c : AdaptedSmooth P x s) (d : AdaptedSmooth P x' s') :
    ContDiffOn ℝ ∞ (d.a ∘ c.a.symm) {y | y ∈ c.a.target ∧ c.a.symm y ∈ d.a.source} := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact d.forward.comp' c.backward

def firstChart (t : Pairs P.f Q.f) : AdaptedSmooth P t.val.1 (P.f t.val.1) :=
  Classical.choice (adaptedSmooth_exists P _ _ rfl)

def secondChart (t : Pairs P.f Q.f) : AdaptedSmooth Q t.val.2 (P.f t.val.1) :=
  Classical.choice (adaptedSmooth_exists Q _ _ t.property.symm)

def smoothPair (t : Pairs P.f Q.f) : Adapted B V W t where
  base := chartAt B (P.f t.val.1)
  a := (firstChart P Q t).a
  b := (secondChart P Q t).a
  ha := (firstChart P Q t).mem
  hb := (secondChart P Q t).mem
  left := (firstChart P Q t).over
  right := (secondChart P Q t).over

/-- The smooth real manifold structure of Lemma 6.1 constructed on the
actual fiber product of the two given bundles. -/
theorem smooth_product :
    letI := fiberAtlas (smoothPair P Q)
    IsManifold 𝓘(ℝ, B × V × W) ∞ (Pairs P.f Q.f) :=
  product_manifold (smoothPair P Q)
    (fun t u => adaptedSmooth_transition P (firstChart P Q t) (firstChart P Q u))
    (fun t u => adaptedSmooth_transition Q (secondChart P Q t) (secondChart P Q u))

/-- The actual projection of the fiber product, using its preferred smooth charts. -/
theorem smooth_product_projection :
    letI := fiberAtlas (smoothPair P Q)
    ContMDiff 𝓘(ℝ, B × V × W) 𝓘(ℝ, B) ∞ (baseMap : Pairs P.f Q.f → S) :=
  smooth_projection (smoothPair P Q) P.smooth.continuous (fun _ => rfl)

theorem smooth_product_submersion (t : Pairs P.f Q.f) :
    letI := fiberAtlas (smoothPair P Q)
    Function.Surjective (mfderiv 𝓘(ℝ, B × V × W) 𝓘(ℝ, B) baseMap t) := by
  let _ := fiberAtlas (smoothPair P Q)
  intro b
  exact ⟨(b,0,0),projection_derivative (𝕜 := ℝ) (smoothPair P Q) P.smooth.continuous
    (fun _ => rfl) t (b,0,0)⟩

end
end NonlinearBKNMorphism.Products
