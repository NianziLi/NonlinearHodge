import ComplexFiberBundle.Geometry.ChernConnections.ChernVerticalForm
import Mathlib.Geometry.Manifold.ContMDiff.Basic

namespace NzLean.RelativelyKahlerFibrations.Definition41

open NonlinearHodge.PaperGeometry.ChernConnection
open scoped Manifold ContDiff

/- Li–Sheng, arXiv:2602.13838v3, §4, Definition 4.1
   (def:fib_Riem, source line 1509).
   This defines the real metric underlying a fiberwise Kähler metric.
   For the parent Theorem 1.16 (= 6.32), the geometry of arbitrary curve
   families, moduli spaces and the nonabelian Hodge comparison remain open. -/

variable {X S Y E B V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- A smooth real fiber bundle with typical fiber Y. Over each open
    trivializing neighborhood U, the maps x ↦ (f x, φ x) and ψ are
    mutually inverse between the full preimage of U and U × Y.
    Smoothness of ψ is expressed jointly in the two input charts and
    the output chart. Continuity ensures that the output stays in that
    chart locally. -/
def IsSmoothBundleProjection (f : X → S) : Prop :=
  IsManifold 𝓘(ℝ,E) ∞ X ∧
  IsManifold 𝓘(ℝ,B) ∞ S ∧
  IsManifold 𝓘(ℝ,V) ∞ Y ∧
  Function.Surjective f ∧
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f ∧
  ∀ s : S, ∃ U : Set S, s ∈ U ∧ IsOpen U ∧
    ∃ (φ : X → Y) (ψ : S × Y → X),
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ φ (f ⁻¹' U) ∧
      ContinuousOn ψ {p : S × Y | p.1 ∈ U} ∧
      (∀ t ∈ U, ∀ y : Y,
        ContDiffAt ℝ ∞
          (fun p : B × V =>
            (chartAt E (ψ (t, y)))
              (ψ ((chartAt B t).symm p.1, (chartAt V y).symm p.2)))
          ((chartAt B t) t, (chartAt V y) y)) ∧
      (∀ x : X, f x ∈ U → ψ (f x, φ x) = x) ∧
      ∀ t ∈ U, ∀ y : Y, (f (ψ (t, y)), φ (ψ (t, y))) = (t, y)

/-- Smoothness of a bilinear tensor on the real vertical tangent bundle.
    In a local product trivialization the projection (b,v) ↦ (0,v)
    splits the vertical subbundle. Precomposing both arguments with this
    projection extends a smooth vertical tensor locally to an ambient
    tensor. Conversely, restricting a smooth ambient tensor gives a smooth
    vertical tensor. The coefficient map G varies smoothly in all the
    coordinates of X, including the base coordinates. -/
def IsSmoothVerticalForm {f : X → S}
    (g : VerticalForm (E := E) (B := B) f) : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ U ⊆ (chartAt E x).source ∧
    ∃ G : E → (E →L[ℝ] E →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ G ((chartAt E x) '' U) ∧
      ∀ y ∈ U, ∀ v w : VerticalTangent (E := E) (B := B) f y,
        let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) y
        g y v w = G ((chartAt E x) y) (D v.val) (D w.val)

/-- Definition 4.1. The imported VerticalForm consists of real bilinear
    forms on the actual kernels of df. Symmetry identifies these with
    sections of the symmetric square of the vertical cotangent bundle.
    Smoothness on X and strict positivity on every nonzero vertical vector
    give precisely a fiberwise Riemannian metric. -/
structure FiberwiseRiemannianMetric (f : X → S)
    (_hf : IsSmoothBundleProjection (E := E) (B := B) (V := V) (Y := Y) f) where
  g : VerticalForm (E := E) (B := B) f
  smooth : IsSmoothVerticalForm (E := E) (B := B) (f := f) g
  symmetric : ∀ (x : X) (v w : VerticalTangent (E := E) (B := B) f x),
    g x v w = g x w v
  positive : ∀ (x : X) (v : VerticalTangent (E := E) (B := B) f x),
    v ≠ 0 → 0 < g x v v

end NzLean.RelativelyKahlerFibrations.Definition41