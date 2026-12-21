import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorPullback

/-!
# The Chern connection along a section of a holomorphic vector bundle

Use the Hermitian metric on the linear fibers, pulled back to the
vertical kernel by vertical translation. The real pullback preserves it
and its (0,1) part is the ordinary antiholomorphic derivative in each
holomorphic frame.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

universe u
variable {B V : Type u} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  {A : Atlas B S V ι} {s : S} {i j : ι}

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

/-- A holomorphic frame atlas, expressed in preferred base coordinates. -/
def Holomorphic (A : Atlas B S V ι) : Prop :=
  ∀ i j s, s ∈ A.baseSet i → s ∈ A.baseSet j →
    DifferentiableAt ℂ (A.transition i j s) (chartAt B s s)

/-- An Hermitian metric in the preferred linear frames, smoothly varying
in all frames. The second argument is complex linear. -/
structure Hermitian (A : Atlas B S V ι) where
  inner : S → V → V → ℂ
  add : ∀ s x y z, inner s x (y + z) = inner s x y + inner s x z
  scale : ∀ s x y (c : ℂ), inner s x (c • y) = c * inner s x y
  conj : ∀ s x y, inner s y x = star (inner s x y)
  pos : ∀ s x, x ≠ 0 → 0 < (inner s x x).re
  smooth : ∀ i s, s ∈ A.baseSet i → ∀ x y : V,
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞
      (fun t => inner t (A.unframe i t x) (A.unframe i t y)) s

/-- The vertical metric is constant along a single vector space fiber. -/
def Hermitian.vertical (h : Hermitian A) (s : S) (z : V)
    (r t : A.Vertical s z) : ℂ :=
  h.inner s ((A.iota s z).symm r) ((A.iota s z).symm t)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem Hermitian.vertical_iota (h : Hermitian A) (s : S) (z r t : V) :
    h.vertical s z (A.iota s z r) (A.iota s z t) = h.inner s r t := by
  simp only [vertical,LinearEquiv.symm_apply_apply]

namespace Connection

variable (D : Connection A)

/-- The usual two conditions of the Chern connection. -/
structure Chern (h : Hermitian A) : Prop where
  holomorphic : A.Holomorphic
  bar : ∀ i s, s ∈ A.baseSet i → ∀ v, D.part false i s v (chartAt B s s) = 0
  metric : ∀ W Z : S → V, A.Smooth W → A.Smooth Z → ∀ s v,
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,ℂ) (fun t => h.inner t (W t) (Z t)) s v =
      h.inner s (D.covariant W s v) (Z s) + h.inner s (W s) (D.covariant Z s v)

/-- Sum of the two type components of the geometric pullback. -/
def pullbackReal (u : S → V) (W : A.Along u) (s : S) (v : B) : A.Vertical s (u s) :=
  D.pullback true u W s v + D.pullback false u W s v

private theorem split_sum (r t : V) : splitC true r t + splitC false r t = r := by
  change (2 : ℂ)⁻¹ • (r - Complex.I • t) + (2 : ℂ)⁻¹ • (r + Complex.I • t) = _
  rw [← smul_add,show r - Complex.I • t + (r + Complex.I • t) = r + r by abel,
    ← two_smul ℂ r,smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul]

theorem pullbackReal_eq (u : S → V) {W : S → V} (hW : A.Smooth W) (s : S) (v : B) :
    D.pullbackReal u (A.alongEquiv u W) s v = A.iota s (u s) (D.covariant W s v) := by
  rw [pullbackReal,D.pullback_eq,D.pullback_eq,← map_add,D.deriv_eq true hW,
    D.deriv_eq false hW,split_sum]

variable {D} {h : Hermitian A}

theorem Chern.pullback_metric (hd : D.Chern h) (u : S → V) (W Z : A.Along u)
    (hW : A.Smooth ((A.alongEquiv u).symm W)) (hZ : A.Smooth ((A.alongEquiv u).symm Z))
    (s : S) (v : B) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,ℂ) (fun t => h.vertical t (u t) (W t) (Z t)) s v =
      h.vertical s (u s) (D.pullbackReal u W s v) (Z s) +
      h.vertical s (u s) (W s) (D.pullbackReal u Z s v) := by
  obtain ⟨W,rfl⟩ := (A.alongEquiv u).surjective W
  obtain ⟨Z,rfl⟩ := (A.alongEquiv u).surjective Z
  rw [LinearEquiv.symm_apply_apply] at hW hZ
  rw [D.pullbackReal_eq u hW,D.pullbackReal_eq u hZ]
  exact hd.metric W Z hW hZ s v

theorem Chern.pullback_bar (hd : D.Chern h) (hi : s ∈ A.baseSet i)
    (u : S → V) {W : A.Along u} (hW : A.Smooth ((A.alongEquiv u).symm W)) (v : B) :
    A.readVertical i (D.pullback false u W s v) =
      delta false (A.localValue ((A.alongEquiv u).symm W) i s) (chartAt B s s) v := by
  rw [D.pullback_any_frame false hi u hW,vectorPullback,classical,hd.bar i s hi]
  simp

end Connection
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
