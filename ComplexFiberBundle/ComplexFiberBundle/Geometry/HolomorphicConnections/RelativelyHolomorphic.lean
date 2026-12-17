import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy

/-!
Source: arXiv:2602.13838v3, Introduction, Definition 1.2, line 278.

The paper defines a holomorphic fibration to be a holomorphic submersion
between complex manifolds. Both connection types below are indexed by
such a fibration. The project's ComplexManifold supplies finite-dimensional
complex models, compatible complex atlases, Hausdorffness and second
countability. Its HolomorphicMap supplies complex differentiability.

For the parent Theorem 3.5, comparison of the smoothness formulation here
with regularity in the adapted frames of pureConnectionEquiv is a separate
step. Theorem 1.16 (= 6.32) still requires the moduli spaces for arbitrary
curve families and the nonabelian Hodge comparison.
-/

noncomputable section

open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (SplitComplexification)

namespace NzLean.ComplexGeometry.Definition12

universe u

/-- A holomorphic fibration in the sense of the introduction. The
submersion condition is surjectivity of the actual complex differential
at every point. Local triviality over base opens is not required. -/
structure Fibration (M N : ComplexManifold.{u}) where
  hom : ComplexManifold.HolomorphicMap M N
  submersion : ∀ x : M.carrier, Function.Surjective
    (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) hom.toFun x)

section Coordinates

variable {E B X S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- In real coordinates the pair (p,q) stores (p, toConj q).
The differential of the inverse chart acts on both summands. -/
def fromSplitChart (x : X) (z : E) (v : E × E) :
    SplitComplexification (TangentSpace 𝓘(ℂ,E) ((chartAt E x).symm z)) :=
  ComplexConnections.projection
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x).symm z).toLinearMap
    (v.1, ComplexConnections.toConj v.2)

/-- Express a complexified tangent vector in the indicated chart,
retaining the underlying real coordinates of the conjugate summand. -/
def toSplitChart (x y : X)
    (w : SplitComplexification (TangentSpace 𝓘(ℂ,E) y)) : E × E :=
  let v := ComplexConnections.projection
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x) y).toLinearMap w
  (v.1, ComplexConnections.ofConj v.2)

/-- Smoothness of a bundle map from the pulled-back complexified tangent
bundle of S to the complexified tangent bundle of X. Real smoothness is
tested in the tangent trivializations on the common chart domains. -/
def IsSmoothSplitLift (f : X → S)
    (L : (y : X) → SplitComplexification (TangentSpace 𝓘(ℂ,B) (f y)) →
      SplitComplexification (TangentSpace 𝓘(ℂ,E) y)) : Prop :=
  ∀ (x : X) (s : S),
    ContDiffOn ℝ ∞
      (fun p : E × (B × B) =>
        let y := (chartAt E x).symm p.1
        let u := fromSplitChart (E := B) s ((chartAt B s) (f y)) p.2
        toSplitChart (E := E) x y (L y u))
      {p : E × (B × B) | p.1 ∈ (chartAt E x).target ∧
        f ((chartAt E x).symm p.1) ∈ (chartAt B s).source}

/-- Complex-linear extension of the real directional derivative in split
coordinates. For a direction (p, toConj q), its real and imaginary tangent
vectors are a = (p+q)/2 and b = i(q-p)/2. Multiplication by i on the
output acts by i on the first slot and by -i on the stored second slot. -/
def splitDirectional (W : E → E × E) (z : E) (v : E × E) : E × E :=
  let a := (1 / 2 : ℂ) • (v.1 + v.2)
  let b := (Complex.I / 2) • (v.2 - v.1)
  let da := fderiv ℝ W z a
  let db := fderiv ℝ W z b
  (da.1 + Complex.I • db.1, da.2 - Complex.I • db.2)

/-- The complexified Lie bracket in a holomorphic coordinate chart,
with the convention [V,W] = DW(V) - DV(W). -/
def splitLieBracket (V W : E → E × E) (z : E) : E × E :=
  splitDirectional W z (V z) - splitDirectional V z (W z)

end Coordinates

variable {M N : ComplexManifold.{u}}

/-- Definition 1.2, first sentence. A complex connection on the given
holomorphic submersion is a smooth family of complex-linear right
inverses of its complexified differential. -/
structure ComplexConnection (f : Fibration M N) where
  lift : (x : M.carrier) → ComplexConnections.RightInverse
    (ComplexConnections.projection
      (TangentSequence.projection (E := M.model) (B := N.model) f.hom.toFun x))
  smooth : IsSmoothSplitLift (E := M.model) (B := N.model) f.hom.toFun
    (fun x u => (lift x).val u)

/-- Purity requires both off-diagonal blocks of the same lift to vanish.
The project's PureSplitting expresses these two conditions together with
the right inverse equation. -/
def ComplexConnection.IsPure {f : Fibration M N}
    (D : ComplexConnection f) : Prop :=
  ∀ x : M.carrier, ∃ p : ComplexConnections.PureSplitting
      (TangentSequence.projection (E := M.model) (B := N.model) f.hom.toFun x),
    (D.lift x).val = p.val

/-- Definition 1.2, the (1,0)-connection. The projection equation combines
splitting of the first projection with vanishing of the second projection.
The lift may have a conjugate vertical component. Smoothness is tested
after extension by zero on the conjugate base summand, whose restriction
along the first inclusion recovers the original lift. -/
structure OneZeroConnection (f : Fibration M N) where
  lift : (x : M.carrier) → TangentSpace 𝓘(ℂ,N.model) (f.hom.toFun x) →ₗ[ℂ]
    SplitComplexification (TangentSpace 𝓘(ℂ,M.model) x)
  smooth : IsSmoothSplitLift (E := M.model) (B := N.model) f.hom.toFun
    (fun x u => lift x u.1)
  projects : ∀ (x : M.carrier) (u : TangentSpace 𝓘(ℂ,N.model) (f.hom.toFun x)),
    ComplexConnections.projection
      (TangentSequence.projection (E := M.model) (B := N.model) f.hom.toFun x)
      (lift x u) = (u, 0)

/-- The conjugate vertical tangent space inside the second summand of
the complexified tangent space. Its source is the kernel of the actual
differential of the holomorphic fibration. -/
def barredVertical (f : Fibration M N) (x : M.carrier) :
    Submodule ℂ (SplitComplexification (TangentSpace 𝓘(ℂ,M.model) x)) :=
  LinearMap.range
    ((LinearMap.inr ℂ (TangentSpace 𝓘(ℂ,M.model) x)
      (ComplexConnections.Conj (TangentSpace 𝓘(ℂ,M.model) x))).comp
      (ComplexConnections.conjMap
        (TangentSequence.Vertical (E := M.model) (B := N.model) f.hom.toFun x).subtype))

/-- The submodule sum in the bracket condition is an internal direct sum.
The first component of a conjugate vertical vector is zero, whereas df
recovers the input from the first component of a horizontal lift. -/
theorem OneZeroConnection.intersection_eq_zero {f : Fibration M N}
    (D : OneZeroConnection f) (x : M.carrier)
    (w : SplitComplexification (TangentSpace 𝓘(ℂ,M.model) x))
    (hv : w ∈ barredVertical f x)
    (hh : w ∈ LinearMap.range (D.lift x)) : w = 0 := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hh
  have hw : w.1 = 0 := (congrArg Prod.fst ha).symm
  have hp : TangentSequence.projection (E := M.model) (B := N.model) f.hom.toFun x
      (D.lift x b).1 = b := congrArg Prod.fst (D.projects x b)
  rw [hb, hw, map_zero] at hp
  rw [← hb, ← hp, map_zero]

/-- Definition 1.2, last sentence. Test every pair of smooth local sections
of the conjugate vertical distribution and the image of the (1,0)-lift.
Their complexified Lie bracket must belong to the internal direct sum of
these distributions at every point. Values outside the open coordinate
domain U are unrestricted. -/
def OneZeroConnection.RelativelyHolomorphic {f : Fibration M N}
    (D : OneZeroConnection f) : Prop :=
  ∀ (x : M.carrier) (U : Set M.model),
    IsOpen U → U ⊆ (chartAt M.model x).target →
    ∀ (V W : M.model → M.model × M.model),
      ContDiffOn ℝ ∞ V U → ContDiffOn ℝ ∞ W U →
      (∀ z ∈ U, fromSplitChart (E := M.model) x z (V z) ∈
        barredVertical f ((chartAt M.model x).symm z)) →
      (∀ z ∈ U, fromSplitChart (E := M.model) x z (W z) ∈
        LinearMap.range (D.lift ((chartAt M.model x).symm z))) →
      ∀ z ∈ U, fromSplitChart (E := M.model) x z (splitLieBracket V W z) ∈
        (barredVertical f ((chartAt M.model x).symm z) ⊔
          LinearMap.range (D.lift ((chartAt M.model x).symm z)))

end NzLean.ComplexGeometry.Definition12

end
