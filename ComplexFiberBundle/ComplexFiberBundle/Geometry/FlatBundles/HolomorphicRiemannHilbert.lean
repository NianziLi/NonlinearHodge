import ComplexFiberBundle.Geometry.FlatBundles.HorizontalMonodromy
import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFlatLift

/-! # The holomorphic nonlinear Riemann–Hilbert equivalence

Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, Theorem 3.21, also stated as Theorem 1.8.

The category CompleteBundle carries the tangent splitting, local holomorphic
first integrals, holomorphic bundle charts and completeness of horizontal
lifts. CompleteBundle.ofFlatHolomorphicLift constructs the first integrals
from zero curvature in adapted coordinates. The horizontal products used
for continuation are obtained from completeness.

PathCover.universal supplies the universal covering for the suspension
construction. The morphism criterion identifies the differential category
with the fiberwise holomorphic flat maps of Lemma 3.20. The functor
restriction conjugates the monodromy action onto the actual level set.
The equations below identify its action with inverse parallel transport
in the paper's multiplication convention.
-/

open Filter Set CategoryTheory
open scoped Manifold ContDiff Topology unitInterval
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

section Loops

variable {T : Type u} [TopologicalSpace T] (s : T)

/-- Identify based path classes in traversal order with the fundamental
 group defined using categorical endomorphisms. Inversion accounts for
 the reversal of multiplication in the endomorphism monoid. -/
def traversalClass : Path.Homotopic.Quotient s s ≃ FundamentalGroup T s :=
  let e : Path.Homotopic.Quotient s s ≃ FundamentalGroup T s :=
    { toFun := fun p => End.of (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s from p)
      invFun := fun g => (show CategoryTheory.End (FundamentalGroupoid.mk s) from g).asHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let i : FundamentalGroup T s ≃ FundamentalGroup T s :=
    { toFun := fun g => g⁻¹
      invFun := fun g => g⁻¹
      left_inv := fun g => inv_inv g
      right_inv := fun g => inv_inv g }
  e.trans i

/-- Traversing p first and q second gives the product in the paper. -/
theorem traversalClass_trans (p q : Path.Homotopic.Quotient s s) :
    traversalClass s (p.trans q) = traversalClass s p * traversalClass s q := by
  let g (r : Path.Homotopic.Quotient s s) : FundamentalGroup T s :=
    End.of (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s from r)
  change (g q * g p)⁻¹ = (g p)⁻¹ * (g q)⁻¹
  rw [mul_inv_rev]

end Loops

private theorem actionInverse {Γ : Type u} [Group Γ]
    (R : ComplexManifold.Representations Γ) (g : Γ) (x : R.V.carrier) :
    (R.ρ (g⁻¹)).asHom.toFun ((R.ρ g).asHom.toFun x) = x ∧
      (R.ρ g).asHom.toFun ((R.ρ (g⁻¹)).asHom.toFun x) = x := by
  have h₁ : R.ρ (g⁻¹) * R.ρ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h₂ : R.ρ g * R.ρ (g⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  let ev (f : CategoryTheory.End R.V) := f.asHom.toFun x
  exact ⟨congrArg ev h₁, congrArg ev h₂⟩

/-- The based monodromy functor is an equivalence. Its objects have the
actual base fibers as underlying manifolds. The two inverse equations
express the convention ρ([γ]) = τ(γ)⁻¹. The unique horizontal continuation
is locally a holomorphic section whose derivative is the given splitting.
The map on morphisms is restriction to the base fiber. -/
theorem holomorphicRiemannHilbert (S : ComplexManifold.{u}) [ConnectedSpace S.carrier]
    (s : S.carrier) :
    (restriction S s).IsEquivalence ∧
    (∀ (X Y : CompleteBundle S) (F : X.total.carrier → Y.total.carrier),
      FiberwiseFlat X Y F ↔ ∃ m : X ⟶ Y, m.val.toFun = F) ∧
    (∀ X : CompleteBundle S, ((restriction S s).obj X).V = baseFiber X s) ∧
    (∀ p q : Path.Homotopic.Quotient s s,
      traversalClass s (p.trans q) = traversalClass s p * traversalClass s q) ∧
    (∀ (X : CompleteBundle S) (γ : Path s s) (x : Slice X s),
      let ρ := (((restriction S s).obj X).ρ
        (traversalClass s (Path.Homotopic.Quotient.mk γ))).asHom.toFun
      ρ (loopEndpoint X s γ x) = x ∧ loopEndpoint X s γ (ρ x) = x) ∧
    (∀ (X : CompleteBundle S) (γ : Path s s) (x : Slice X s),
      ∃ c : I → X.total.carrier, Parallel X γ c ∧ Continuous c ∧
        c 0 = x.val ∧ c 1 = (loopEndpoint X s γ x).val ∧
        (∀ d, Parallel X γ d → d 0 = x.val → d = c) ∧
        ∀ t : I, ∃ plaque : S.carrier → X.total.carrier,
          c =ᶠ[𝓝 t] plaque ∘ γ ∧
          ∀ᶠ b in 𝓝 (γ t), X.projection.toFun (plaque b) = b ∧
            MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,X.total.model) plaque b ∧
            ∀ v, mfderiv 𝓘(ℂ,S.model) 𝓘(ℂ,X.total.model) plaque b v =
              (X.lift (plaque b)).val v) ∧
    (∀ (X Y : CompleteBundle S) (m : X ⟶ Y) (x : Slice X s),
      ((restriction S s).map m).hom.toFun x =
        (⟨m.val.toFun x.val,(m.property.1 x.val).trans x.property⟩ : Slice Y s)) := by
  refine ⟨equivalence S s,fun X Y => homCriterion X Y,fun _ => rfl,
    traversalClass_trans s,?_,?_,fun X Y => restriction_apply X Y s⟩
  · intro X γ x
    exact actionInverse ((restriction S s).obj X) (loopClass s γ) x
  · intro X γ x
    obtain ⟨c,hc,h₀,h₁,hu⟩ := parallelMonodromy X γ x
    exact ⟨c,hc,parallelContinuous X γ hc,h₀,h₁,hu,localHorizontal X γ hc⟩

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end
