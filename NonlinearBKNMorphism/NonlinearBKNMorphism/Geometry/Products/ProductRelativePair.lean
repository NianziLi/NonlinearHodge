import NonlinearBKNMorphism.Geometry.Products.ProductFamily
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicOperators

/-!
# Relative holomorphicity of the product operators

The horizontal lifts of both real connections split in the paired charts.
Decomposition of their difference recovers the product Higgs and conjugate
fields, giving all four relative holomorphicity conditions of Lemma 6.2.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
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
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] productComplexBaseSmooth
attribute [local instance low] chartsProdFiber smoothProdFiber

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productPairRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q
local notation "L" => productConnection P Q H G

open NonlinearBKNMorphism.Linearization.Curved NzLean.DifferentialGeometry.Lemma232

theorem product_relative_lifts [PreconnectedSpace Y] [PreconnectedSpace U]
    (hp : RelativeLift (RealConnection.quotientPartial P H) ∧
      Lifting (RealConnection.quotientDbar P H))
    (hq : RelativeLift (RealConnection.quotientPartial Q G) ∧
      Lifting (RealConnection.quotientDbar Q G)) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RelativeLift (RealConnection.quotientPartial T L) ∧ Lifting (RealConnection.quotientDbar T L) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨O,ι,⟨c⟩⟩ := adapted_of_bundle P H
  obtain ⟨N,κ,⟨d⟩⟩ := adapted_of_bundle Q G
  let A := fun t : R => ProductFamily.region (O t.val.1) (N t.val.2)
  let I := fun t : R => ι t.val.1 × κ t.val.2
  let f : (t : R) → AdaptedCoordinates (P := T) L t (A t) (I t) :=
    fun t => ProductFamily.adapted P Q t (c t.val.1) (d t.val.2)
  apply (AdaptedCoordinates.relative_quotients_iff f L).mp
  intro t
  have h := (AdaptedCoordinates.relative_quotients_iff c H).mpr hp
  have k := (AdaptedCoordinates.relative_quotients_iff d G).mpr hq
  exact ProductFamily.relative P Q t (c t.val.1) (d t.val.2) H G (h t.val.1) (k t.val.2)

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)

/-- Test the two real connections of a prescribed smooth decomposition. -/
theorem relative_total_iff [PreconnectedSpace Y] (hs : SmoothConjugateField P φ) :
    let K := totalConnection P H θ φ hs
    RelativePair H θ φ ↔
      (RelativeLift (RealConnection.quotientPartial P H) ∧
        Lifting (RealConnection.quotientDbar P H)) ∧
      (RelativeLift (RealConnection.quotientPartial P K) ∧
        Lifting (RealConnection.quotientDbar P K)) := by
  let K := totalConnection P H θ φ hs
  have he := (ConnectionFields.equivalence P H).apply_symm_apply ⟨θ,φ,hs⟩
  have h₁ : ConnectionFields.theta P H K = θ := congrArg Prod.fst he
  have h₂ : ConnectionFields.thetaBar P H K = φ := congrArg (fun a => a.2.val) he
  have h := RelativePair.connections_iff (P := P) (H := H) (K := K)
  rw [h₁,h₂] at h
  exact h

/-- Relative holomorphicity of both lifted operators and both generators. -/
theorem productRelativePair [PreconnectedSpace Y] [PreconnectedSpace U]
    (r : RelativePair H θ φ) (s : RelativePair G η ψ) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RelativePair (P := T) L (productHiggs P Q θ η)
      (productConjugate P Q H G θ η φ ψ r.conjugate s.conjugate) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨ha,hb⟩ := (relative_total_iff P H θ φ r.conjugate).mp r
  obtain ⟨hc,hd⟩ := (relative_total_iff Q G η ψ s.conjugate).mp s
  apply (relative_total_iff T L _ _
    (productConjugate_smooth P Q H G θ η φ ψ r.conjugate s.conjugate)).mpr
  refine ⟨product_relative_lifts P Q H G ha hc,?_⟩
  rw [product_totalConnection]
  exact product_relative_lifts P Q _ _ hb hd

end
end NonlinearBKNMorphism.Products
