import NonlinearBKNMorphism.Geometry.Products.ProductFiberDomain
import NonlinearBKNMorphism.Geometry.Products.ProductParallelMoment
import NonlinearBKNMorphism.Geometry.Products.ProductPreservation
import NonlinearBKNMorphism.Geometry.Products.ProductRelativePair

/-! # The comoment assumptions of Lemma 6.2 for the product bundle -/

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

attribute [local instance] chartsProdFiber smoothProdFiber productComplexBaseSmooth

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productGeometryRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)

open Coupling.Global

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)
    (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)
    {Ω : Subfibrations.TwoForm (B × V) X} {Λ : Subfibrations.TwoForm (B × W) Z}

theorem product_comomentGeometry [PreconnectedSpace Y] [PreconnectedSpace U]
    (p : ComomentGeometry g H θ φ m Ω) (q : ComomentGeometry h G η ψ n Λ) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ComomentGeometry (P := T) (productMetric P Q g h) L (productHiggs P Q θ η)
      (productConjugate P Q H G θ η φ ψ p.conjugate q.conjugate)
      (productComoment P Q m n) (productTwo P Q Ω Λ) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact {
    toRelativePair := productRelativePair P Q H G θ η φ ψ p.toRelativePair q.toRelativePair
    domain := product_fiberDomain P Q H G θ η φ ψ p.conjugate q.conjugate m n p.domain q.domain
    vertical := product_relativeLaw P Q m n g h p.vertical q.vertical
    parallel := product_parallel_fiber P Q m n H G g h p.vertical q.vertical p.parallel q.parallel
    equivariant := product_equivariant_fiber P Q m n g h p.equivariant q.equivariant
    induces := product_induces P Q H G g h p.induces q.induces
    smooth := productTwo_smooth P Q p.smooth q.smooth
    closed := productTwo_closed P Q p.smooth q.smooth p.closed q.closed }

end
end NonlinearBKNMorphism.Products