import NonlinearBKNMorphism.Geometry.Products.ProductTensors
import NonlinearBKNMorphism.Geometry.Products.ProductPseudoFlat
import NonlinearBKNMorphism.Geometry.Products.ProductComomentGeometry
import NonlinearBKNMorphism.Geometry.Products.ProductTotalCurvature

/-!
# The product of nonlinear harmonic bundles

The two input curvature equations give harmonicity on the saturated
factor charts. Pairing these charts and using their block formulas yields
the product presentation with the prescribed split comoment. This works
for every fiber dimension, including zero.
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

local instance productUnifiedRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

open NonlinearBKNMorphism.Coupling.Global

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)
  (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)
  {Ω : Subfibrations.TwoForm (B × V) X} {Λ : Subfibrations.TwoForm (B × W) Z}
  [PreconnectedSpace Y] [PreconnectedSpace U]
  (p : ComomentGeometry g H θ φ m Ω) (q : ComomentGeometry h G η ψ n Λ)

local instance productUnifiedFiberRank : FiniteDimensional ℂ (V × W) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (V × W)

local notation "Θ" => productHiggs P Q θ η
local notation "Ψ" => productConjugate P Q H G θ η φ ψ p.conjugate q.conjugate
local notation "K" => totalConnection P H θ φ p.conjugate
local notation "F" => totalConnection Q G η ψ q.conjugate
local notation "M" => productComoment P Q m n
local notation "ω" => productMetric P Q g h

omit [PreconnectedSpace Y] [PreconnectedSpace U] in
/-- The two global curvature equations do not require a choice of comoment. -/
theorem product_harmonic_equations (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)
    (hf : FlatConnection (P := P) (totalConnection P H θ φ hs))
    (hk : FlatConnection (P := Q) (totalConnection Q G η ψ hr))
    (hp : PseudoFlat H θ) (hq : PseudoFlat G η) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FlatConnection (P := T) (totalConnection T L Θ
      (productConjugate P Q H G θ η φ ψ hs hr) (productConjugate_smooth P Q H G θ η φ ψ hs hr)) ∧
      PseudoFlat L Θ :=
  ⟨product_total_flat P Q H G θ η φ ψ hs hr hf hk,product_pseudoFlat P Q H G θ η hp hq⟩

/-- A harmonic presentation built in the product charts themselves. -/
def productUnified (hf : FlatConnection (P := P) K) (hk : FlatConnection (P := Q) F)
    (hp : PseudoFlat H θ) (hq : PseudoFlat G η) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    UnifiedCharts.{u,max v v',w,max z z',max v v'} (P := T) ω L Θ Ψ (V × W) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let _ : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  let a := p.toRelativePair.axes p.domain
  let b := q.toRelativePair.axes q.domain
  let c := product_comomentGeometry P Q H G θ η φ ψ g h m n p q
  let O := fun t : R => ProductFamily.region (a.1 t.val.1) (b.1 t.val.2)
  let I := fun t : R => a.2.1 t.val.1 × b.2.1 t.val.2
  let e : (t : R) → AdaptedCoordinates (P := T) L t (O t) (I t) := fun t =>
    ProductFamily.adapted P Q t (a.2.2 t.val.1).coordinates (b.2.2 t.val.2).coordinates
  let d : (t : R) → HolomorphicAxes (P := T) L Θ Ψ M t (O t) (I t) := fun t =>
    ⟨e t,(e t).relative_of_quotients c.hpartial c.hdbar,
      (e t).relative_generators c.conjugate c.generators,c.domain.admissible L c.conjugate _⟩
  refine UnifiedCharts.of_operators d c.parallel c.equivariant c.vertical
    (RestrictedMetric.preserves_of_closed T (productTwo P Q Ω Λ) c.smooth c.closed c.induces) ?_
  intro t
  exact ProductFamily.harmonic_pair P Q t (a.2.2 t.val.1).coordinates (b.2.2 t.val.2).coordinates
    θ η φ ψ p.toRelativePair q.toRelativePair
    ((a.2.2 t.val.1).harmonic_of_curvatures hf hp) ((b.2.2 t.val.2).harmonic_of_curvatures hk hq)

theorem productUnified_moment (hf : FlatConnection (P := P) K) (hk : FlatConnection (P := Q) F)
    (hp : PseudoFlat H θ) (hq : PseudoFlat G η) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productUnified P Q H G θ η φ ψ g h m n p q hf hk hp hq).moment = M := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  unfold productUnified UnifiedCharts.of_operators
  dsimp only
  split <;> rfl

end
end NonlinearBKNMorphism.Products
