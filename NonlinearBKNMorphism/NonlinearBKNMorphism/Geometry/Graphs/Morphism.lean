import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import NonlinearBKNMorphism.Algebra.Hermitian.Linear

/-!
# Morphisms over the base and their graphs

Li–Sheng, §6, `def:fiberwise_hol_morphism` and `lem:graph_subfib`.
We use the relative complex structures of the first paper, via the
Cauchy–Riemann equation on the kernel of the real manifold derivative.
The differential of the graph is calculated in the ambient product.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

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
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

/-- A smooth morphism over the base in the sense of §6.2. -/
structure SmoothMorphism (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver B W Z S U) where
  map : X → Z
  smooth : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B × W) ∞ map
  over : Q.f ∘ map = P.f

namespace SmoothMorphism

variable (F : SmoothMorphism P Q)

theorem over_apply (x : X) : Q.f (F.map x) = P.f x :=
  congrFun F.over x

/-- The graph, with codomain restricted to the fiber product. -/
def graphMap (x : X) : {p : X × Z // P.f p.1 = Q.f p.2} :=
  ⟨(x, F.map x), (F.over_apply x).symm⟩

theorem graph_smooth :
    ContMDiff 𝓘(ℝ, B × V) ((𝓘(ℝ, B × V)).prod 𝓘(ℝ, B × W)) ∞
      (fun x => (F.graphMap x).val) :=
  contMDiff_id.prodMk F.smooth

/-- The real manifold derivative. -/
def d (x : X) : RealT B V x →ₗ[ℝ] RealT B W (F.map x) :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × W) F.map x).toLinearMap

theorem d_over (x : X) (a : RealT B V x) :
    bundleD (B := B) (V := W) Q.f (F.map x) (F.d x a) =
      bundleD (B := B) (V := V) P.f x a := by
  have h := mfderiv_comp x (Q.smooth.mdifferentiable (by decide) (F.map x))
    (F.smooth.mdifferentiable (by decide) x)
  change (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) (Q.f ∘ F.map) x : (B × V) →L[ℝ] B) = _ at h
  rw [F.over] at h
  exact congrArg (fun l : B × V →L[ℝ] B => l a) h.symm

theorem d_graph (x : X) (a : RealT B V x) :
    (mfderiv 𝓘(ℝ, B × V) ((𝓘(ℝ, B × V)).prod 𝓘(ℝ, B × W))
      (fun y => (F.graphMap y).val) x a : (B × V) × (B × W)) = (a, F.d x a) := by
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, B × V)) (x := x))
    (F.smooth.mdifferentiable (by decide) x)
  rw [mfderiv_id] at h
  exact congrArg (fun l : B × V →L[ℝ] (B × V) × (B × W) => l a) h

theorem graph_immersion (x : X) :
    Function.Injective (mfderiv 𝓘(ℝ, B × V)
      ((𝓘(ℝ, B × V)).prod 𝓘(ℝ, B × W)) (fun y => (F.graphMap y).val) x) := by
  intro a b h
  exact congrArg Prod.fst ((F.d_graph x a).symm.trans (h.trans (F.d_graph x b)))

/-- The vertical differential is the restriction to the two vertical
kernels. Its codomain uses the point of the pullback. -/
def dv (x : X) : verticalSpace B V P.f x →ₗ[ℝ] verticalSpace B W Q.f (F.map x) :=
  ((F.d x).comp (verticalSpace B V P.f x).subtype).codRestrict _ fun a => by
    rw [LinearMap.mem_ker]
    exact (F.d_over x a.val).trans a.property

@[simp] theorem dv_val (x : X) (a : verticalSpace B V P.f x) :
    (F.dv x a).val = F.d x a.val := rfl

/-- Cauchy–Riemann on each fiber. -/
def FiberwiseHolomorphic : Prop :=
  ∀ x a, F.dv x (P.J x a) = Q.J (F.map x) (F.dv x a)

/-- The two nonautomatic fiber conditions in the definition of a
sub-fibration, in product coordinates. The source projection is unchanged. -/
def GraphFiberImmersion : Prop :=
  ∀ x, Function.Injective (graphLift (F.dv x)) ∧
    ∀ a, graphLift (F.dv x) (P.J x a) =
      (P.J x (graphLift (F.dv x) a).1, Q.J (F.map x) (graphLift (F.dv x) a).2)

theorem graph_subfibration_iff : F.GraphFiberImmersion ↔ F.FiberwiseHolomorphic := by
  constructor
  · intro h x a
    exact congrArg Prod.snd ((h x).2 a)
  · intro h x
    exact ⟨graphLift_injective _, fun a => Prod.ext rfl (h x a)⟩

theorem maps_T10 (h : F.FiberwiseHolomorphic) (x : X) (a : P.T10 x) :
    cMap (F.d x) a.val ∈ Q.T10 (F.map x) := by
  obtain ⟨k,hk⟩ := a.property
  refine ⟨F.dv x k, ?_⟩
  rw [hk]
  apply vec_ext
  · rfl
  · change F.d x (-(P.J x k).val) = -(Q.J (F.map x) (F.dv x k)).val
    rw [map_neg, ← h x k, dv_val]

/-- In the convention of the first paper, the actual complex-linear
vertical differential on the positive imaginary eigenspaces. -/
def verticalDifferential (h : F.FiberwiseHolomorphic) (x : X) :
    P.T10 x →ₗ[ℂ] Q.T10 (F.map x) :=
  ((cMap (F.d x)).comp (P.T10 x).subtype).codRestrict _ (F.maps_T10 h x)

/-- The complex relative tangent image of the graph. -/
theorem vertical_graph_range (h : F.FiberwiseHolomorphic) (x : X) :
    LinearMap.range (graphLift (F.verticalDifferential h x)) =
      (F.verticalDifferential h x).graph :=
  graphLift_range _

/-- The fiber of the normal bundle as an actual quotient. -/
def graphNormal (h : F.FiberwiseHolomorphic) (x : X) :
    ((P.T10 x × Q.T10 (F.map x)) ⧸ (F.verticalDifferential h x).graph) ≃ₗ[ℂ]
      Q.T10 (F.map x) :=
  normalEquiv (F.verticalDifferential h x)

theorem graphNormal_mk (h : F.FiberwiseHolomorphic) (x : X)
    (a : P.T10 x) (b : Q.T10 (F.map x)) :
    F.graphNormal h x (Submodule.Quotient.mk (a,b)) = b - F.verticalDifferential h x a :=
  normalEquiv_mk _ _

end SmoothMorphism

end

end NonlinearBKNMorphism.Graphs
