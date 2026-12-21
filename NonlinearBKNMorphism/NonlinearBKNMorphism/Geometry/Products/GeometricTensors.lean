import NonlinearBKNMorphism.Geometry.Products.TangentAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComplex

/-!
# Componentwise tensors on the actual fiber product

Transport the kernel formulas along the differential of the inclusion.
The two projection derivatives determine the almost complex structure,
the metric, the horizontal lift and the Higgs tensor.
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
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

local instance tensorRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "D" => B × V × W
local notation "ID" => 𝓘(ℝ,B × V × W)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)

variable (t : FiberProduct P Q)

/-- Product structure on the actual tangent of the fiber product. -/
def productJ (I : TotalJ P) (K : TotalJ Q) :
    letI := fiberAtlas (smoothPair P Q)
    AlmostComplex D (FiberProduct P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let e := tangentEquiv P Q
  refine ⟨fun t => (e t).symm.toLinearMap.comp ((pairJ t I K).comp (e t).toLinearMap),?_⟩
  intro x v
  change (e x).symm (pairJ x I K (e x ((e x).symm (pairJ x I K (e x v))))) = -v
  rw [(e x).apply_symm_apply,pairJ_square,map_neg]
  exact congrArg Neg.neg ((e x).symm_apply_apply (show D from v))

theorem productJ_val (I : TotalJ P) (K : TotalJ Q) (v : D) :
    letI := fiberAtlas (smoothPair P Q)
    tangentEquiv P Q t ((productJ P Q I K).J t v) = pairJ t I K (tangentEquiv P Q t v) :=
  (tangentEquiv P Q t).apply_symm_apply _

theorem projections_pseudo (I : TotalJ P) (K : TotalJ Q) :
    letI := fiberAtlas (smoothPair P Q)
    PseudoHolomorphic (productJ P Q I K) (Cartesian.onTotal P I) («over» P.f Q.f) ∧
      PseudoHolomorphic (productJ P Q I K) (Cartesian.onTotal Q K) (forget P.f Q.f) := by
  let _ := fiberAtlas (smoothPair P Q)
  constructor
  · intro x v
    have h := congrArg (fun a : fiberTangent P Q x => a.val.1) (productJ_val P Q x I K v)
    exact h
  · intro x v
    have h := congrArg (fun a : fiberTangent P Q x => a.val.2) (productJ_val P Q x I K v)
    exact h

def relativeJ :
    letI := fiberAtlas (smoothPair P Q)
    VerticalEnd B (V × W) (projection P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let e := relativeEquiv P Q
  exact fun x => (e x).symm.toLinearMap.comp ((verticalJ x).comp (e x).toLinearMap)

theorem relativeJ_val :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v : verticalSpace B (V × W) (projection P Q) t,
      relativeEquiv P Q t (relativeJ P Q t v) = verticalJ t (relativeEquiv P Q t v) := by
  intro v
  exact (relativeEquiv P Q t).apply_symm_apply _

theorem productJ_vertical (I : TotalJ P) (K : TotalJ Q) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v : verticalSpace B (V × W) (projection P Q) t,
      (productJ P Q I K).J t v.val = (relativeJ P Q t v).val := by
  let _ := fiberAtlas (smoothPair P Q)
  intro v
  apply (tangentEquiv P Q t).injective
  refine (productJ_val P Q t I K v.val).trans ?_
  change pairJ t I K (verticalIncl t (relativeEquiv P Q t v)) =
    verticalIncl t (relativeEquiv P Q t (relativeJ P Q t v))
  rw [pairJ_vertical,relativeJ_val]

theorem relativeJ_square :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v : verticalSpace B (V × W) (projection P Q) t,
      relativeJ P Q t (relativeJ P Q t v) = -v := by
  let _ := fiberAtlas (smoothPair P Q)
  intro v
  apply (relativeEquiv P Q t).injective
  rw [relativeJ_val,relativeJ_val,map_neg]
  exact Prod.ext (P.square _ _) (Q.square _ _)

/-- Orthogonal sum of the relative forms under the two projections. -/
def relativeForm (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    letI := fiberAtlas (smoothPair P Q)
    verticalSpace B (V × W) (projection P Q) t →ₗ[ℝ]
      verticalSpace B (V × W) (projection P Q) t →ₗ[ℝ] ℝ := by
  let _ := fiberAtlas (smoothPair P Q)
  let e := (relativeEquiv P Q t).toLinearMap
  exact (pairMetric t g h).compl₁₂ e e

theorem relativeForm_alt (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    letI := fiberAtlas (smoothPair P Q)
    (relativeForm P Q t g h).IsAlt :=
  fun v => pairMetric_alt t g h (relativeEquiv P Q t v)

theorem relativeForm_invariant (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v w, relativeForm P Q t g h (relativeJ P Q t v) (relativeJ P Q t w) =
      relativeForm P Q t g h v w := by
  let _ := fiberAtlas (smoothPair P Q)
  intro v w
  change pairMetric t g h (relativeEquiv P Q t (relativeJ P Q t v))
    (relativeEquiv P Q t (relativeJ P Q t w)) = _
  rw [relativeJ_val,relativeJ_val,pairMetric_invariant]
  rfl

theorem relativeForm_pos (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v, v ≠ 0 → 0 < relativeForm P Q t g h v (relativeJ P Q t v) := by
  let _ := fiberAtlas (smoothPair P Q)
  intro v hv
  change 0 < pairMetric t g h (relativeEquiv P Q t v)
    (relativeEquiv P Q t (relativeJ P Q t v))
  rw [relativeJ_val]
  exact pairMetric_pos t g h _ ((relativeEquiv P Q t).map_ne_zero_iff.mpr hv)

/-- The product Higgs map on the actual vertical tangent. -/
def relativeTheta (θ : HiggsTensor P) (η : HiggsTensor Q) :
    letI := fiberAtlas (smoothPair P Q)
    B →ₗ[ℝ] verticalSpace B (V × W) (projection P Q) t := by
  let _ := fiberAtlas (smoothPair P Q)
  exact (relativeEquiv P Q t).symm.toLinearMap.comp (pairTheta t θ η)

theorem relativeTheta_val (θ : HiggsTensor P) (η : HiggsTensor Q) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    relativeEquiv P Q t (relativeTheta P Q t θ η b) = pairTheta t θ η b :=
  (relativeEquiv P Q t).apply_symm_apply _

theorem relativeTheta_complex (θ : HiggsTensor P) (η : HiggsTensor Q) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    relativeTheta P Q t θ η (Complex.I • b) = relativeJ P Q t (relativeTheta P Q t θ η b) := by
  let _ := fiberAtlas (smoothPair P Q)
  apply (relativeEquiv P Q t).injective
  rw [relativeJ_val,relativeTheta_val,relativeTheta_val,pairTheta_complex]

def productLift (H : Horizontal P) (G : Horizontal Q) : B →ₗ[ℝ] D :=
  (tangentEquiv P Q t).symm.toLinearMap.comp (pairLift t H G)

theorem productLift_val (H : Horizontal P) (G : Horizontal Q) (b : B) :
    tangentEquiv P Q t (productLift P Q t H G b) = pairLift t H G b :=
  (tangentEquiv P Q t).apply_symm_apply _

theorem productLift_base (H : Horizontal P) (G : Horizontal Q) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    bundleD (B := B) (V := V × W) (projection P Q) t (productLift P Q t H G b) = b :=
  (tangent_base P Q t _).symm.trans ((congrArg (baseD t) (productLift_val P Q t H G b)).trans
    (pairLift_base t H G b))

variable (Ω : RealT B V t.val.1 →ₗ[ℝ] RealT B V t.val.1 →ₗ[ℝ] ℝ)
    (η : RealT B W t.val.2 →ₗ[ℝ] RealT B W t.val.2 →ₗ[ℝ] ℝ)

/-- The sum of pullbacks of the total forms. -/
def productForm : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  (totalForm t Ω η).compl₁₂ (tangentEquiv P Q t).toLinearMap (tangentEquiv P Q t).toLinearMap

theorem productForm_val (v w : D) :
    letI := fiberAtlas (smoothPair P Q)
    productForm P Q t Ω η v w =
      Ω (realD D (B × V) («over» P.f Q.f) t v) (realD D (B × V) («over» P.f Q.f) t w) +
      η (realD D (B × W) (forget P.f Q.f) t v) (realD D (B × W) (forget P.f Q.f) t w) :=
  rfl

theorem productLift_orthogonal (H : Horizontal P) (G : Horizontal Q)
    (hH : ∀ b (v : verticalSpace B V P.f t.val.1), Ω (H.lift t.val.1 b) v.val = 0)
    (hG : ∀ b (w : verticalSpace B W Q.f t.val.2), η (G.lift t.val.2 b) w.val = 0)
    (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ w : verticalSpace B (V × W) (projection P Q) t,
      productForm P Q t Ω η (productLift P Q t H G b) w.val = 0 := by
  let _ := fiberAtlas (smoothPair P Q)
  intro w
  change totalForm t Ω η (tangentEquiv P Q t (productLift P Q t H G b))
    (verticalIncl t (relativeEquiv P Q t w)) = 0
  rw [productLift_val]
  exact product_horizontal t Ω η H G hH hG b _

theorem productForm_horizontal (H : Horizontal P) (G : Horizontal Q) (a b : B) :
    productForm P Q t Ω η (productLift P Q t H G a) (productLift P Q t H G b) =
      Ω (H.lift t.val.1 a) (H.lift t.val.1 b) + η (G.lift t.val.2 a) (G.lift t.val.2 b) := by
  change totalForm t Ω η (tangentEquiv P Q t (productLift P Q t H G a))
    (tangentEquiv P Q t (productLift P Q t H G b)) = _
  rw [productLift_val,productLift_val]
  rfl

end
end NonlinearBKNMorphism.Products
