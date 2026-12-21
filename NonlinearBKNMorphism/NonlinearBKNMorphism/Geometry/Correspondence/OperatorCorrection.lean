import NonlinearBKNMorphism.Geometry.Correspondence.TangentOperators

/-!
# The correction term of the induced quotient splitting

The antiholomorphic graph changes by twice the vertical complex structure
applied to the lifted defect. Modulo the vertical antiholomorphic subspace
this gives exactly the negative of its (1,0) graph.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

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
  {I : TotalJ P} {K : TotalJ Q}

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.Curved Sections

namespace SmoothMorphism

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open DolbeaultModel

theorem lift_graph (d : QuotientDbar P) (x : X) (a : antiSpace B)
    (r : RealT B V x) (hr : bundleD (B := B) (V := V) P.f x r = vr a.val) :
    dbarLift P d x a = (P.T01 x).mkQ (vec r ((dolbeaultJ P d).J x r)) := by
  obtain ⟨H⟩ := horizontal_nonempty P
  change identifyQuotient P x (d.val x a) = _
  rw [(graphSplitting_iff (dolbeaultJ P d) H d).mpr rfl,
    graphSplitting_apply _ H x a r hr]
  rfl

variable (F : SmoothMorphism P Q) (d₀ d : QuotientDbar P) (D : QuotientDbar Q)

/-- The explicit subtraction in the original tangent quotient. -/
theorem induced_operator_correction (hi : F.FiberImmersion)
    (hp : F.Pseudoholomorphic (dolbeaultJ P d) (dolbeaultJ Q D))
    (x : X) (a : antiSpace B) (r : RealT B V x)
    (hr : bundleD (B := B) (V := V) P.f x r = vr a.val)
    (b : verticalSpace B V P.f x)
    (hb : F.dv x b = F.dbar (dolbeaultJ P d₀) (dolbeaultJ Q D) x r) :
    dbarLift P d x a = dbarLift P d₀ x a - includeVertical P x (graph10 P x b) := by
  rw [lift_graph d x a r hr,lift_graph d₀ x a r hr,
    F.inducedJ_correction _ _ _ hi hp x r b hb,eq_sub_iff_add_eq]
  change (P.T01 x).mkQ _ + (P.T01 x).mkQ (vec b.val (-(P.J x b)).val) = _
  rw [← map_add]
  apply (quotient_eq_iff (P.T01 x) _ _).mpr
  refine ⟨b,?_⟩
  apply vec_ext
  · change r + b.val - r = b.val
    abel
  · change ((dolbeaultJ P d₀).J x r + (2 : ℝ) • (P.J x b).val) +
      -(P.J x b).val - (dolbeaultJ P d₀).J x r = (P.J x b).val
    rw [two_smul]
    abel

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
