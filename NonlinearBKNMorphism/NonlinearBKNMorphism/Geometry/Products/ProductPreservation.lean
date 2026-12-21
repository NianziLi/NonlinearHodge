import NonlinearBKNMorphism.Geometry.Products.ProductMetric
import NonlinearBKNMorphism.Geometry.Products.ProductConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.MixedBaseChange

/-! # Symplecticity and inducing forms on the product bundle -/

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

local instance productPreservationRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open SmoothMorphism

set_option maxHeartbeats 1500000


variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "L" => realHorizontal P H
local notation "K" => realHorizontal Q G

open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "U₀" => productBundle P Q
local notation "A" => productConnection P Q H G

variable {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm (B × W) Z}

/-- The sum of the actual pullbacks through the two projections. -/
def productTwo (Ω : Subfibrations.TwoForm (B × V) X) (η : Subfibrations.TwoForm (B × W) Z) :
    letI := fiberAtlas (smoothPair P Q)
    Subfibrations.TwoForm E R := by
  let _ := fiberAtlas (smoothPair P Q)
  exact pullTwo E π₁ Ω + pullTwo E π₂ η

theorem productTwo_smooth (h : SmoothTwo Ω) (k : SmoothTwo η) :
    letI := fiberAtlas (smoothPair P Q)
    SmoothTwo (productTwo P Q Ω η) := by
  let _ := fiberAtlas (smoothPair P Q)
  have d := product_smooth P Q
  intro n p U ho hp
  exact (SmoothTwo.pull d.left h p U ho hp).add (SmoothTwo.pull d.right k p U ho hp)

theorem productTwo_closed (h : SmoothTwo Ω) (k : SmoothTwo η)
    (hc : ClosedTwo Ω) (kc : ClosedTwo η) :
    letI := fiberAtlas (smoothPair P Q)
    ClosedTwo (productTwo P Q Ω η) := by
  let _ := fiberAtlas (smoothPair P Q)
  have d := product_smooth P Q
  intro n p U ho hp t ht
  have h₁ := ((SmoothTwo.pull d.left h p U ho hp).contDiffAt
    (ho.mem_nhds ht)).differentiableAt (by simp)
  have h₂ := ((SmoothTwo.pull d.right k p U ho hp).contDiffAt
    (ho.mem_nhds ht)).differentiableAt (by simp)
  change extDeriv (onPlot (pullTwo E π₁ Ω) p + onPlot (pullTwo E π₂ η) p) t = 0
  rw [extDeriv_add h₁ h₂,ClosedTwo.pull d.left hc p U ho hp t ht,
    ClosedTwo.pull d.right kc p U ho hp t ht,add_zero]

theorem productTwo_type (I : TotalJ P) (J : TotalJ Q)
    (h : TypeEleven (Cartesian.onTotal P I) Ω) (k : TypeEleven (Cartesian.onTotal Q J) η) :
    letI := fiberAtlas (smoothPair P Q)
    TypeEleven (productJ P Q I J) (productTwo P Q Ω η) := by
  let _ := fiberAtlas (smoothPair P Q)
  have d := projections_pseudo P Q I J
  simpa only [one_smul,productTwo] using (TypeEleven.pull d.1 h).addScaled (TypeEleven.pull d.2 k) 1

theorem productTwo_apply (x : R) (u v : E) :
    letI := fiberAtlas (smoothPair P Q)
    productTwo P Q Ω η x ![u,v] =
      productForm P Q x (bilinear (val Ω x.val.1)) (bilinear (val η x.val.2)) u v := by
  let _ := fiberAtlas (smoothPair P Q)
  change pullTwo E π₁ Ω x ![u,v] + pullTwo E π₂ η x ![u,v] = _
  erw [pullTwo_apply,pullTwo_apply]
  rfl

theorem productTwo_mixed (h : SmoothTwo Ω) (k : SmoothTwo η)
    (hc : MixedClosed E B P.f Ω) (kc : MixedClosed E B Q.f η) :
    letI := fiberAtlas (smoothPair P Q)
    MixedClosed E B (projection P Q) (productTwo P Q Ω η) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have d := product_smooth P Q
  have dr : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (projection P Q) := smooth_product_projection P Q
  have e : Q.f ∘ π₂ = id ∘ (projection P Q) := funext fun t => t.property.symm
  have h₁ := hc.pull d.left dr contMDiff_id rfl
  have h₂ := kc.pull d.right dr contMDiff_id e
  intro p U ho hp t ht u v w hv hw
  have d₁ := ((regularity_plot (SmoothTwo.pull d.left h) ho hp).1.contDiffAt
    (ho.mem_nhds ht)).differentiableAt (by simp)
  have d₂ := ((regularity_plot (SmoothTwo.pull d.right k) ho hp).1.contDiffAt
    (ho.mem_nhds ht)).differentiableAt (by simp)
  change extDeriv (plot (pullTwo E π₁ Ω) p + plot (pullTwo E π₂ η) p) t ![u,v,w] = 0
  rw [extDeriv_add d₁ d₂,ContinuousAlternatingMap.add_apply,
    h₁ p U ho hp t ht u v w hv hw,h₂ p U ho hp t ht u v w hv hw,add_zero]

theorem vertical_first (t : R) (v : E) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (relativeEquiv P Q t (verticalProjection A t v)).1 =
      verticalProjection H t.val.1 (realD E (B × V) π₁ t v) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  apply Subtype.ext
  change realD E (B × V) π₁ t (v - productLift P Q t L K (realD E B (projection P Q) t v)) =
    realD E (B × V) π₁ t v - (show B × V from H.lift t.val.1
      (realD (B × V) B P.f t.val.1 (realD E (B × V) π₁ t v)))
  rw [map_sub,lift_first]
  exact congrArg (fun b => realD E (B × V) π₁ t v - (show B × V from H.lift t.val.1 b))
    (tangent_base P Q t v).symm

theorem vertical_second (t : R) (v : E) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (relativeEquiv P Q t (verticalProjection A t v)).2 =
      verticalProjection G t.val.2 (realD E (B × W) π₂ t v) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  apply Subtype.ext
  change realD E (B × W) π₂ t (v - productLift P Q t L K (realD E B (projection P Q) t v)) =
    realD E (B × W) π₂ t v - (show B × W from G.lift t.val.2
      (realD (B × W) B Q.f t.val.2 (realD E (B × W) π₂ t v)))
  rw [map_sub,lift_second]
  exact congrArg (fun b => realD E (B × W) π₂ t v - (show B × W from G.lift t.val.2 b))
    ((tangent_base P Q t v).symm.trans ((product_smooth P Q).compatible P.smooth Q.smooth t v))


variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

theorem connectionTwo_product :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    connectionTwo (productMetric P Q g h) A = productTwo P Q (connectionTwo g H) (connectionTwo h G) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  erw [e,productTwo_apply]
  refine (productMetric_apply P Q g h t (verticalProjection A t (v 0)) (verticalProjection A t (v 1))).trans ?_
  erw [vertical_first,vertical_first,vertical_second,vertical_second]
  rfl

theorem product_induces
    (ind : Bochner.Induces g H (fun x => bilinear (val Ω x)))
    (ind' : Bochner.Induces h G (fun x => bilinear (val η x))) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    Bochner.Induces (productMetric P Q g h) A (fun x => bilinear (val (productTwo P Q Ω η) x)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  refine ⟨fun x => bilinear_isAlt (val (productTwo P Q Ω η) x),?_,?_⟩
  · intro t v w
    exact (productTwo_apply P Q (Ω := Ω) (η := η) t v.val w.val).trans
      ((congrArg₂ (· + ·) (ind.restricts t.val.1 (relativeEquiv P Q t v).1
        (relativeEquiv P Q t w).1) (ind'.restricts t.val.2 (relativeEquiv P Q t v).2
        (relativeEquiv P Q t w).2)).trans (productMetric_apply P Q g h t v w).symm)
  · intro t b w
    exact (productTwo_apply P Q (Ω := Ω) (η := η) t (productLift P Q t L K b) w.val).trans
      (productLift_orthogonal P Q t _ _ L K (ind.orthogonal t.val.1)
        (ind'.orthogonal t.val.2) b w)

theorem product_preserves_fiber
    (pres : PreservesFiberForm g H) (pres' : PreservesFiberForm h G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    PreservesFiberForm (productMetric P Q g h) A := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have hf : SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hf' : SmoothTwo (connectionTwo h G) := connectionTwo_smooth h G
  have hi := connectionTwo_induces g H
  have hi' := connectionTwo_induces h G
  exact RestrictedMetric.preserves_of_mixed U₀ _
    (productTwo_smooth P Q hf hf')
    (productTwo_mixed P Q hf hf' (pres.mixed_closed hi hf) (pres'.mixed_closed hi' hf'))
    (product_induces P Q H G g h hi hi')

end
end NonlinearBKNMorphism.Products
