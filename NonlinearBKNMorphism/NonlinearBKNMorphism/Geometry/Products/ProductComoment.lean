import NonlinearBKNMorphism.Geometry.Products.FieldProjection
import NonlinearBKNMorphism.Geometry.Products.ProductMetric
import NonlinearBKNMorphism.Geometry.Coupling.RealBundleDescent

/-!
# The split comoment domain on the actual product bundle

The two projections define two inverse image domains. Their intersection
consists precisely of the split fields in the footnote to Lemma 6.2.
The product comoment sums the two scalars given on the factors.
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

attribute [local instance] chartsProdFiber smoothProdFiber productComplexBaseSmooth

open NonlinearBKNMorphism.Sections

local instance productComomentRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open SmoothMorphism

set_option maxHeartbeats 1500000

open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "U₀" => productBundle P Q
open FiberComoment
local notation "IR" => 𝓘(ℝ,B × V × W)

def fieldLeft :
    letI := fiberAtlas (smoothPair P Q)
    FieldProjection B (V × W) V (projection P Q) P.f := by
  let _ := fiberAtlas (smoothPair P Q)
  refine ⟨π₁,fun _ => rfl,(product_smooth P Q).left,?_⟩
  intro x
  obtain ⟨z,hz⟩ := Q.surjective (P.f x)
  exact ⟨⟨(x,z),hz.symm⟩,rfl⟩

def fieldRight :
    letI := fiberAtlas (smoothPair P Q)
    FieldProjection B (V × W) W (projection P Q) Q.f := by
  let _ := fiberAtlas (smoothPair P Q)
  refine ⟨π₂,fun t => t.property.symm,(product_smooth P Q).right,?_⟩
  intro z
  obtain ⟨x,hx⟩ := P.surjective (Q.f z)
  exact ⟨⟨(x,z),hx⟩,rfl⟩

/-- A smooth local lift at each base point. -/
theorem local_lifts : LocalSections (B × V) B P.f := by
  intro s
  obtain ⟨x,hx⟩ := P.surjective s
  obtain ⟨c,hc⟩ := RealBundle.product_patch P.locallyTrivial s ⟨x,hx⟩
  obtain ⟨z,hz,-⟩ := hc.self_of_nhds
  exact ⟨c.lift z,c.base,c.baseOpen,c.mem,c.smooth_lift z hz,c.right_lift z hz⟩

theorem local_left :
    letI := fiberAtlas (smoothPair P Q)
    LocalSections E (B × V) π₁ := by
  classical
  let _ := fiberAtlas (smoothPair P Q)
  intro x
  obtain ⟨u,O,ho,hx,hs,he⟩ := local_lifts Q (P.f x)
  let l : X → R := fun y => if hy : P.f y ∈ O then
      ⟨(y,u (P.f y)),(he hy).symm⟩ else (fieldLeft P Q).pick y
  have eq (y : X) (hy : P.f y ∈ O) : π₁ (l y) = y ∧ π₂ (l y) = u (P.f y) := by
    simp only [l,dite_eq_left hy]
    exact ⟨rfl,rfl⟩
  have hO := ho.preimage P.smooth.continuous
  refine ⟨l,_,hO,hx,?_,fun y hy => (eq y hy).1⟩
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply (product_smooth P Q).mapAt
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hy) fun w hw => (eq w hw).1)
  · exact ((hs.contMDiffAt (ho.mem_nhds hy)).comp y (P.smooth y)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hy) fun w hw => (eq w hw).2)

theorem local_right :
    letI := fiberAtlas (smoothPair P Q)
    LocalSections E (B × W) π₂ := by
  classical
  let _ := fiberAtlas (smoothPair P Q)
  intro z
  obtain ⟨u,O,ho,hz,hs,he⟩ := local_lifts P (Q.f z)
  let l : Z → R := fun y => if hy : Q.f y ∈ O then
      ⟨(u (Q.f y),y),he hy⟩ else (fieldRight P Q).pick y
  have eq (y : Z) (hy : Q.f y ∈ O) : π₂ (l y) = y ∧ π₁ (l y) = u (Q.f y) := by
    simp only [l,dite_eq_left hy]
    exact ⟨rfl,rfl⟩
  have hO := ho.preimage Q.smooth.continuous
  refine ⟨l,_,hO,hz,?_,fun y hy => (eq y hy).1⟩
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply (product_smooth P Q).mapAt
  · exact ((hs.contMDiffAt (ho.mem_nhds hy)).comp y (Q.smooth y)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hy) fun w hw => (eq w hw).2)
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds hy) fun w hw => (eq w hw).1)

variable (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)

local notation "L" => fieldLeft P Q
local notation "K" => fieldRight P Q

def productComoment :
    letI := fiberAtlas (smoothPair P Q)
    FiberComoment B (V × W) (projection P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  refine ⟨fun s => (L).space m s ⊓ (K).space n s,?_,fun t =>
    (((L).scalar m t.val.1 _ rfl).comp (Submodule.inclusion inf_le_left)) +
    (((K).scalar n t.val.2 _ t.property.symm).comp (Submodule.inclusion inf_le_right))⟩
  intro s A h t
  have h₁ : A ∈ (L).space m s := h.1
  refine (tangent_base P Q t.val (A t)).symm.trans ?_
  exact (congrArg (D (B × V) B P.f t.val.val.1) (h₁.2 t)).trans
    (m.vertical s _ h₁.1 ⟨t.val.val.1,t.property⟩)

local notation "M" => productComoment P Q m n

theorem productComoment_admissible {r : S} :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ {A : (t : R) → TangentSpace IR t}, (M).Admissible A r →
      m.Admissible ((L).read A) r ∧ n.Admissible ((K).read A) r := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro A h
  exact ⟨(L).admissible m (local_left P Q) P.smooth.continuous fun t ht =>
      ⟨(h t ht).1,(h t ht).2.1⟩,
    (K).admissible n (local_right P Q) Q.smooth.continuous fun t ht =>
      ⟨(h t ht).1,(h t ht).2.2⟩⟩

theorem productComoment_value (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ {A : (t : R) → TangentSpace IR t},
      along (projection P Q) A (projection P Q t) ∈ (M).space (projection P Q t) →
      (M).value A t = m.value ((L).read A) t.val.1 + n.value ((K).read A) t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  intro A h
  rw [(M).value_eq _ h]
  exact congrArg₂ (· + ·) ((L).scalar_value m t.val.1 rfl h.1)
    ((K).scalar_value n t.val.2 t.property.symm h.2)

end
end NonlinearBKNMorphism.Products
