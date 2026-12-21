import NonlinearBKNMorphism.Geometry.Products.ProductComoment
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionLie

/-! # Vertical Hamiltonian law and equivariance on the product -/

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

local instance localProductMomentRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

variable (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)

local notation "L" => fieldLeft P Q
local notation "K" => fieldRight P Q
local notation "M" => productComoment P Q m n

open VectorField GeometricData

/-- The comparison needs relatedness along the entire fiber, not just
at the point where the comoment is evaluated. -/
theorem productComoment_related (t : R)
    {A : (x : X) → TangentSpace IX x} {C : (z : Z) → TangentSpace IZ z}
    (hA : along P.f A (P.f t.val.1) ∈ m.space (P.f t.val.1))
    (hC : along Q.f C (Q.f t.val.2) ∈ n.space (Q.f t.val.2)) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ {T : (y : R) → TangentSpace IR y},
      (∀ y, projection P Q y = projection P Q t →
        D E (B × V) π₁ y (T y) = A y.val.1) →
      (∀ y, projection P Q y = projection P Q t →
        D E (B × W) π₂ y (T y) = C y.val.2) →
      along (projection P Q) T (projection P Q t) ∈ (M).space (projection P Q t) ∧
      (M).value T t = m.value A t.val.1 + n.value C t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  intro T hl hr
  rw [← t.property] at hC
  have a := (L).mem_of_related m (A := T) (C := A) hl hA
  have c := (K).mem_of_related n (A := T) (C := C) hr hC
  refine ⟨⟨a,c⟩,?_⟩
  rw [(M).value_eq _ ⟨a,c⟩]
  exact congrArg₂ (· + ·) ((L).scalar_related m (A := T) (C := A) t hl a)
    ((K).scalar_related n (A := T) (C := C) t hr c)

theorem productComoment_deriv {r : S} (t : R) (ht : projection P Q t ∈ (chartAt B r).source) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ {A : (y : R) → TangentSpace IR y}, (M).Admissible A r →
      ContMDiffAt IX 𝓘(ℝ,ℝ) ∞ (m.value ((L).read A)) t.val.1 →
      ContMDiffAt IZ 𝓘(ℝ,ℝ) ∞ (n.value ((K).read A)) t.val.2 →
      ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ ((M).value A) t ∧
      ∀ v : E, D E ℝ ((M).value A) t v =
        D (B × V) ℝ (m.value ((L).read A)) t.val.1 (D E (B × V) π₁ t v) +
        D (B × W) ℝ (n.value ((K).read A)) t.val.2 (D E (B × W) π₂ t v) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro A h h₁ h₂
  let p := m.value ((L).read A)
  let q := n.value ((K).read A)
  have eq : (M).value A =ᶠ[𝓝 t] (p ∘ π₁) + (q ∘ π₂) := by
    filter_upwards [(projection_continuous P Q).continuousAt.eventually
      ((chartAt B r).open_source.eventually_mem ht)] with y hy
    exact productComoment_value P Q m n y (A := A) (h y hy).2
  have d := product_smooth P Q
  have hp : ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ (p ∘ π₁) t := h₁.comp t (d.left t)
  have hq : ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ (q ∘ π₂) t := h₂.comp t (d.right t)
  refine ⟨(hp.add hq).congr_of_eventuallyEq eq,?_⟩
  intro v
  refine (DFunLike.congr_fun (eq.mfderiv_eq (I := IR) (I' := 𝓘(ℝ,ℝ))) v).trans ?_
  rw [mfderiv_add (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)),
    mfderiv_comp t (h₁.mdifferentiableAt (by simp)) ((d.left t).mdifferentiableAt (by simp)),
    mfderiv_comp t (h₂.mdifferentiableAt (by simp)) ((d.right t).mdifferentiableAt (by simp))]
  rfl

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

theorem product_relativeLaw (hg : RelativeLaw g m) (hh : RelativeLaw h n) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RelativeLaw (P := U₀) (productMetric P Q g h) M := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro r A ha t ht
  obtain ⟨l,k⟩ := productComoment_admissible P Q m n (A := A) ha
  have hy : P.f t.val.1 ∈ (chartAt B r).source := ht
  obtain ⟨a,b⟩ := hg r _ l _ hy
  obtain ⟨c,d⟩ := hh r _ k t.val.2 (t.property ▸ hy)
  obtain ⟨s,e⟩ := productComoment_deriv P Q m n t ht ha a c
  refine ⟨s,?_⟩
  intro v
  have hl := (L).projects m (A := A) t (ha t ht).2.1
  have hk := (K).projects n (A := A) t (ha t ht).2.2
  refine (e v.val).trans ((congrArg₂ (· + ·) (b (relativeEquiv P Q t v).1)
    (d (relativeEquiv P Q t v).2)).trans ?_)
  have he : relativeEquiv P Q t (verticalField (P := U₀) M ha t ht) =
      (verticalField (P := P) m l t.val.1 hy,verticalField (P := Q) n k t.val.2 (t.property ▸ hy)) :=
    Prod.ext (Subtype.ext hl) (Subtype.ext hk)
  rw [productMetric_apply,neg_add,he]

end
end NonlinearBKNMorphism.Products
