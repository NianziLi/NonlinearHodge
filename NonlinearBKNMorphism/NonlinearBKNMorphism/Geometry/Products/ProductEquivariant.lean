import NonlinearBKNMorphism.Geometry.Products.ProductMomentLaws

/-! # Lie brackets of split fields and equivariance -/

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

local instance localProductEquivariantRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

/-- Naturality for a field related to two given fields and a field in
the product comoment domain, on the whole inverse image of a chart. -/
theorem split_mlieBracket {r : S}
    {a : (x : X) → TangentSpace IX x} {b : (z : Z) → TangentSpace IZ z}
    (ha : ∀ x, P.f x ∈ (chartAt B r).source → ContMDiffAt IX ((IX).prod IX) ∞
      (fun y => (⟨y,a y⟩ : TangentBundle IX X)) x)
    (hb : ∀ z, Q.f z ∈ (chartAt B r).source → ContMDiffAt IZ ((IZ).prod IZ) ∞
      (fun y => (⟨y,b y⟩ : TangentBundle IZ Z)) z) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ {T A : (t : R) → TangentSpace IR t},
      (∀ t, projection P Q t ∈ (chartAt B r).source → ContMDiffAt IR ((IR).prod IR) ∞
        (fun y => (⟨y,T y⟩ : TangentBundle IR R)) t) →
      (∀ t, projection P Q t ∈ (chartAt B r).source → D E (B × V) π₁ t (T t) = a t.val.1) →
      (∀ t, projection P Q t ∈ (chartAt B r).source → D E (B × W) π₂ t (T t) = b t.val.2) →
      (M).Admissible A r → ∀ t, projection P Q t ∈ (chartAt B r).source →
        D E (B × V) π₁ t (mlieBracket IR T A t) = mlieBracket IX a ((L).read A) t.val.1 ∧
        D E (B × W) π₂ t (mlieBracket IR T A t) = mlieBracket IZ b ((K).read A) t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro T A hT h₁ h₂ hA t ht
  have hx : P.f t.val.1 ∈ (chartAt B r).source := ht
  have hz : Q.f t.val.2 ∈ (chartAt B r).source := t.property ▸ hx
  obtain ⟨l,k⟩ := productComoment_admissible P Q m n (A := A) hA
  have hn : ∀ᶠ y in 𝓝 t, projection P Q y ∈ (chartAt B r).source :=
    (projection_continuous P Q).continuousAt.eventually ((chartAt B r).open_source.eventually_mem ht)
  have d := product_smooth P Q
  have u := (hT t ht).mdifferentiableAt (by simp)
  have v := (hA t ht).1.mdifferentiableAt (by simp)
  constructor
  · exact Coupling.Associated.mlieBracket_related (f := π₁) (V := T) (W := A)
      (V' := a) (W' := (L).read A) (d.left t) u v
      ((ha _ hx).mdifferentiableAt (by simp)) ((l _ hx).1.mdifferentiableAt (by simp))
      (hn.mono h₁) (hn.mono fun y hy => (L).projects m (A := A) y (hA y hy).2.1)
  · exact Coupling.Associated.mlieBracket_related (f := π₂) (V := T) (W := A)
      (V' := b) (W' := (K).read A) (d.right t) u v
      ((hb _ hz).mdifferentiableAt (by simp)) ((k _ hz).1.mdifferentiableAt (by simp))
      (hn.mono h₂) (hn.mono fun y hy => (K).projects n (A := A) y (hA y hy).2.2)

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

theorem product_equivariant_fiber (hg : Equivariant g m) (hh : Equivariant h n) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    Equivariant (P := U₀) (productMetric P Q g h) M := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro r T hT A hA t ht
  have hx : P.f t.val.1 ∈ (chartAt B r).source := ht
  have hz : Q.f t.val.2 ∈ (chartAt B r).source := t.property ▸ hx
  obtain ⟨u,v⟩ := productComoment_admissible P Q m n (A := T) hT
  obtain ⟨l,k⟩ := productComoment_admissible P Q m n (A := A) hA
  obtain ⟨hu,eu⟩ := hg r _ u _ l _ hx
  obtain ⟨hv,ev⟩ := hh r _ v _ k _ hz
  have e := split_mlieBracket P Q m n (a := (L).read T) (b := (K).read T)
    (fun x hx => (u x hx).1) (fun z hz => (v z hz).1)
    (T := T) (A := A) (fun t ht => (hT t ht).1)
    (fun y hy => (L).projects m (A := T) y (hT y hy).2.1)
    (fun y hy => (K).projects n (A := T) y (hT y hy).2.2) hA
  have h₀ : projection P Q t ∈ (chartAt B r).source := ht
  obtain ⟨h₁,e₁⟩ := productComoment_related P Q m n t hu hv
    (T := mlieBracket IR T A)
    (fun y hy => (e y (hy.symm ▸ h₀)).1) (fun y hy => (e y (hy.symm ▸ h₀)).2)
  refine ⟨h₁,?_⟩
  rw [(M).value_eq _ h₁,m.value_eq _ hu,n.value_eq _ hv,eu,ev] at e₁
  have ht₁ : relativeEquiv P Q t (fiberValue (P := U₀) M T t (hT t ht).2) =
      (fiberValue (P := P) m _ _ (u _ hx).2,fiberValue (P := Q) n _ _ (v _ hz).2) :=
    Prod.ext (Subtype.ext ((L).projects m (A := T) t (hT t ht).2.1))
      (Subtype.ext ((K).projects n (A := T) t (hT t ht).2.2))
  have ht₂ : relativeEquiv P Q t (fiberValue (P := U₀) M A t (hA t ht).2) =
      (fiberValue (P := P) m _ _ (l _ hx).2,fiberValue (P := Q) n _ _ (k _ hz).2) :=
    Prod.ext (Subtype.ext ((L).projects m (A := A) t (hA t ht).2.1))
      (Subtype.ext ((K).projects n (A := A) t (hA t ht).2.2))
  rw [productMetric_apply,ht₁,ht₂]
  exact e₁

end
end NonlinearBKNMorphism.Products