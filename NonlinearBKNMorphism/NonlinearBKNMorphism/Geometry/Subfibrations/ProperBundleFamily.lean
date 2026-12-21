import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleModel
import NonlinearBKNMorphism.Geometry.Subfibrations.CanonicalFiber
import NonlinearBKNMorphism.Geometry.Subfibrations.ProductSmooth

/-!
# Remark 5.2(iii) for compact immersed families

Use the submersion data in the family itself. The model of the complex
fiber has dimension equal to the difference of the two complex dimensions.
For a product source model the result uses the canonical fiber and the
smooth trivialization predicate of Definition 2.14.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open scoped Manifold ContDiff
open Set Graphs Coupling.Global NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {T : Type t} [TopologicalSpace T] [T2Space T] {I : TotalJ P}

section General

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E T] [IsManifold 𝓘(ℂ,E) 1 T] (F : ImmersedFamily I E T)

local notation "W" => RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)
local notation "IE" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IW" => 𝓘(ℝ,W)
local notation "Level" s => {x : T // (P.f ∘ F.u) x = s}

theorem compact_family [CompactSpace T] (s : S) :
    ∃ A : ChartedSpace W (Level s), letI := A
      CompactSpace (Level s) ∧ IsManifold 𝓘(ℂ,W) 1 (Level s) ∧
      ContMDiff IW IE ∞ (Subtype.val : (Level s) → T) ∧
      MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) (Subtype.val : (Level s) → T) ∧
      (∀ x : Level s, Function.Injective (D W E (Subtype.val : (Level s) → T) x)) ∧
      ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × (Level s))),
        IsOpen U ∧ s ∈ U ∧ e.source = (P.f ∘ F.u) ⁻¹' U ∧ e.target = U ×ˢ univ ∧
        (∀ x ∈ e.source, (e x).1 = (P.f ∘ F.u) x) ∧
        (∀ x : Level s, e x.val = (s,x)) ∧
        ContMDiffOn IE ((IB).prod IW) ∞ e e.source ∧
        ContMDiffOn ((IB).prod IW) IE ∞ e.symm e.target := by
  have h := P.smooth.comp F.smooth
  apply proper_model h _ _ h.continuous.isProperMap s (F.surj s)
  · intro x v
    exact (F.projection x _).symm.trans
      ((map_smul (F.π x) Complex.I v).trans (congrArg (Complex.I • ·) (F.projection x _)))
  · intro x b
    obtain ⟨v,hv⟩ := F.onto x b
    exact ⟨v,(F.projection x _).symm.trans hv⟩

end General

section Canonical

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    (F : ImmersedFamily I (B × W) T)

theorem canonical_trivialization (hp : IsProperMap (P.f ∘ F.u)) (s : S) :
    ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × F.Fiber s)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := W) (P.f ∘ F.u) U e ∧
        ∀ x : F.Fiber s, e (F.fiberInclusion s x) = (s,x) := by
  let _ := Graphs.realBaseSmooth (B × W) T
  let _ := Graphs.realBaseSmooth B S
  let _ := Graphs.realBaseSmooth W (F.Fiber s)
  obtain ⟨U,e,ho,hs,hd,ht,hf,he,ha,hb⟩ := proper (F.fiberCoordinates s) hp (F.surj s)
  refine ⟨U,e,hs,?_,he⟩
  exact Cartesian.trivialization_of_smooth (B := B) (V := W) (Y := F.Fiber s)
    ho hd ht hf ha hb

theorem compact_trivialization [CompactSpace T] (s : S) :
    ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × F.Fiber s)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := W) (P.f ∘ F.u) U e ∧
        ∀ x : F.Fiber s, e (F.fiberInclusion s x) = (s,x) :=
  canonical_trivialization F (P.smooth.comp F.smooth).continuous.isProperMap s

end Canonical
end NonlinearBKNMorphism.Subfibrations.ProperBundle

