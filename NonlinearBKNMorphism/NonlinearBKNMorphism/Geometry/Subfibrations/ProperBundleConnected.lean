import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleTypical
import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleFamily

/-!
# Compact immersed families with one fixed typical fiber

Over a preconnected base one may choose any prescribed fiber as the
typical fiber for the smooth bundle. The comparison diffeomorphisms
are only required to be real smooth.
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

theorem fixed_fiber [CompactSpace T] [PreconnectedSpace S] (s₀ : S) :
    ∃ A : ChartedSpace W (Level s₀), letI := A
      CompactSpace (Level s₀) ∧ IsManifold 𝓘(ℂ,W) 1 (Level s₀) ∧
      MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) (Subtype.val : (Level s₀) → T) ∧
      (∀ x : Level s₀, Function.Injective (D W E (Subtype.val : (Level s₀) → T) x)) ∧
      ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × (Level s₀))),
        IsOpen U ∧ s ∈ U ∧ e.source = (P.f ∘ F.u) ⁻¹' U ∧ e.target = U ×ˢ univ ∧
        (∀ x ∈ e.source, (e x).1 = (P.f ∘ F.u) x) ∧
        ContMDiffOn IE ((IB).prod IW) ∞ e e.source ∧
        ContMDiffOn ((IB).prod IW) IE ∞ e.symm e.target := by
  classical
  choose A h using compact_family F
  let _ : ∀ s : S, ChartedSpace W (Level s) := A
  choose U e ho hu hd ht hf _he ha hb using fun s => (h s).2.2.2.2.2
  let c (s : S) : ProductChart B E W (P.f ∘ F.u) (Level s) :=
    ⟨U s,e s,ho s,hd s,ht s,hf s,ha s,hb s⟩
  refine ⟨A s₀,(h s₀).1,(h s₀).2.1,(h s₀).2.2.2.1,(h s₀).2.2.2.2.1,?_⟩
  intro s
  obtain ⟨d⟩ := ProductChart.same_fiber (F := fun t => Level t) c hu s₀ s
  let p := (c s).replaceFiber d
  exact ⟨p.U,p.e,p.isOpen,hu s,p.source,p.target,p.proj,p.forward,p.inverse⟩

end General

section Canonical

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    (F : ImmersedFamily I (B × W) T)

theorem canonical_fixed [PreconnectedSpace S] (hp : IsProperMap (P.f ∘ F.u)) (s₀ : S) :
    ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × F.Fiber s₀)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := W) (P.f ∘ F.u) U e := by
  classical
  let _ := Graphs.realBaseSmooth B S
  let _ := Graphs.realBaseSmooth W (F.Fiber s₀)
  choose U e hu h _he using canonical_trivialization F hp
  let c (s : S) : ProductChart B (B × W) W (P.f ∘ F.u) (F.Fiber s) :=
    ⟨U s,e s,(h s).open_base,(h s).source_eq,(h s).target_eq,(h s).over_base,
      (Cartesian.trivialization_smooth (h s)).1,(Cartesian.trivialization_smooth (h s)).2⟩
  intro s
  obtain ⟨d⟩ := ProductChart.same_fiber (F := F.Fiber) c hu s₀ s
  let p := (c s).replaceFiber d
  exact ⟨p.U,p.e,hu s,Cartesian.trivialization_of_smooth p.isOpen p.source p.target p.proj
    p.forward p.inverse⟩

theorem compact_fixed [CompactSpace T] [PreconnectedSpace S] (s₀ : S) :
    ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × F.Fiber s₀)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := W) (P.f ∘ F.u) U e :=
  canonical_fixed F (P.smooth.comp F.smooth).continuous.isProperMap s₀

end Canonical
end NonlinearBKNMorphism.Subfibrations.ProperBundle

