import NonlinearBKNMorphism.Geometry.Coupling.SliceComoment

/-!
# Uniqueness of the normalized comoment on the full Hamiltonian domain
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open NzLean.DifferentialGeometry.Bundle214
open Bochner MeasureTheory Set Filter Subfibrations
open scoped Manifold ContDiff Topology

universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {W : Subfibrations.TwoForm (B × V) X}
    {g : X → ℝ} {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    {s : S}

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

local notation "E" => B × V

variable [CompactSpace Y] [ConnectedSpace Y]

omit [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] in
theorem FiberComoment.ext_value (c d : FiberComoment B V f)
    (hs : c.space = d.space)
    (hv : ∀ s A, FiberComoment.along f A s ∈ c.space s →
      ∀ x, f x = s → c.value A x = d.value A x) : c = d := by
  classical
  obtain ⟨C,v,m⟩ := c
  obtain ⟨D,w,n⟩ := d
  change C = D at hs
  subst D
  have hm : m = n := by
    funext x
    ext ξ : 1
    let A : (y : X) → TangentSpace 𝓘(ℝ,E) y := fun y =>
      if h : f y = f x then ξ.val ⟨y,h⟩ else 0
    have e : FiberComoment.along f A (f x) = ξ.val := by
      ext y : 1
      simp [FiberComoment.along,A,y.property]
    have hA : FiberComoment.along f A (f x) ∈ C (f x) := e.symm ▸ ξ.property
    have h := hv _ A hA x rfl
    rw [FiberComoment.value_eq _ _ hA, FiberComoment.value_eq _ _ hA] at h
    have he : (⟨_,hA⟩ : C (f x)) = ξ := Subtype.ext e
    rw [he] at h
    exact h
  subst n
  rfl

namespace SymplecticSlice

variable (F : ∀ t, SymplecticSlice V Y f t W)

/-- The domain is all vertical fields with exact contractions. The
equation and the mean are imposed independently on each fiber. -/
def Normalized (c : FiberComoment B V f) : Prop :=
  c.space = (fun s => (F s).hamiltonians) ∧
  ∀ s A, FiberComoment.along f A s ∈ c.space s →
    IsNormalizedPrimitive (F s).measure ((F s).contraction (FiberComoment.along f A s))
      (c.value A ∘ (F s).incl)

theorem normalized_comoment : Normalized F (comoment F) :=
  ⟨rfl, fun _ A h => value_normalized F A h⟩

theorem Normalized.unique {c : FiberComoment B V f} (h : Normalized F c) :
    c = comoment F := by
  apply FiberComoment.ext_value c (comoment F) h.1
  intro s A hA x hx
  have := (F s).finite
  have := (F s).measure_ne
  have hm := h.2 s A hA
  rw [h.1] at hA
  have he := hm.unique (value_normalized F A hA)
  obtain ⟨y,hy⟩ := (F s).e.surjective ⟨x,hx⟩
  have hy' : (F s).incl y = x := congrArg Subtype.val hy
  rw [← hy']
  exact congrFun he y

theorem existsUnique_normalized : ∃! c, Normalized F c :=
  ⟨comoment F, normalized_comoment F,fun _ h => h.unique F⟩

end SymplecticSlice
end NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Coupling.Global

open NzLean.DifferentialGeometry.Bundle214
open Bochner MeasureTheory Set Filter Subfibrations
open scoped Manifold ContDiff Topology

universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y]
    {f : X → S} {W : Subfibrations.TwoForm (B × V) X}
    {g : X → ℝ} {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    {s : S}

local instance uniqueMomentRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local instance uniqueMomentManifold : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

local notation "E" => B × V

variable [CompactSpace Y] [ConnectedSpace Y]

namespace FiberSlice

variable (F : ∀ t, FiberSlice V Y f t W)

/-- The domain is all vertical fields with exact contractions. The
equation and the mean are imposed independently on each fiber. -/
def Normalized (c : FiberComoment B V f) : Prop :=
  c.space = (fun s => (F s).hamiltonians) ∧
  ∀ s A, FiberComoment.along f A s ∈ c.space s →
    IsNormalizedPrimitive (F s).measure ((F s).contraction (FiberComoment.along f A s))
      (c.value A ∘ (F s).incl)

omit [CompactSpace Y] [ConnectedSpace Y] in
theorem normalized_iff_real {c : FiberComoment B V f} :
    Normalized F c ↔ SymplecticSlice.Normalized (fun t => (F t).toSymplecticSlice) c := by
  unfold Normalized SymplecticSlice.Normalized
  simp_rw [toSymplecticSlice_measure]
  rfl

theorem normalized_comoment : Normalized F (comoment F) :=
  ⟨rfl, fun _ A h => value_normalized F A h⟩

theorem Normalized.unique {c : FiberComoment B V f} (h : Normalized F c) :
    c = comoment F :=
  ((normalized_iff_real F).mp h).unique _

theorem existsUnique_normalized : ∃! c, Normalized F c :=
  ⟨comoment F, normalized_comoment F,fun _ h => h.unique F⟩

end FiberSlice
end NonlinearBKNMorphism.Coupling.Global

