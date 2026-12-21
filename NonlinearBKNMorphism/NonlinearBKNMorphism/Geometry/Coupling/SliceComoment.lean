import NonlinearBKNMorphism.Geometry.Coupling.NormalizedPrimitive
import NonlinearBKNMorphism.Geometry.Coupling.SymplecticSlice
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# The normalized comoment of a family of compact fibers

The domain uses only the vertical equation and existence of a primitive
on each individual fiber. Normalization selects one linear primitive.
Smooth dependence on the parameters is addressed separately.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Set Subfibrations
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}

namespace SymplecticSlice

open Graphs.Hamiltonian

variable [FiniteDimensional ℝ V]

variable (F : SymplecticSlice V Y f s W)

/-- The one-form on the actual fiber obtained by negative contraction. -/
def contraction : ({x : X // f x = s} → B × V) →ₗ[ℝ] (Y → V →L[ℝ] ℝ) where
  toFun ξ y := -(((bilinear (val W (F.incl y)) (ξ (F.e y))).comp
    (D V (B × V) F.incl y).toLinearMap)).toContinuousLinearMap
  map_add' := by
    intro ξ η
    ext y v
    simp [add_comm]
  map_smul' := by
    intro r ξ
    ext y v
    simp

omit [TopologicalSpace S] in
theorem contraction_eval (ξ : {x : X // f x = s} → B × V) (y : Y) (v : V) :
    F.contraction ξ y v = -val W (F.incl y) ![ξ (F.e y), D V (B × V) F.incl y v] := by
  rfl

variable [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

variable [ChartedSpace B S]

/-- The full domain of vertical fields admitting a Hamiltonian on this fiber. -/
def hamiltonians : Submodule ℝ ({x : X // f x = s} → B × V) where
  carrier := {ξ | (∀ x, D (B × V) B f x.val (ξ x) = 0) ∧
    ∃ h, IsNormalizedPrimitive F.measure (F.contraction ξ) h}
  zero_mem' := by
    refine ⟨fun x => map_zero _, 0, mdifferentiable_const, ?_, integrable_zero _ _ _, integral_zero _ _⟩
    intro y
    rw [map_zero]
    exact mfderiv_const
  add_mem' := by
    rintro ξ η ⟨hξ,g,hg⟩ ⟨hη,h,hh⟩
    exact ⟨fun x => by rw [Pi.add_apply,map_add,hξ,hη,add_zero],
      g + h,by rw [map_add]; exact hg.add hh⟩
  smul_mem' := by
    rintro r ξ ⟨hξ,g,hg⟩
    exact ⟨fun x => by rw [Pi.smul_apply,map_smul,hξ,smul_zero],
      r • g,by rw [map_smul]; exact hg.smul r⟩

variable [CompactSpace Y]

theorem mem_hamiltonians (ξ : {x : X // f x = s} → B × V) :
    ξ ∈ F.hamiltonians ↔ (∀ x, D (B × V) B f x.val (ξ x) = 0) ∧
      ∃ h : Y → ℝ, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) h ∧
        ∀ y, D V ℝ h y = F.contraction ξ y := by
  have := F.finite
  constructor
  · rintro ⟨hv,h,hh⟩
    exact ⟨hv,h,hh.differentiable,hh.differential⟩
  · rintro ⟨hv,h,hd,he⟩
    have hi := hd.continuous.integrable_of_hasCompactSupport
      (μ := F.measure) (HasCompactSupport.of_compactSpace _)
    exact ⟨hv,_,isNormalizedPrimitive_normalize hd hi he⟩

variable [ConnectedSpace Y]

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem measure_ne : NeZero F.measure := by
  refine ⟨fun hz => ?_⟩
  have hp := F.volume_pos
  simp [volume,hz] at hp

theorem existsUnique_comoment :
    ∃! m : F.hamiltonians →ₗ[ℝ] (Y → ℝ),
      ∀ ξ, IsNormalizedPrimitive F.measure (F.contraction ξ.val) (m ξ) := by
  have := F.finite
  have := F.measure_ne
  apply existsUnique_linearPrimitive _ (F.contraction.domRestrict F.hamiltonians)
  intro ξ
  obtain ⟨h,hh⟩ := ξ.property.2
  exact ⟨h,hh.differentiable,hh.integrable,hh.differential⟩

def moment : F.hamiltonians →ₗ[ℝ] (Y → ℝ) := F.existsUnique_comoment.exists.choose

theorem moment_normalized (ξ : F.hamiltonians) :
    IsNormalizedPrimitive F.measure (F.contraction ξ.val) (F.moment ξ) :=
  F.existsUnique_comoment.exists.choose_spec ξ

variable (Z : ∀ s, SymplecticSlice V Y f s W)

/-- The comoment on the total space evaluates the unique normalized
Hamiltonian at the point of its own fiber. -/
def comoment : FiberComoment B V f where
  space s := (Z s).hamiltonians
  vertical _ _ h := h.1
  μ x := (LinearMap.proj ((Z (f x)).e.symm ⟨x,rfl⟩)).comp (Z (f x)).moment

variable (A : (x : X) → TangentSpace 𝓘(ℝ,B × V) x)
    (h : FiberComoment.along f A s ∈ (Z s).hamiltonians)

include h in
theorem value_incl (y : Y) :
    (comoment Z).value A ((Z s).incl y) = (Z s).moment ⟨_,h⟩ y := by
  have he (t : S) (x : X) (hx : f x = t)
      (ha : FiberComoment.along f A t ∈ (Z t).hamiltonians) :
      (comoment Z).value A x = (Z t).moment ⟨_,ha⟩ ((Z t).e.symm ⟨x,hx⟩) := by
    subst t
    exact (comoment Z).value_eq A ha
  rw [he _ _ ((Z s).projects y) h]
  change (Z s).moment ⟨_,h⟩ ((Z s).e.symm ((Z s).e y)) = _
  rw [Equiv.symm_apply_apply]

include h in
theorem value_normalized :
    IsNormalizedPrimitive (Z s).measure ((Z s).contraction (FiberComoment.along f A s))
      ((comoment Z).value A ∘ (Z s).incl) := by
  rw [show (comoment Z).value A ∘ (Z s).incl = (Z s).moment ⟨_,h⟩ from
    funext (value_incl Z A h)]
  exact (Z s).moment_normalized ⟨_,h⟩

end SymplecticSlice
end NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Set Subfibrations
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}

namespace FiberSlice

open Graphs.Hamiltonian

variable [FiniteDimensional ℂ V]
local instance sliceMomentRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

variable (F : FiberSlice V Y f s W)

/-- The one-form on the actual fiber obtained by negative contraction. -/
def contraction : ({x : X // f x = s} → B × V) →ₗ[ℝ] (Y → V →L[ℝ] ℝ) where
  toFun ξ y := -(((bilinear (val W (F.incl y)) (ξ (F.e y))).comp
    (D V (B × V) F.incl y).toLinearMap)).toContinuousLinearMap
  map_add' := by
    intro ξ η
    ext y v
    simp [add_comm]
  map_smul' := by
    intro r ξ
    ext y v
    simp

omit [TopologicalSpace S] in
theorem contraction_eval (ξ : {x : X // f x = s} → B × V) (y : Y) (v : V) :
    F.contraction ξ y v = -val W (F.incl y) ![ξ (F.e y), D V (B × V) F.incl y v] := by
  rfl

variable [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

local instance sliceMomentSmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y

variable [ChartedSpace B S]

/-- The full domain of vertical fields admitting a Hamiltonian on this fiber. -/
def hamiltonians : Submodule ℝ ({x : X // f x = s} → B × V) :=
  F.toSymplecticSlice.hamiltonians

variable [CompactSpace Y]

theorem mem_hamiltonians (ξ : {x : X // f x = s} → B × V) :
    ξ ∈ F.hamiltonians ↔ (∀ x, D (B × V) B f x.val (ξ x) = 0) ∧
      ∃ h : Y → ℝ, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) h ∧
        ∀ y, D V ℝ h y = F.contraction ξ y :=
  F.toSymplecticSlice.mem_hamiltonians ξ

variable [ConnectedSpace Y]

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem measure_ne : NeZero F.measure := by
  refine ⟨fun hz => ?_⟩
  have hp := F.volume_pos
  simp [volume,hz] at hp

theorem existsUnique_comoment :
    ∃! m : F.hamiltonians →ₗ[ℝ] (Y → ℝ),
      ∀ ξ, IsNormalizedPrimitive F.measure (F.contraction ξ.val) (m ξ) := by
  rw [← F.toSymplecticSlice_measure]
  exact F.toSymplecticSlice.existsUnique_comoment

def moment : F.hamiltonians →ₗ[ℝ] (Y → ℝ) := F.toSymplecticSlice.moment

theorem moment_normalized (ξ : F.hamiltonians) :
    IsNormalizedPrimitive F.measure (F.contraction ξ.val) (F.moment ξ) :=
  by rw [← F.toSymplecticSlice_measure]; exact F.toSymplecticSlice.moment_normalized ξ

variable (Z : ∀ s, FiberSlice V Y f s W)

/-- The comoment on the total space evaluates the unique normalized
Hamiltonian at the point of its own fiber. -/
def comoment : FiberComoment B V f :=
  SymplecticSlice.comoment (fun t => (Z t).toSymplecticSlice)

variable (A : (x : X) → TangentSpace 𝓘(ℝ,B × V) x)
    (h : FiberComoment.along f A s ∈ (Z s).hamiltonians)

include h in
theorem value_incl (y : Y) :
    (comoment Z).value A ((Z s).incl y) = (Z s).moment ⟨_,h⟩ y :=
  SymplecticSlice.value_incl (fun t => (Z t).toSymplecticSlice) A h y

include h in
theorem value_normalized :
    IsNormalizedPrimitive (Z s).measure ((Z s).contraction (FiberComoment.along f A s))
      ((comoment Z).value A ∘ (Z s).incl) := by
  rw [show (comoment Z).value A ∘ (Z s).incl = (Z s).moment ⟨_,h⟩ from
    funext (value_incl Z A h)]
  exact (Z s).moment_normalized ⟨_,h⟩

end FiberSlice
end NonlinearBKNMorphism.Coupling.Global


