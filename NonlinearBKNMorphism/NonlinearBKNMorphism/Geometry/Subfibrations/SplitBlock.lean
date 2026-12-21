import NonlinearBKNMorphism.Geometry.Subfibrations.SplitOrthogonal

/-!
# Continuity of the horizontal block

A local inverse matrix gives the horizontal pairings. In particular
the contraction on the total space is continuous even when the
unitary bases have been chosen independently at each point.
-/

noncomputable section

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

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
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42


open Graphs.LocalMetric MeasureTheory

variable {Ω : Subfibrations.TwoForm (B × V) X} {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily I D T}
    [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {H : F.PureLift} {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hG : Subfibrations.Hermitian (baseComplex D T) (H.splitForm Ω η l))
    (hΩ : SmoothTwo Ω) (hζ : SmoothTwo ζ)

local instance : IsManifold 𝓘(ℝ,D) ∞ T := Graphs.realBaseSmooth D T
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D

local notation "TT" => TangentBundle 𝓘(ℝ,D) T
local notation "TS" => TangentBundle 𝓘(ℝ,B) S
local notation "π₀" => P.f ∘ F.u

namespace OrthogonalLift

variable (L : F.OrthogonalLift Ω)

open private continuousAt_solution
  from NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity

private theorem continuousAt_projection {R : Type*} [TopologicalSpace R] {x : R}
    {p : R → T} {a : R → D}
    (ha : ContinuousAt (fun y => (⟨p y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨(π₀) (p y), F.π (p y) (a y)⟩ : TS)) x := by
  simp_rw [F.projection]
  exact ((P.smooth.comp F.smooth).continuous_tangentMap (by simp)).continuousAt.comp ha

include hη hG hΩ

private theorem continuousAt_pair {R : Type*} [TopologicalSpace R] {x : R}
    {p : R → T} {b c : R → B} (hp : ContinuousAt p x)
    (hb : ContinuousAt (fun y => (⟨(π₀) (p y),b y⟩ : TS)) x)
    (hc : ContinuousAt (fun y => (⟨(π₀) (p y),c y⟩ : TS)) x) :
    ContinuousAt (fun y => F.pullForm Ω (p y) (L.lift (p y) (b y)) (L.lift (p y) (c y))) x := by
  obtain ⟨a,ha⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) (p x)
  let d : R → Module.Basis _ ℝ D := fun y => a (p y)
  have hd (i) : ContinuousAt (fun y => (⟨p y,d y i⟩ : TT)) x := (ha i).comp hp
  have hπ (i) := continuousAt_projection (F := F) (p := p) (a := fun y => d y i) (hd i)
  have hz (i) : ContinuousAt (fun y => (⟨p y,H.projection (p y) (d y i)⟩ : TT)) x :=
    H.smooth.continuous.continuousAt.comp (hd i)
  have h₁ := Graphs.continuousForm_of_smooth (SmoothTwo.pull F.smooth hΩ)
  have h₂ := Graphs.continuousForm_of_smooth hη.1
  let G := fun y => (H.system Ω η (p y)).flip
  have hn (y v) (h : ∀ w, G y w v = 0) : v = 0 :=
    PureLift.system_nondegenerate hη hG (p y) v h
  have hg (i j) : ContinuousAt (fun y => G y (d y i) (d y j)) x := by
    change ContinuousAt (fun y => H.system Ω η (p y) (d y j) (d y i)) x
    simp_rw [PureLift.system_apply]
    exact (Graphs.ContinuousForm.eval h₁ (p := p)
      (v := fun y => d y j) (w := fun y => H.projection (p y) (d y i)) (hd j) (hz i)).add
      (Graphs.ContinuousForm.eval h₂ (p := π₀ ∘ p)
        (v := fun y => F.π (p y) (d y j)) (w := fun y => F.π (p y) (d y i)) (hπ j) (hπ i))
  have hv {u : R → B} (hu : ContinuousAt (fun y => (⟨(π₀) (p y),u y⟩ : TS)) x) (i) :
      ContinuousAt (fun y => G y (d y i) (L.lift (p y) (u y))) x := by
    change ContinuousAt (fun y => H.system Ω η (p y) (L.lift (p y) (u y)) (d y i)) x
    simp_rw [L.system_eq]
    exact Graphs.ContinuousForm.eval h₂ (p := π₀ ∘ p)
      (v := fun y => u y) (w := fun y => F.π (p y) (d y i)) hu (hπ i)
  refine continuousAt_solution G d hn hg (fun y => L.lift (p y) (c y))
    (fun y => F.pullForm Ω (p y) (L.lift (p y) (b y))) (hv hc) (fun i => ?_)
  refine continuousAt_solution G d hn hg (fun y => L.lift (p y) (b y))
    (fun y => (F.pullForm Ω (p y)).flip (d y i)) (hv hb) (fun j => ?_)
  exact Graphs.ContinuousForm.eval h₁ (p := p)
    (v := fun y => d y j) (w := fun y => d y i) (hd j) (hd i)

include hζ in
theorem continuous_trace {a : ℕ} {f : T → Module.Basis (Fin a) ℂ D}
    (hf : Unitary (H.splitForm Ω η l) f) :
    Continuous (fun x => ∑ i, L.block ζ x (F.π x (f x i)) (Complex.I • F.π x (f x i))) := by
  let M := fun x => (L.block ζ x).compl₁₂
    ((F.π x).restrictScalars ℝ) ((F.π x).restrictScalars ℝ)
  have hm (x : T) : (M x).IsAlt := by
    intro v
    change L.block ζ x (F.π x v) (F.π x v) = 0
    linarith [L.block_skew ζ x (F.π x v) (F.π x v)]
  have hu : ContinuousHermitian f := (baseMetric _ hG).hermitian hf
  have ht := hu.contraction M hm
  simp only [Bochner.contraction,M,LinearMap.compl₁₂_apply,LinearMap.restrictScalars_apply,
    map_smul (F.π _)] at ht
  apply ht
  intro x a b ha hb
  have h₁ := continuousAt_projection (F := F) (p := id) (a := a) ha
  have h₂ := continuousAt_projection (F := F) (p := id) (a := b) hb
  exact (L.continuousAt_pair hη hG hΩ (p := id)
      (b := fun y => F.π y (a y)) (c := fun y => F.π y (b y)) continuousAt_id h₁ h₂).sub
    (Graphs.ContinuousForm.eval (Graphs.continuousForm_of_smooth hζ) (p := π₀)
      (v := fun y => F.π y (a y)) (w := fun y => F.π y (b y)) h₁ h₂)

theorem continuous_fiber {R : Type*} [TopologicalSpace R] {s : S} {p : R → T}
    (hp : Continuous p) (he : ∀ y, (π₀) (p y) = s) (b c : B) :
    Continuous (fun y => F.pullForm Ω (p y) (L.lift (p y) b) (L.lift (p y) c)) := by
  have hc (a : B) : Continuous (fun y => (⟨(π₀) (p y),a⟩ : TS)) := by
    exact (continuous_const (y := (⟨s,a⟩ : TS))).congr fun y =>
      congrArg (fun q => (⟨q,a⟩ : TS)) (he y).symm
  exact continuous_iff_continuousAt.mpr fun _ =>
    L.continuousAt_pair hη hG hΩ (p := p) (b := fun _ => b) (c := fun _ => c)
      hp.continuousAt (hc b).continuousAt (hc c).continuousAt

end OrthogonalLift

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
