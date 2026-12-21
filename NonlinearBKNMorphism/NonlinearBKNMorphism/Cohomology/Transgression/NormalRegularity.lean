import NonlinearBKNMorphism.Geometry.Subfibrations.SplitBlock

/-!
# Continuity of the directional normal energies

On a fixed fiber each fixed base vector has a continuous horizontal
lift along the fiber. Its normal energies can be computed in any local
source frame by solving the orthogonal lift equations.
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

open private continuousAt_projection
  from NonlinearBKNMorphism.Geometry.Subfibrations.SplitBlock
open private continuous_dot coefficients antiReal
  from NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity

include hη hG hΩ

private theorem continuous_fiber_bilinear {R : Type*} [TopologicalSpace R] {s : S} {p : R → T}
    (hp : Continuous p) (he : ∀ y, (P.f ∘ F.u) (p y) = s) (b : B)
    (M : T → LinearMap.BilinForm ℝ D)
    (hm : ∀ (x : T) (u v : T → D),
      ContinuousAt (fun y => (⟨y,u y⟩ : TT)) x →
      ContinuousAt (fun y => (⟨y,v y⟩ : TT)) x →
      ContinuousAt (fun y => M y (u y) (v y)) x) :
    Continuous (fun y => M (p y) (L.lift (p y) b) (L.lift (p y) b)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hb : Continuous (fun y => (⟨(π₀) (p y),b⟩ : TS)) := by
    exact (continuous_const (y := (⟨s,b⟩ : TS))).congr fun y =>
      congrArg (fun q => (⟨q,b⟩ : TS)) (he y).symm
  obtain ⟨a,ha⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) (p x)
  let d : R → Module.Basis _ ℝ D := fun y => a (p y)
  have hd (i) : ContinuousAt (fun y => (⟨p y,d y i⟩ : TT)) x := (ha i).comp hp.continuousAt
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

  refine continuousAt_solution G d hn hg (fun y => L.lift (p y) b)
    (fun y => M (p y) (L.lift (p y) b)) (hv (u := fun _ => b) hb.continuousAt) (fun i => ?_)
  refine continuousAt_solution G d hn hg (fun y => L.lift (p y) b)
    (fun y => (M (p y)).flip (d y i)) (hv (u := fun _ => b) hb.continuousAt) (fun j => ?_)
  exact (hm (p x) (fun y => a y j) (fun y => a y i) (ha j) (ha i)).comp hp.continuousAt

variable {θ : HiggsTensor P} {A : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    (res : ∀ x (v w : verticalSpace B V P.f x),
      bilinear (val Ω x) v.val w.val = ((m x).form v w).im)
    (r : ContinuousData I θ A (fun x => bilinear (val Ω x)))

local notation "J" => F.jet θ A e
local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X

include res r

variable {Q : Type*} [TopologicalSpace Q] {s : S} {p : Q → T}
    (hp : Continuous p) (he : ∀ y, (P.f ∘ F.u) (p y) = s) (b : B)

include hp he

private theorem continuous_fiber_normal (M : (y : T) → D →ₗ[ℝ] F.Space y)
    (reg : ∀ (x : T) (a : T → D), ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x →
      ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (M y (a y))⟩ : TX)) x) :
    Continuous (fun y => ‖((J) (p y)).tangentᗮ.starProjection
      (M (p y) (L.lift (p y) b))‖ ^ 2) := by
  let R := fun y => (((J) y).tangent.starProjection.toLinearMap.restrictScalars ℝ).comp (M y)
  let A₁ := fun y => (realDot _).compl₁₂ (M y) (M y) - (realDot _).compl₁₂ (R y) (R y)
  have eq (y : T) (v : D) : A₁ y v v =
      ‖((J) y).tangentᗮ.starProjection (M y v)‖ ^ 2 := by
    change realDot _ (M y v) (M y v) - realDot _ (R y v) (R y v) = _
    rw [realDot_apply, realDot_apply,
      show (inner ℂ (M y v) (M y v)).re = ‖M y v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      show (inner ℂ (R y v) (R y v)).re = ‖((J) y).tangent.starProjection (M y v)‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) (R y v)]
    linarith only [((J) y).tangent.norm_sq_eq_add_norm_sq_starProjection (M y v)]

  refine (L.continuous_fiber_bilinear hη hG hΩ hp he b A₁ ?_).congr fun y => eq _ _
  intro x u v hu hv
  have h₁ := reg x u hu
  have h₂ := reg x v hv
  exact (continuous_dot F res r (a := fun y => M y (u y)) (b := fun y => M y (v y)) h₁ h₂).sub
    (F.continuous_projected res r (a := fun y => M y (u y)) (b := fun y => M y (v y)) h₁ h₂)

include L in
theorem continuous_fiber_energies :
    Continuous (fun y => (((J) (p y)).coeff b).prime) ∧
    Continuous (fun y => (((J) (p y)).coeff b).doublePrime) := by
  have hp₁ := L.continuous_fiber_normal (e := e) hη hG hΩ res r hp he b
    (fun y => ((J) y).op.p.restrictScalars ℝ)
    (fun _ _ ha => (coefficients F (e := e) r ha).1)
  have ht := L.continuous_fiber_normal (e := e) hη hG hΩ res r hp he b
    (fun y => ((J) y).op.t.restrictScalars ℝ)
    (fun _ _ ha => (coefficients F (e := e) r ha).2.2.2)
  have hq := L.continuous_fiber_normal (e := e) hη hG hΩ res r hp he b
    (fun y => antiReal ((J) y).op.q)
    (fun _ _ ha => (coefficients F (e := e) r ha).2.2.1)
  have hb := L.continuous_fiber_normal (e := e) hη hG hΩ res r hp he b
    (fun y => antiReal ((J) y).op.b)
    (fun _ _ ha => (coefficients F (e := e) r ha).2.1)
  have h (x : T) : ((J) x).coeff b = (((J) x).op.atVector (L.lift x b)).normal ((J) x).tangent :=
    ((J) x).op.descends _ _ ((J) x).vertical _ _ ((((J) x).projects b).trans (L.right x b).symm)
  simp_rw [h]
  exact ⟨hp₁.add hb,hq.add ht⟩

end OrthogonalLift
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

