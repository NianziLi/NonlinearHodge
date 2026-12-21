import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComoment
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.PushedBracketPair

/-!
# Differentiating the comoment in local generators

For restricted domains a smooth section of the pulled domain can
be written locally with coefficients in a finite list of sections
of the original domain. The coefficients can vary in every direction
on the new base, including directions killed by its differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance cmfModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cmfModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cmfSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cmfSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField GeometricData
variable (m : FiberComoment B V P.f)
local notation "μ" => comoment P p m hp

/-- Coordinate expression of a given pulled field near one fiber.
The generators need not be independent. -/
structure Expansion (hp : ContMDiff IM IS ∞ p) (y : M) (A : C → E) where
  n : ℕ
  family : (x : X) → (Fin n → ℝ) →ₗ[ℝ] TangentSpace IX x
  admissible : ∀ w, m.Admissible (fun x => family x w) (p y)
  coeff : M → (Fin n → ℝ)
  smooth : ContMDiffAt IM 𝓘(ℝ,Fin n → ℝ) ∞ coeff y
  read : letI := atlas P p hp
         ∀ᶠ z in 𝓝 y, ∀ t : C, π₁ t = z →
           realD E (B × V) π₂ t (A t) = family t.val.2 (coeff z)

/-- The local generation property needed for a restricted domain.
This is only a statement about sections of the vector spaces of
fields. It contains no condition on their brackets or Hamiltonians. -/
def LocallyGenerated : Prop :=
  letI := atlas P p hp
  letI := manifold P p hp
  ∀ r (A : C → E), (μ).Admissible A r → ∀ y, y ∈ (chartAt D r).source →
    Nonempty (Expansion P p m hp y A)

namespace Expansion

variable {P p m hp} {y : M} {A : Cartesian p P.f → D × V} (d : Expansion P p m hp y A)
local notation "IR" => 𝓘(ℝ,ℝ)

def potential (x : X) : (Fin d.n → ℝ) →L[ℝ] ℝ := by
  classical
  by_cases h : P.f x ∈ (chartAt B (p y)).source
  · let T : (Fin d.n → ℝ) →ₗ[ℝ] ({u : X // P.f u = P.f x} → B × V) :=
      { toFun := fun w u => d.family u.val w
        map_add' := fun a b => funext fun u => map_add _ _ _
        map_smul' := fun a b => funext fun u => map_smul (d.family u.val) a b }
    exact ((m.μ x).comp (T.codRestrict (m.space (P.f x))
      (fun w => (d.admissible w x h).2))).toContinuousLinearMap
  · exact 0

omit [T2Space M] [SecondCountableTopology M] in
theorem potential_eq (x : X) (hx : P.f x ∈ (chartAt B (p y)).source) (w : (Fin d.n → ℝ)) :
    d.potential x w = m.value (fun z => d.family z w) x := by
  rw [potential,dite_eq_left hx,FiberComoment.value_eq _ _ (d.admissible w x hx).2]
  rfl

omit [T2Space M] [SecondCountableTopology M] in
theorem read_at (t : C) (ht : π₁ t = y) :
    letI := atlas P p hp
    ∀ᶠ z in 𝓝 t, Global.D E (B × V) π₂ z (A z) = d.family (π₂ z) (d.coeff (π₁ z)) := by
  let _ := atlas P p hp
  subst y
  filter_upwards [((Cartesian.smooth P p hp).left t).continuousAt.eventually d.read] with z hz
  exact hz z rfl

omit [T2Space M] [SecondCountableTopology M] in
theorem value_at (t : C) (ht : π₁ t = y) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ r, (μ).Admissible A r → y ∈ (chartAt D r).source →
    (μ).value A =ᶠ[𝓝 t] fun z => d.potential (π₂ z) (d.coeff (π₁ z)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r ha hr
  subst y
  have hx : P.f (π₂ t) ∈ (chartAt B (p (π₁ t))).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact mem_chart_source _ _
  filter_upwards [((Cartesian.smooth P p hp).left t).continuousAt.eventually d.read,
    ((Cartesian.smooth P p hp).left t).continuousAt.eventually ((chartAt D r).open_source.eventually_mem hr),
    ((P.smooth.comp (Cartesian.smooth P p hp).right) t).continuousAt.eventually
      ((chartAt B (p (π₁ t))).open_source.eventually_mem hx)] with z hz hzr hzx
  have k : pushField P p hp z.val.1 z.property (FiberComoment.along π₁ A z.val.1) =
      FiberComoment.along P.f (fun x => d.family x (d.coeff z.val.1)) (P.f z.val.2) :=
    funext fun x => hz (onFiber P p z.val.1 z.property x).val rfl
  change (μ).value A z = d.potential (π₂ z) (d.coeff (π₁ z))
  rw [d.potential_eq _ hzx,FiberComoment.value_eq _ _ (ha z hzr).2,
    FiberComoment.value_eq _ _ (d.admissible _ _ hzx).2]
  exact congrArg (m.μ z.val.2) (Subtype.ext k)

omit [T2Space M] [SecondCountableTopology M] in
theorem differential (t : C) (ht : π₁ t = y)
    {g : FiberwiseKahlerMetric P} (h : RelativeLaw g m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ r, (μ).Admissible A r → y ∈ (chartAt D r).source →
    ContMDiffAt IE IR ∞ ((μ).value A) t ∧ ∀ v : E,
    Global.D E ℝ ((μ).value A) t v =
      m.value (fun x => d.family x (realD D (Fin d.n → ℝ) d.coeff y (realD E D π₁ t v))) t.val.2 +
      Global.D (B × V) ℝ (m.value (fun x => d.family x (d.coeff y))) t.val.2
        (realD E (B × V) π₂ t v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r ha hr
  subst y
  let q := Cartesian.smooth P p hp
  let K := d.potential ∘ π₂
  let b := d.coeff ∘ π₁
  have hx : P.f (π₂ t) ∈ (chartAt B (p (π₁ t))).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact mem_chart_source _ _
  have e (w : (Fin d.n → ℝ)) : (fun z => K z w) =ᶠ[𝓝 t] (m.value (fun x => d.family x w)) ∘ π₂ := by
    filter_upwards [((P.smooth.comp q.right) t).continuousAt.eventually
      ((chartAt B (p (π₁ t))).open_source.eventually_mem hx)] with z hz
    exact d.potential_eq _ hz w
  have hs (w : (Fin d.n → ℝ)) := (h _ _ (d.admissible w) _ hx).1
  have hk (w : (Fin d.n → ℝ)) : ContMDiffAt IE IR ∞ (fun z => K z w) t :=
    ((hs w).comp t (q.right t)).congr_of_eventuallyEq (e w)
  have hb : ContMDiffAt IE 𝓘(ℝ,Fin d.n → ℝ) ∞ b t := d.smooth.comp t (q.left t)
  have he := d.value_at t rfl r ha hr
  constructor
  · have h' : ContMDiffAt IE 𝓘(ℝ,(Fin d.n → ℝ) →L[ℝ] ℝ) ∞ K t := by
      rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt,
        contDiffWithinAt_clm_apply]
      intro w
      exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (hk w))
    exact (h'.clm_apply hb).congr_of_eventuallyEq he
  intro v
  have hd : Global.D E (Fin d.n → ℝ) b t v = realD D (Fin d.n → ℝ) d.coeff (π₁ t) (realD E D π₁ t v) :=
    DFunLike.congr_fun (mfderiv_comp t (d.smooth.mdifferentiableAt (by simp))
      ((q.left t).mdifferentiableAt (by simp))) v
  refine (DFunLike.congr_fun (he.mfderiv_eq (I := IE) (I' := IR)) v).trans ?_
  refine (varying_pair (A := K) hk hb v).trans ?_
  rw [hd]
  refine congrArg₂ (· + ·) (d.potential_eq _ hx _) ?_
  exact (DFunLike.congr_fun ((e (b t)).mfderiv_eq (I := IE) (I' := IR)) v).trans
    (DFunLike.congr_fun (mfderiv_comp t ((hs (b t)).mdifferentiableAt (by simp))
      ((q.right t).mdifferentiableAt (by simp))) v)

end Expansion
theorem vertical_generated {g : FiberwiseKahlerMetric P} (h : RelativeLaw g m)
    (gen : LocallyGenerated P p hp m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) (metric P p hp g) μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha t ht
  obtain ⟨d⟩ := gen r A ha t.val.1 ht
  obtain ⟨h₁,h₂⟩ := d.differential t rfl h r ha ht
  refine ⟨h₁,fun v => ?_⟩
  have hx : P.f t.val.2 ∈ (chartAt B (p t.val.1)).source := by
    rw [← t.property]
    exact mem_chart_source _ _
  have ev : realD E D π₁ t v.val = 0 := v.property
  have hv := h₂ v.val
  erw [ev,map_zero] at hv
  have hz : m.value (fun x => d.family x 0) t.val.2 = 0 := by
    rw [← d.potential_eq _ hx,map_zero]
  rw [hz,zero_add] at hv
  refine hv.trans ?_
  have hl := (h _ _ (d.admissible (d.coeff t.val.1)) t.val.2 hx).2 (fiberEquiv P p hp t v)
  refine hl.trans ?_
  refine congrArg Neg.neg (congrArg (fun a => g.omegaRel.form t.val.2 a
    (fiberEquiv P p hp t v)) (Subtype.ext ?_))
  exact (d.read.self_of_nhds t rfl).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
