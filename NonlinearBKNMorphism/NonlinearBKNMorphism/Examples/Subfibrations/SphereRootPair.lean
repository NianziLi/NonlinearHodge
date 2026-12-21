import NonlinearBKNMorphism.Examples.Subfibrations.SphereRotations
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactHiggs
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactFiberMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianSplit

/-!
# A conjugate Higgs pair on the elliptic product with the projective line

The two root vector fields assemble into globally smooth bundle maps.
Their real combinations have the rotation Hamiltonians.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff ComplexConjugate NonlinearBKNMorphism.Subexamples.Conic.Elliptic

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)

set_option maxHeartbeats 1000000

open Subfibrations.ImmersedFamily
open private differential_fst differential_snd from NonlinearBKNMorphism.Examples.Morphisms.NoncompactTarget
open private base_in_eq antiScalar from NonlinearBKNMorphism.Examples.Morphisms.NoncompactHiggs
open private target_chart from NonlinearBKNMorphism.Examples.Morphisms.NoncompactMorphism
open private targetTrivial from NonlinearBKNMorphism.Examples.Morphisms.NoncompactBundles

def verticalAt (x : Target) (z : ℂ) : verticalSpace ℂ ℂ targetBundle.f x :=
  ⟨(0,z),DFunLike.congr_fun (differential_fst x) (0,z)⟩

theorem vertical_eq_at (x : Target) (v : verticalSpace ℂ ℂ targetBundle.f x) :
    verticalAt x (show ℂ × ℂ from v.val).2 = v := by
  apply Subtype.ext
  let w : ℂ × ℂ := v.val
  have e : w.1 = 0 := (DFunLike.congr_fun (differential_fst x) w).symm.trans v.property
  exact Prod.ext e.symm rfl

/-- The preferred local vertical coordinate on the relative tangent. -/
def verticalFrame (x : Target) : targetBundle.T10 x ≃ₗ[ℂ] ℂ where
  toFun v := (show ℂ × ℂ from vr v.val).2
  invFun z := graph10 targetBundle x (verticalAt x z)
  left_inv v := by
    change graph10 targetBundle x (verticalAt x (show ℂ × ℂ from (realVertical targetBundle x v).val).2) = v
    rw [vertical_eq_at, realVertical_eq, Bochner.graph10_representative]
  right_inv z := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    change (show ℂ × ℂ from vr (c • v.val)).2 = c * (show ℂ × ℂ from vr v.val).2
    obtain ⟨w,hw⟩ := v.property
    have e := vr_smul c v.val
    rw [hw] at e
    rw [hw]
    refine (congrArg (fun z : RealT ℂ ℂ x => (show ℂ × ℂ from z).2) e).trans ?_
    let z : ℂ × ℂ := w.val
    change (c.re • z - c.im • (-(I • z))).2 = c * z.2
    simp [real_smul]
    apply Complex.ext <;> simp
    ring



def coeff (x : Target) (a b : ℂ) : ℂ :=
  a * root x.2 (chartAt ℂ x.2 x.2) + b * opposite x.2 (chartAt ℂ x.2 x.2)

theorem coeff_chart (x y : Target) (hy : y ∈ (chartAt (ℂ × ℂ) x).source) (a b : ℂ) :
    chartD ℂ ℂ x y (0,coeff y a b) =
      ((0 : ℂ),a * root x.2 (chartAt ℂ x.2 y.2) + b * opposite x.2 (chartAt ℂ x.2 y.2)) :=
  (target_chart x y hy (0,coeff y a b)).trans (Prod.ext rfl (root_chart x.2 y.2 hy.2 a b))

theorem test_base (a : Target → CVec ℂ) (x : Target) (ha : SmoothBaseAt ℂ ℂ targetBundle.f a x) :
    ContMDiffAt R₂ R₁ ∞ (fun y => vr (a y)) x := by
  obtain ⟨s,hs,hr,_⟩ := ha
  apply hr.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually
    ((chartAt ℂ s).open_source.eventually_mem hs)] with y hy
  exact (base_in_eq hy _).symm

private theorem cmul {a b : Target → ℂ} {x : Target} (ha : ContMDiffAt R₂ R₁ ∞ a x)
    (hb : ContMDiffAt R₂ R₁ ∞ b x) : ContMDiffAt R₂ R₁ ∞ (fun y => a y * b y) x :=
  (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) by fun_prop).contMDiff.contMDiffAt.comp
    x (ha.prodMk_space hb)

theorem test_vertical (a b : Target → ℂ) (x : Target) (ha : ContMDiffAt R₂ R₁ ∞ a x)
    (hb : ContMDiffAt R₂ R₁ ∞ b x) :
    SmoothTangentAt ℂ ℂ (fun y => (0,coeff y (a y) (b y))) x := by
  let c := chartAt (ℂ × ℂ) x
  have h : ContMDiffAt R₂ R₂ ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have h₂ : ContMDiffAt R₂ R₁ ∞ (fun y : Target => chartAt ℂ x.2 y.2) x :=
    (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp x h
  have h₃ := ((root_smooth x.2).1.restrict_scalars ℝ).contMDiff.contMDiffAt.comp x h₂
  have h₄ := ((root_smooth x.2).2.restrict_scalars ℝ).contMDiff.contMDiffAt.comp x h₂
  apply ((contMDiffAt_const (c := (0:ℂ))).prodMk_space
    ((cmul ha h₃).add (cmul hb h₄))).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem (mem_chart_source _ _)] with y hy
  exact coeff_chart x y hy (a y) (b y)

theorem test_pair (a b : Target → ℂ) (x : Target) (ha : ContMDiffAt R₂ R₁ ∞ a x)
    (hb : ContMDiffAt R₂ R₁ ∞ b x) :
    SmoothComplexAt ℂ ℂ
      (fun y => ((verticalFrame y).symm (coeff y (a y) (b y))).val) x := by
  refine ⟨test_vertical a b x ha hb,?_⟩
  have he : (fun y : Target => vi ((verticalFrame y).symm (coeff y (a y) (b y))).val) =
      (fun y : Target => ((0 : ℂ),coeff y (-(I*a y)) (-(I*b y))) : (y : Target) → RealT ℂ ℂ y) := by
    funext y
    change -(I • ((0:ℂ),coeff y (a y) (b y))) = ((0 : ℂ),coeff y (-(I*a y)) (-(I*b y)))
    apply Prod.ext
    · simp
    · simp [coeff]
      ring
  rw [he]
  exact test_vertical _ _ x (cmul contMDiffAt_const ha).neg (cmul contMDiffAt_const hb).neg

def higgs : AlmostHiggsField targetBundle where
  field x := (verticalFrame x).symm.toLinearMap.comp
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (root x.2 (chartAt ℂ x.2 x.2)))
  smooth a x ha := by
    have h := test_pair a (fun _ => 0) x (test_base _ x ha) contMDiffAt_const
    simp only [coeff,zero_mul,add_zero] at h
    exact h

def conjugate (x : Target) : antiSpace ℂ →ₗ[ℂ] targetBundle.T10 x :=
  (verticalFrame x).symm.toLinearMap.comp (antiScalar.smulRight
    (opposite x.2 (chartAt ℂ x.2 x.2)))

theorem smooth_conjugate : SmoothConjugateField targetBundle conjugate := by
  intro a x ha
  have hs := test_base _ x ha
  have hc : ContMDiffAt R₂ R₁ ∞ (fun y => conj (vr (a y).val)) x :=
    (contMDiffAt_iff_contDiffAt.mpr conjCLE.contDiff.contDiffAt).comp x hs
  have h := test_pair (fun _ => 0) _ x contMDiffAt_const hc
  simp only [coeff,zero_mul,zero_add] at h
  exact h

def rotation (s : Torus) (a : ℂ) : FiberField targetBundle s := fun y =>
  (verticalFrame y.val).symm (velocity (parameter a y.val.2) (chartAt ℂ y.val.2 y.val.2))

def generators (s : Torus) := Set.range (rotation s)

theorem hamiltonian : HamiltonianInclusion targetFiberMetric generators := by
  rintro s _ ⟨a,rfl⟩
  refine ⟨Set.univ,OpenPartialHomeomorph.refl Target,Set.mem_univ s,
    targetTrivial,potential a,potential_smooth a,?_⟩
  intro x hx v
  let w : ℂ × ℂ := v.val
  let b := velocity (parameter a x.2) (chartAt ℂ x.2 x.2)
  change mfderiv R₁ 𝓘(ℝ,ℝ) (potential a) x.2 (mfderiv R₂ R₁ Prod.snd x w) =
    -targetForm x ![(0,b),w]
  rw [target_eval,show mfderiv R₂ R₁ Prod.snd x w = w.2 from DFunLike.congr_fun (differential_snd x) w]
  exact potential_derivative a x.2 w.2

theorem conjugate_pair : ConjugatePair generators higgs conjugate := by
  intro s b
  let a := b / 2
  let c := -I * b / 2
  refine ⟨rotation s a, rotation s c,⟨a,rfl⟩,⟨c,rfl⟩,?_⟩
  intro y
  let z := y.val.2
  have h (d : ℂ) : verticalFrame y.val (rotation s d y) =
      velocity (parameter d z) (chartAt ℂ z z) := rfl
  constructor
  · apply (verticalFrame y.val).injective
    rw [map_add,map_smul,h,h]
    change b * root z (chartAt ℂ z z) = _
    induction z using OnePoint.rec with
    | coe t =>
      change b * 1 = velocity a t + I * velocity c t
      simp [a,c,velocity,map_ofNat]
      ring_nf
      simp [I_sq]
      ring
    | infty =>
      change b * -(0^2) = velocity (-conj a) 0 + I * velocity (-conj c) 0
      simp [a,c,velocity,map_ofNat]
      ring_nf
      simp [I_sq]
  · apply (verticalFrame y.val).injective
    rw [map_add,map_smul,map_neg,h,h]
    change conj b * opposite z (chartAt ℂ z z) = _
    induction z using OnePoint.rec with
    | coe t =>
      change conj b * -(t^2) = -velocity a t + I * velocity c t
      simp [a,c,velocity,map_ofNat]
      ring_nf
      simp [I_sq]
      ring
    | infty =>
      change conj b * 1 = -velocity (-conj a) 0 + I * velocity (-conj c) 0
      simp [a,c,velocity,map_ofNat]
      ring_nf
      simp [I_sq]
      ring

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
