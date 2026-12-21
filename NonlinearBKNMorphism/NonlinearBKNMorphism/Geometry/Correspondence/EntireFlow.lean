import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic tangent flows in a closed linear group

The ambient space may contain both the matrix entries and the entries
of the inverse. The tangent space is cut out by the derivatives of all
entire functions that vanish on the group. Left translation supplies
an ambient linear vector field preserving this vanishing ideal. Its
exponential starting at the identity stays in the group.
-/

noncomputable section
namespace NonlinearBKNMorphism.GroupAtlas

open NonlinearHodge.PaperGeometry Set NormedSpace
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def tangent (S : Set E) (e : E) : Submodule ℂ E where
  carrier := {v | ∀ f : E → ℂ, Differentiable ℂ f → (∀ x ∈ S, f x = 0) → fderiv ℂ f e v = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {a b} ha hb f hf h => by rw [map_add,ha f hf h,hb f hf h,add_zero]
  smul_mem' := fun c a ha f hf h => by rw [map_smul,ha f hf h,smul_zero]

theorem mem_tangent {S : Set E} {e : E} (v : E) :
    v ∈ tangent S e ↔
    ∀ f : E → ℂ, Differentiable ℂ f → (∀ y ∈ S, f y = 0) → fderiv ℂ f e v = 0 := Iff.rfl

structure Law (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  S : Set E
  e : E
  M : E →L[ℂ] E →L[ℂ] E
  unit : e ∈ S
  left : ∀ x, M e x = x
  right : ∀ x, M x e = x
  closed : ∀ x ∈ S, ∀ y ∈ S, M x y ∈ S
  cut : ∀ x, (∀ f : E → ℂ, Differentiable ℂ f → (∀ y ∈ S, f y = 0) → f x = 0) → x ∈ S

namespace Law

variable (G : Law E)
local notation "T" => tangent G.S G.e

def field (v : T) : E →L[ℂ] E := G.M.flip v.val

theorem preserves (v : T) {f : E → ℂ}
    (hf : Differentiable ℂ f) (hz : ∀ x ∈ G.S, f x = 0)
    (x : E) (hx : x ∈ G.S) : fderiv ℂ f x (G.field v x) = 0 := by
  have e := (mem_tangent _).mp v.property (f ∘ G.M x)
    (hf.comp (G.M x).differentiable) (fun y hy => hz _ (G.closed _ hx _ hy))
  rw [fderiv_comp G.e (hf _) (G.M x).differentiableAt, (G.M x).fderiv,
    G.right, ContinuousLinearMap.comp_apply] at e
  exact e

variable [FiniteDimensional ℂ E]

theorem differential {f : E → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fderiv ℂ f) := by
  have h := MultiComplexRegularity.differentiableOn_contDiffOn_complex isOpen_univ
    hf.differentiableOn
  intro x
  have hs : ContDiffAt ℂ ∞ f x := (contDiffOn_univ.mp h).contDiffAt
  exact (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

variable [CompleteSpace E]

def orbit (v : T) (z : ℂ) : E := exp (z • G.field v) G.e

omit [FiniteDimensional ℂ E] in
theorem orbit_deriv (v : T) (z : ℂ) :
    HasDerivAt (G.orbit v) (G.field v (G.orbit v z)) z := by
  have h := hasDerivAt_exp_smul_const' (G.field v) z
  exact (ContinuousLinearMap.apply ℂ E G.e).hasFDerivAt.comp_hasDerivAt z h

theorem jets (v : T) (n : ℕ) {f : E → ℂ}
    (hf : Differentiable ℂ f) (hz : ∀ x ∈ G.S, f x = 0) :
    iteratedDeriv n (f ∘ G.orbit v) 0 = 0 := by
  induction n generalizing f with
  | zero => simpa [orbit] using hz G.e G.unit
  | succ n ih =>
    let g := fun x => fderiv ℂ f x (G.field v x)
    have dg : Differentiable ℂ g := (differential hf).clm_apply (G.field v).differentiable
    have dh : deriv (f ∘ G.orbit v) = g ∘ G.orbit v :=
      funext fun z => ((hf _).hasFDerivAt.comp_hasDerivAt z (G.orbit_deriv v z)).deriv
    rw [iteratedDeriv_succ',dh]
    exact ih dg (G.preserves v hf hz)

theorem orbit_mem (v : T) (z : ℂ) : G.orbit v z ∈ G.S := by
  apply G.cut
  intro f hf hz
  have h : Differentiable ℂ (f ∘ G.orbit v) :=
    hf.comp (fun t => (G.orbit_deriv v t).differentiableAt)
  have hs := Complex.hasSum_taylorSeries_of_entire h 0 z
  simp only [G.jets v _ hf hz,smul_zero] at hs
  exact hs.unique hasSum_zero

omit [FiniteDimensional ℂ E] in
def generator : T →L[ℂ] (E →L[ℂ] E) :=
  G.M.flip.comp (tangent G.S G.e).subtypeL

def exponential (v : T) : E := exp (G.generator v) G.e

theorem exp_mem (v : T) : G.exponential v ∈ G.S := by
  have h := G.orbit_mem v 1
  rw [orbit,one_smul] at h
  exact h

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
@[simp] theorem exp_zero : G.exponential 0 = G.e := by
  simp [exponential]

omit [FiniteDimensional ℂ E] in
theorem exp_diff : Differentiable ℂ G.exponential := by
  have h : Differentiable ℂ (exp : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
    fun u => (NormedSpace.exp_analytic (𝕂 := ℂ) u).differentiableAt
  exact (ContinuousLinearMap.apply ℂ E G.e).differentiable.comp (h.comp G.generator.differentiable)

omit [FiniteDimensional ℂ E] in
theorem exp_deriv :
    HasStrictFDerivAt G.exponential (tangent G.S G.e).subtypeL 0 := by
  have h : HasStrictFDerivAt exp (1 : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) (G.generator 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have d := (ContinuousLinearMap.apply ℂ E G.e).hasStrictFDerivAt.comp 0
    (h.comp 0 G.generator.hasStrictFDerivAt)
  have he : (ContinuousLinearMap.apply ℂ E G.e).comp
      ((1 : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)).comp G.generator) =
        (tangent G.S G.e).subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    exact G.left v.val
  rw [he] at d
  exact d

end Law
end NonlinearBKNMorphism.GroupAtlas
