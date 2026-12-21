import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.LinearCombination

/-!
# Hermitian radius and Chern curvature in a holomorphic frame

The Gram endomorphism acts on the left in the convention for the
complex inner product used by mathlib. On a complex line with tangent ξ
the curvature with the fiber index lowered is

  (∂M)† M⁻¹ (∂M) − ∂∂̄M.

The convention for the real Levi form introduces a factor of four.
-/

noncomputable section
open Set Filter Complex
open scoped ContDiff Topology ComplexConjugate

namespace NonlinearBKNMorphism.Subfibrations.Calabi

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 230000

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def radius (M : B → V →L[ℂ] V) (p : B × V) : ℝ :=
  (inner ℂ (M p.1 p.2) p.2).re

def dz (M : B → V →L[ℂ] V) (x ξ : B) : V →L[ℂ] V :=
  (2 : ℝ)⁻¹ • (fderiv ℝ M x ξ - I • fderiv ℝ M x (I • ξ))

def mixed (M : B → V →L[ℂ] V) (x ξ : B) : V →L[ℂ] V :=
  (4 : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ M) x ξ ξ +
    fderiv ℝ (fderiv ℝ M) x (I • ξ) (I • ξ))

/-- The connection matrix M⁻¹∂M of the Chern connection. -/
def coefficient (M : B → V →L[ℂ] V) (x ξ : B) : V →L[ℂ] V :=
  (M x).inverse.comp (dz M x ξ)

/-- The diagonal pairing of Chern curvature with the vector v. -/
def curvature (M : B → V →L[ℂ] V) (x ξ : B) (v : V) : ℝ :=
  (inner ℂ (dz M x ξ v) (coefficient M x ξ v)).re -
    (inner ℂ (mixed M x ξ v) v).re

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem radius_smooth (M : B → V →L[ℂ] V) (x : B)
    (h : ContDiffAt ℝ ∞ M x) (v : V) :
    ContDiffAt ℝ ∞ (radius M) (x,v) := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have h₁ : ContDiffAt ℝ ∞ (fun p : B × V => L (M p.1)) (x,v) :=
    L.contDiff.contDiffAt.comp (x,v) (h.comp (x,v) contDiffAt_fst)
  have h₂ := (h₁.clm_apply contDiffAt_snd).inner ℂ contDiffAt_snd
  exact Complex.reCLM.contDiff.contDiffAt.comp (x,v) h₂

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem radius_zero (M : B → V →L[ℂ] V) (x : B) : radius M (x,0) = 0 := by
  simp [radius]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem radius_nonneg (M : B → V →L[ℂ] V) (x : B)
    (hp : ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M x v) v).re) (v : V) :
    0 ≤ radius M (x,v) := by
  by_cases h : v = 0
  · rw [h,radius_zero]
  · exact (hp v h).le

end NonlinearBKNMorphism.Subfibrations.Calabi

