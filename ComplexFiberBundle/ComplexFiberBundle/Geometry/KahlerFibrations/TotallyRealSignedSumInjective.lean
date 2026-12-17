import ComplexFiberBundle.Geometry.HarmonicMetrics.AdaptedMetric
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, Fiberwise Kähler metrics,
Proposition 4.14, proof at line 1610.

At a fixed base point the real span of the curvature coefficients is C.
The two signs give the two decompositions in the proposition. We use the
imported holomorphicity and total reality predicates on actual tangent
fields, without requiring C to extend to a smooth bundle of subspaces.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition55
open scoped Manifold

namespace NzLean.RelativelyKahlerFibrations.TotallyRealSignedSumInjective

universe u

/-- The complex vector space H⁰(Y, TY) of global holomorphic tangent fields. -/
def tangentH0 (Y : ComplexManifold.{u}) : Submodule ℂ (FiberField Y) where
  carrier := {V | HolomorphicField Y V}
  zero_mem' := by
    change HolomorphicField Y (0 : FiberField Y)
    intro p
    have h : fieldInChart Y p (0 : FiberField Y) = fun _ => (0 : Y.model) := by
      funext z
      simp [fieldInChart] <;> rfl
    rw [h]
    apply differentiableOn_const
  add_mem' := by
    intro V W hV hW
    change HolomorphicField Y V at hV
    change HolomorphicField Y W at hW
    change HolomorphicField Y (V + W)
    intro p
    have h : fieldInChart Y p (V + W) =
        fun z => fieldInChart Y p V z + fieldInChart Y p W z := by
      funext z
      simp [fieldInChart] <;> rfl
    rw [h]
    exact (hV p).add (hW p)
  smul_mem' := by
    intro c V hV
    change HolomorphicField Y V at hV
    change HolomorphicField Y (c • V)
    intro p
    have h : fieldInChart Y p (c • V) =
        fun z => c • fieldInChart Y p V z := by
      funext z
      simp [fieldInChart, map_smul] <;> rfl
    rw [h]
    exact (hV p).const_smul c

/-- Restriction of the complex scalar action along the real inclusion. -/
instance tangentH0RealModule (Y : ComplexManifold.{u}) :
    Module ℝ ↥(tangentH0 Y) :=
  Module.compHom ↥(tangentH0 Y) (algebraMap ℝ ℂ)

/-- The real-linear map sending (P,Q) to P + εiQ. -/
def signedSum (Y : ComplexManifold.{u})
    (C : Submodule ℝ ↥(tangentH0 Y)) (ε : ℝ) :
    (↥C × ↥C) →ₗ[ℝ] ↥(tangentH0 Y) where
  toFun x := x.1.val + ((ε : ℂ) * Complex.I) • x.2.val
  map_add' x y := by
    let a : ℂ := (ε : ℂ) * Complex.I
    change (x.1.val + y.1.val) + a • (x.2.val + y.2.val) =
      (x.1.val + a • x.2.val) + (y.1.val + a • y.2.val)
    rw [smul_add]
    abel
  map_smul' r x := by
    let a : ℂ := (ε : ℂ) * Complex.I
    change (r : ℂ) • x.1.val + a • ((r : ℂ) • x.2.val) =
      (r : ℂ) • (x.1.val + a • x.2.val)
    rw [smul_add, smul_smul, smul_smul, mul_comm a (r : ℂ)]

/-- Total reality makes each of the two signed decompositions unique.
The image in the hypothesis forgets only the proof of holomorphicity,
so that the intersection is expressed using the imported `TotallyReal`. -/
theorem signedSum_injective (Y : ComplexManifold.{u})
    (C : Submodule ℝ ↥(tangentH0 Y))
    (ht : TotallyReal Y
      (Set.image (fun V : ↥(tangentH0 Y) => V.val)
        (C : Set ↥(tangentH0 Y))))
    (ε : ℝ) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    Function.Injective (signedSum Y C ε) := by
  have intersection_zero (V W : ↥(tangentH0 Y))
      (hV : V ∈ C) (hW : W ∈ C) (he : V = Complex.I • W) : V = 0 := by
    have hm : V.val ∈ ({0} : Set (FiberField Y)) := by
      unfold TotallyReal at ht
      rw [← ht]
      refine ⟨⟨V, hV, rfl⟩, W.val, ⟨W, hW, rfl⟩, ?_⟩
      exact congrArg (fun Z : ↥(tangentH0 Y) => Z.val) he.symm
    exact Subtype.ext (Set.mem_singleton_iff.mp hm)
  have hεc : (ε : ℂ) ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
    rcases hε with rfl | rfl <;> simp
  let a : ℂ := (ε : ℂ) * Complex.I
  have ha : a ≠ 0 := mul_ne_zero hεc Complex.I_ne_zero
  intro x y h
  change x.1.val + a • x.2.val = y.1.val + a • y.2.val at h
  -- The difference of the first components also belongs to iC.
  have hd : x.1.val - y.1.val =
      Complex.I • (ε • (y.2.val - x.2.val)) := by
    calc
      x.1.val - y.1.val =
          (x.1.val + a • x.2.val) - (y.1.val + a • x.2.val) := by abel
      _ = (y.1.val + a • y.2.val) - (y.1.val + a • x.2.val) := by rw [h]
      _ = a • (y.2.val - x.2.val) := by
        rw [smul_sub]
        abel
      _ = Complex.I • (ε • (y.2.val - x.2.val)) := by
        change ((ε : ℂ) * Complex.I) • (y.2.val - x.2.val) =
          Complex.I • ((ε : ℂ) • (y.2.val - x.2.val))
        rw [smul_smul, mul_comm Complex.I]
  have hP : x.1.val = y.1.val :=
    sub_eq_zero.mp (intersection_zero _ _
      (C.sub_mem x.1.property y.1.property)
      (C.smul_mem ε (C.sub_mem y.2.property x.2.property)) hd)
  -- Substitute the equality of first components and invert εi.
  rw [hP] at h
  have hs : a • x.2.val = a • y.2.val := add_left_cancel h
  have hQ : x.2.val = y.2.val := by
    calc
      x.2.val = a⁻¹ • (a • x.2.val) := by
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (a • y.2.val) := by rw [hs]
      _ = y.2.val := by
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact Prod.ext (Subtype.ext hP) (Subtype.ext hQ)

end NzLean.RelativelyKahlerFibrations.TotallyRealSignedSumInjective

end
