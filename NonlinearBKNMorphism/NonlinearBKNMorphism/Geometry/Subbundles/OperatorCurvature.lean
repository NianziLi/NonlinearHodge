import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveConnection
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorCurvature
import Mathlib.Tactic.Module

/-!
# The projective curvature in every vector bundle frame

The four type components recover the real curvature used in the
projective degree integral. Taking the trace therefore gives exactly
the same first Chern form in every admissible frame.
-/

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection

open Subbundles Subbundles.Projective537
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : Atlas B S E ι} {i : ι} {s : S} (L : A.Connection)

private theorem split_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (u v : W) :
    splitC true u v + splitC false u v = u := by
  change (2 : ℂ)⁻¹ • (u - Complex.I • v) + (2 : ℂ)⁻¹ • (u + Complex.I • v) = _
  module

omit [FiniteDimensional ℂ E] in
private theorem sum_derivative (hi : s ∈ A.baseSet i) (v w : B) :
    let x := chartAt B s s
    fderiv ℝ (L.centered i s) 0 v w =
      fderiv ℝ (L.part true i s w) x v + fderiv ℝ (L.part false i s w) x v := by
  let x := chartAt B s s
  let M := inBase L.form i s
  have hm : DifferentiableAt ℝ M x := (L.smooth i s hi).differentiableAt (by simp)
  have ha : HasFDerivAt M (fderiv ℝ M x) (x + 0) := by rw [add_zero];exact hm.hasFDerivAt
  have hb : HasFDerivAt (L.centered i s) (fderiv ℝ M x) 0 :=
    ha.comp 0 ((hasFDerivAt_id (0 : B)).const_add x)
  let R := ContinuousLinearMap.apply ℝ (E →L[ℂ] E) w
  have he : L.part true i s w + L.part false i s w = R ∘ M :=
    funext fun z => split_sum (M z w) (M z (Complex.I • w))
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_add (L.part_diff true hi w) (L.part_diff false hi w),
    fderiv_comp _ R.differentiableAt hm,R.fderiv] at hd
  rw [hb.fderiv]
  exact DFunLike.congr_fun hd.symm v

omit [FiniteDimensional ℂ E] in
private theorem sum_part (i : ι) (s : S) (v : B) :
    L.centered i s 0 v =
      L.part true i s v (chartAt B s s) + L.part false i s v (chartAt B s s) := by
  rw [centered,add_zero]
  exact (split_sum _ _).symm

omit [FiniteDimensional ℂ E] in
theorem centered_curvature (hi : s ∈ A.baseSet i) (v w : B) :
    let K := fun p q => Vector.curvature p q (L.part p i s v) (L.part q i s w)
      (chartAt B s s) v w
    Projective537.curvature (L.centered i s) 0 v w =
      K true true + (K true false + K false true) + K false false := by
  dsimp only
  have hd (u : B → E →L[ℂ] E) (b : B) :
      fderiv ℝ u (chartAt B s s) b = delta true u (chartAt B s s) b +
        delta false u (chartAt B s s) b := (split_sum _ _).symm
  rw [Projective537.curvature,L.sum_derivative hi,L.sum_derivative hi,
    L.sum_part,L.sum_part,hd (L.part true i s w),hd (L.part false i s w),
    hd (L.part true i s v),hd (L.part false i s v)]
  simp only [Vector.curvature,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
  abel

variable [IsManifold 𝓘(ℝ,B) ∞ S]

omit [FiniteDimensional ℂ E] in
theorem totalCurv_centered (hi : s ∈ A.baseSet i) (v w : B) (r : E) :
    A.frame i s (L.totalCurv s v w r) =
      Projective537.curvature (L.centered i s) 0 v w (A.frame i s r) := by
  rw [L.centered_curvature hi]
  simp only [totalCurv,add_apply,map_add,L.curv_frame _ _ hi]

omit [FiniteDimensional ℂ E] in
theorem chernForm_frame (hi : s ∈ A.baseSet i) :
    L.chernForm s = firstChern (L.centered i s) 0 := by
  have tr (i : ι) (hi : s ∈ A.baseSet i) (v w : B) :
      LinearMap.trace ℂ E (Projective537.curvature (L.centered i s) 0 v w).toLinearMap =
        LinearMap.trace ℂ E (L.totalCurv s v w).toLinearMap := by
    let U := (A.frame i s).toLinearMap
    let V := (A.unframe i s).toLinearMap
    let M := (L.totalCurv s v w).toLinearMap
    have he : (Projective537.curvature (L.centered i s) 0 v w).toLinearMap =
        U * (M * V) := by
      ext r
      exact (congrArg (Projective537.curvature (L.centered i s) 0 v w)
        (A.frame_unframe hi r).symm).trans (L.totalCurv_centered hi v w _).symm
    have hh : V * U = 1 := LinearMap.ext fun r => A.unframe_frame hi r
    rw [he,LinearMap.trace_mul_comm ℂ U, mul_assoc,hh,mul_one]
  funext a b
  rw [chernForm,gaugeAt,firstChern,firstChern,tr _ hi,tr _ (A.mem_baseSet_at s)]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection
