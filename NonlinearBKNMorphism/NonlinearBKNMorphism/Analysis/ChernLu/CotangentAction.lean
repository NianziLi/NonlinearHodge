import NonlinearBKNMorphism.Analysis.ChernLu.GraphOverlap

/-!
# Cotangent curvature on the Hom bundle

For a fixed tensor a the covector component of the Chern connection
acts by minus precomposition. Differentiating this identity proves
the corresponding rule for curvature and gives its matrix on the
cotangent factor, independent of the section and vertical metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Graph

open Complex Filter Bochner _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 300000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Column

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "U" => EuclideanSpace ℂ ι
local notation "F" => Columns ι V

private theorem dual_derivative {x : E} {P : E → F →L[ℝ] F} {A : E → U →L[ℝ] U}
    (hp : DifferentiableAt ℝ P x) (ha : DifferentiableAt ℝ A x)
    (he : ∀ y a v, eval (P y a) v = -(eval a (A y v))) (w : E) (a : F) (v : U) :
    eval (fderiv ℝ P x w a) v = -(eval a (fderiv ℝ A x w v)) := by
  let L : F →L[ℝ] V := ((ContinuousLinearMap.apply ℂ V v).comp
    eval.toContinuousLinearMap).restrictScalars ℝ
  have h₁ := L.hasFDerivAt.comp x (hp.hasFDerivAt.clm_apply (hasFDerivAt_const a x))
  have h₂ := (((eval a).restrictScalars ℝ).hasFDerivAt.comp x
    (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x))).neg
  have hh : L ∘ (fun y => P y a) =ᶠ[𝓝 x]
      fun y => -(((eval a).restrictScalars ℝ) (A y v)) := Eventually.of_forall (fun y => he y a v)
  have h := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq hh)) w
  simp only [ContinuousLinearMap.comp_apply,_root_.neg_apply,_root_.add_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add] at h
  exact h

private theorem dual_curvature {x : E} {P Q : E → F →L[ℝ] F} {A D : E → U →L[ℝ] U}
    (hp : DifferentiableAt ℝ P x) (hq : DifferentiableAt ℝ Q x)
    (ha : DifferentiableAt ℝ A x) (hd : DifferentiableAt ℝ D x)
    (he : ∀ y a v, eval (P y a) v = -(eval a (A y v)))
    (hf : ∀ y a v, eval (Q y a) v = -(eval a (D y v)))
    (r s : E) (a : F) (v : U) :
    eval (curv P Q r s x a) v = -(eval a (curv A D r s x v)) := by
  simp only [curv,map_sub,map_add,_root_.sub_apply,_root_.add_apply,he,hf,
    dual_derivative hp ha he,dual_derivative hq hd hf]
  abel

end Column

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 M] (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "B" => unitaryFrame Ω hΩ
local notation "F" => Columns (Index E) V
local notation "U" => Model E
local notation "center" => (fun p : M => chartAt E p p)

def tangentPart (p : M) (X x : E) : U →L[ℝ] U := realChern (tangent Ω hΩ p) x X

/-- Matrix of the contracted cotangent curvature, using the Chern
form of the actual base metric. -/
def cotangent (p : M) (j k : Index E) : ℂ :=
  ∑ i, I * (curv (tangentPart Ω hΩ p (B p i)) (tangentPart Ω hΩ p (I • B p i))
    (B p i) (I • B p i) (center p) (axes E j)) k

theorem matrix (g : Graph E M V) (hn : g.NormGerm Ω hΩ) (p : M) :
    (g.frame Ω hΩ hn p).CotangentMatrix (cotangent Ω hΩ p) := by
  let t := tangentPart Ω hΩ p
  let P := horizontalPart (V := V) Ω hΩ p
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  have hd (v : E) : DifferentiableAt ℝ (t v) (center p) :=
    ((smooth_realChern _ (tangent_smooth Ω hΩ p _ hx)).clm_apply
      (contDiffAt_const (c := v))).differentiableAt (by simp)
  have hp (v : E) : DifferentiableAt ℝ (P v) (center p) :=
    (horizontal_smooth Ω hΩ hx v).differentiableAt (by simp)
  have he (v y : E) (a : F) (w : U) : eval (P v y a) w = -(eval a (t v y w)) := by
    change eval (-(pre (chern (tangent Ω hΩ p) y v) a)) w = _
    rw [map_neg,_root_.neg_apply,eval_pre]
    rfl
  intro a j
  let L := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Index E => V) j
  change L (∑ i, (-I) • curv (P (B p i)) (P (I • B p i)) (B p i) (I • B p i)
      (center p) a) = _
  simp only [map_sum,map_smul,cotangent,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun k i => (I * (curv (t (B p i)) (t (I • B p i))
    (B p i) (I • B p i) (center p) (axes E j)) k) • a k)]
  apply Finset.sum_congr rfl
  intro i _
  let X := B p i
  let Y := I • X
  change (-I) • (curv (P X) (P Y) X Y (center p) a) j = _
  rw [← eval_basis,dual_curvature (hp X) (hp Y) (hd X) (hd Y) (he X) (he Y),
    neg_smul,smul_neg,neg_neg,eval_apply, Finset.smul_sum]
  simp only [smul_smul]
  rfl

end NonlinearBKNMorphism.ChernLu.HomChart.Graph

