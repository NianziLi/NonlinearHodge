import NonlinearBKNMorphism.Analysis.Vanishing.VectorGram
import NonlinearBKNMorphism.Analysis.ChernLu.NormalFrames

/-!
# Chern forms on charts with an arbitrary complex norm

An auxiliary complex linear identification of the parameter space with
Euclidean space allows the unitary Chern construction to be applied even
to product charts. The resulting Chern equations use the given norm.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

abbrev Form (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  Graphs.Hermitian V (ContinuousLinearMap.lsmul ℝ ℂ (E := V) I).toLinearMap

def op (J : E → V ≃L[ℂ] V) (x : E) : V →L[ℂ] V := (J x).toContinuousLinearMap

theorem smooth_op {J : E → V ≃L[ℂ] V} {x : E}
    (h : ∀ a, ContDiffAt ℝ ∞ (fun y => J y a) x) :
    ContDiffAt ℝ ∞ (op J) x := by
  let b := Module.finBasis ℂ V
  let T := fun i => ContinuousLinearMap.smulRightL ℂ V V (b.coord i).toContinuousLinearMap
  have he : op J = fun y => ∑ i, T i (J y (b i)) := by
    funext y
    ext a
    rw [_root_.sum_apply]
    change J y a = ∑ i, b.repr a i • J y (b i)
    simpa only [map_sum,map_smul] using congrArg (J y) (b.sum_repr a).symm
  rw [he]
  exact ContDiffAt.sum fun i _ =>
    ((T i).restrictScalars ℝ).contDiff.contDiffAt.comp x (h _)

/-- A smooth Hermitian metric on an open subset of the model space. -/
structure LocalMetric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : Set E) where
  pair : E → V → V → ℂ
  positive : ∀ x ∈ D, ∃ H : Form V, ∀ a b, H.form a b = pair x a b
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => pair x a b) D

namespace LocalMetric
variable {D : Set E} (h : LocalMetric V D) (ho : IsOpen D)

include ho in
theorem gauge : ∃ J : E → V ≃L[ℂ] V,
    (∀ x ∈ D, ∀ a b, inner ℂ (J x a) (J x b) = h.pair x a b) ∧
    (∀ x ∈ D, ContDiffAt ℝ ∞ (op J) x) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
  obtain ⟨A,hA,hd,-⟩ := HarmonicMetric.exists_unitaryGauge ho h.pair h.positive h.smooth
  refine ⟨fun y => (A y).toContinuousLinearEquiv,hA,?_⟩
  intro x hx
  apply smooth_op
  intro a
  exact (hd (x,a) hx).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := a)))

def J (ho : IsOpen D) := (h.gauge ho).choose

theorem gram (x : E) (hx : x ∈ D) (a b : V) :
    inner ℂ (h.J ho x a) (h.J ho x b) = h.pair x a b :=
  (h.gauge ho).choose_spec.1 x hx a b

theorem regular (x : E) (hx : x ∈ D) : ContDiffAt ℝ ∞ (op (h.J ho)) x :=
  (h.gauge ho).choose_spec.2 x hx

end LocalMetric

variable [FiniteDimensional ℂ E]

private def source (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : E ≃L[ℂ] Model E :=
  (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (Module.finrank ℂ E) => ℂ)).symm

local instance hermComplete : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

variable (J : E → V ≃L[ℂ] V) {x : E}

open Vanishing.Vector.Metric in
/-- Chern form with complex-linear endomorphism values in unitary coordinates. -/
def chern (x : E) : E →L[ℝ] V →L[ℂ] V :=
  let T := (anti (J ∘ (source E).symm) (source E x)).comp
    ((source E).toContinuousLinearMap.restrictScalars ℝ)
  (starL' ℝ : (V →L[ℂ] V) ≃L[ℝ] (V →L[ℂ] V)).toContinuousLinearMap.comp T - T

def realChern : Coeff E V :=
  fun x => (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).comp (chern J x)

open Vanishing.Vector.Metric in
theorem smooth_chern (h : ContDiffAt ℝ ∞ (op J) x) :
    ContDiffAt ℝ ∞ (chern J) x := by
  let A := source E
  have h₁ : ContDiffAt ℝ ∞ (matrix (J ∘ A.symm)) (A x) := by
    apply ContDiffAt.comp (g := op J) (f := A.symm) (A x) _ (A.symm.contDiff.contDiffAt.restrict_scalars ℝ)
    rwa [A.symm_apply_apply]
  have h₂ := ((anti_smooth _ h₁).comp x (A.contDiff.contDiffAt.restrict_scalars ℝ)).clm_comp
    (contDiffAt_const (c := A.toContinuousLinearMap.restrictScalars ℝ))
  exact (contDiffAt_const.clm_comp h₂).sub h₂

theorem smooth_realChern (h : ContDiffAt ℝ ∞ (op J) x) :
    ContDiffAt ℝ ∞ (realChern J) x :=
  contDiffAt_const.clm_comp (smooth_chern J h)

theorem chern_at (h : ContDiffAt ℝ ∞ (op J) x) :
    Chern.At J (fun v a => chern J x v a) x := by
  let A := source E
  let K := J ∘ A.symm
  have h₁ : ContDiffAt ℝ ∞ (Vanishing.Vector.Metric.matrix K) (A x) := by
    apply ContDiffAt.comp (g := op J) (f := A.symm) (A x) _ (A.symm.contDiff.contDiffAt.restrict_scalars ℝ)
    rwa [A.symm_apply_apply]
  have hk := Vanishing.Vector.Metric.chern K (h₁.differentiableAt (by simp))
  have he : Chern.realMatrix J = Chern.realMatrix K ∘ A := by
    funext y
    simp only [Chern.realMatrix, Function.comp_apply, K, A.symm_apply_apply]
  have dd : HasFDerivAt (Chern.realMatrix J)
      ((fderiv ℝ (Chern.realMatrix K) (A x)).comp
        (A.toContinuousLinearMap.restrictScalars ℝ)) x := by
    rw [he]
    exact hk.diff.hasFDerivAt.comp x (A.hasFDerivAt.restrictScalars ℝ)
  refine ⟨dd.differentiableAt, fun v a b => hk.metric (A v) a b, ?_⟩
  intro v a
  have hc := hk.hol (A v) a
  have hkx : K (A x) = J x := by simp only [K, Function.comp_apply, A.symm_apply_apply]
  unfold Chern.column at hc ⊢
  rw [hkx, ← map_smul A I v] at hc
  rw [dd.fderiv]
  exact hc

end NonlinearBKNMorphism.ChernLu.HomChart

