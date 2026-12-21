import NonlinearBKNMorphism.Analysis.Vanishing.ChernFromMetric
import NonlinearBKNMorphism.Analysis.Vanishing.VectorChernVanishing
import NonlinearBKNMorphism.Geometry.HarmonicMetric.UnitaryGauge

/-!
# From the Gram matrix of a local frame to its Chern connection

Apply Gram–Schmidt to the metric measured on fixed vectors in the
trivialization. The unitary coordinate matrix is smooth in operator norm,
so its first derivative constructs the Chern form and its curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex
open scoped ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {c : OpenPartialHomeomorph S E}

/-- In a local trivialization smoothness of the Hermitian metric is
tested by its values on every pair of fixed vectors. -/
structure MetricFrame (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (V : S → Type*) [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    (c : OpenPartialHomeomorph S E) where
  frame : ∀ y : E, W ≃ₗ[ℂ] V (c.symm y)
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => inner ℂ (frame y a) (frame y b)) c.target

namespace MetricFrame

variable (F : MetricFrame W V c)

def coeff (u : ∀ s, V s) (x : E) := (F.frame x).symm (u (c.symm x))

def gram (x : E) : Graphs.Hermitian W
    (ContinuousLinearMap.lsmul ℝ ℂ (E := W) I).toLinearMap where
  form :=
    { toFun := fun a =>
        { toFun := fun b => inner ℂ (F.frame x a) (F.frame x b)
          map_add' := by intros; rw [map_add, inner_add_right]
          map_smul' := by
            intro r b
            change inner ℂ (F.frame x a) ((F.frame x).restrictScalars ℝ (r • b)) = _
            rw [map_smul,inner_smul_right_eq_smul]; rfl }
      map_add' := by
        intro a b
        ext1 d
        change inner ℂ (F.frame x (a + b)) (F.frame x d) = _
        rw [map_add,inner_add_left]; rfl
      map_smul' := by
        intro r a
        ext1 d
        change inner ℂ ((F.frame x).restrictScalars ℝ (r • a)) (F.frame x d) =
          r • inner ℂ (F.frame x a) (F.frame x d)
        rw [map_smul,inner_smul_left_eq_smul]; rfl }
  linear_I := by
    intro a b
    change inner ℂ (F.frame x a) (F.frame x (I • b)) = I * inner ℂ (F.frame x a) (F.frame x b)
    rw [map_smul,inner_smul_right]
  symm := fun a b => (inner_conj_symm (𝕜 := ℂ) (F.frame x a) (F.frame x b)).symm
  pos := fun a ha => (re_inner_self_pos (𝕜 := ℂ)).mpr ((F.frame x).map_ne_zero_iff.mpr ha)

variable [FiniteDimensional ℂ W]

private theorem matrix_smooth (J : E → W ≃L[ℂ] W) {x : E}
    (h : ∀ a, ContDiffAt ℝ ∞ (fun y => J y a) x) :
    ContDiffAt ℝ ∞ (Metric.matrix J) x := by
  let b := Module.finBasis ℂ W
  let T := fun i => ContinuousLinearMap.smulRightL ℂ W W (b.coord i).toContinuousLinearMap
  have he : Metric.matrix J = fun y => ∑ i, T i (J y (b i)) := by
    funext y
    ext a
    rw [_root_.sum_apply]
    change J y a = ∑ i, b.repr a i • J y (b i)
    simpa only [map_sum,map_smul] using congrArg (J y) (b.sum_repr a).symm
  rw [he]
  exact ContDiffAt.sum fun i _ =>
    ((T i).restrictScalars ℝ).contDiff.contDiffAt.comp x (h _)

theorem exists_matrix :
    ∃ J : E → W ≃L[ℂ] W,
      (∀ x ∈ c.target, ∀ a, ‖F.frame x a‖ = ‖J x a‖) ∧
      (∀ x ∈ c.target, ContDiffAt ℝ ∞ (Metric.matrix J) x) := by
  let _ : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W
  obtain ⟨L,hL,hs,-⟩ := HarmonicMetric.exists_unitaryGauge c.open_target
    (fun x a b => inner ℂ (F.frame x a) (F.frame x b))
    (fun x _ => ⟨F.gram x,fun _ _ => rfl⟩) F.smooth
  refine ⟨fun x => (L x).toContinuousLinearEquiv,?_,?_⟩
  · intro x hx a
    change ‖F.frame x a‖ = ‖L x a‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hL x hx]
  intro x hx
  apply matrix_smooth
  intro a
  exact (hs (x,a) hx).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := a)))

def J := F.exists_matrix.choose

theorem matrix_regular (x : E) (hx : x ∈ c.target) :
    ContDiffAt ℝ ∞ (Metric.matrix F.J) x := F.exists_matrix.choose_spec.2 x hx

local instance gramComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

/-- The Chern frame constructed from the bundle metric. The chosen
basis is used only for taking the trace on the base. -/
def toChern {n : ℕ} (e : E → Module.Basis (Fin n) ℂ E)
    (he : ∀ x ∈ c.target, ∀ i, ContinuousAt (fun y => e y i) x) : ChernFrame W V n c where
  frame := F.frame
  J := F.J
  norm := F.exists_matrix.choose_spec.1
  regular x hx := (Metric.real_smooth _ (F.matrix_regular x hx)).of_le (by simp)
  A := Metric.connection F.J
  diff x hx v := ((Metric.smooth _ (F.matrix_regular x hx)).clm_apply
    (contDiffAt_const (c := v))).differentiableAt (by simp)
  chern x hx := Metric.chern F.J ((F.matrix_regular x hx).differentiableAt (by simp))
  e := e
  continuous := he

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
