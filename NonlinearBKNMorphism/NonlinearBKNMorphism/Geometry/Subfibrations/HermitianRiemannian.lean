import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Geometry.Subfibrations.ContinuousMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import NonlinearBKNMorphism.Geometry.Subfibrations.RiemannianCompleteness

/-!
# A Riemannian metric from a positive (1,1) form

For Lemma 5.3 we use the actual tangent bundle topology. The metric on a
fiber is Ω(v,Jw). Its bounded unit ball is obtained by minimizing the
positive quadratic form on the sphere in the vector-space model.
-/

noncomputable section
open Filter Set Bundle FiberBundle Manifold Topology Bornology
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Subfibrations

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IR" => 𝓘(ℝ,E)
local notation "TM" => fun x : M => TangentSpace IR x
local notation "TX" => TangentBundle IR M
local notation "Pair" => TotalSpace (E × E) ((TM) ×ᵇ (TM))

/-- Continuity of the given almost complex endomorphism on the total
space of the tangent bundle. -/
def AlmostComplex.Continuous (J : AlmostComplex E M) : Prop :=
  _root_.Continuous (fun z : TX => (⟨z.1,J.J z.1 z.2⟩ : TX))

private theorem bounded_unit (q : E →L[ℝ] E →L[ℝ] ℝ)
    (hq : ∀ v, v ≠ 0 → 0 < q v v) :
    IsVonNBounded ℝ {v : E | q v v < 1} := by
  have lower : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Metric.sphere (0:E) 1, c ≤ q y y := by
    by_cases h : (Metric.sphere (0:E) 1).Nonempty
    · have d : Continuous (fun v => q v v) := q.continuous.clm_apply continuous_id
      obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn h d.continuousOn
      exact ⟨q y y,hq y (by rintro rfl; simp at hy),fun _ hv => hmin hv⟩
    · exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨c,hc,h⟩ := lower
  apply (NormedSpace.isVonNBounded_closedBall ℝ E (Real.sqrt c⁻¹)).subset
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hz : x = 0
  · rw [hz,norm_zero]
    exact Real.sqrt_nonneg _
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have h' := h _ hs
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← pow_two, inv_pow, inv_mul_eq_div] at h'
  apply Real.le_sqrt_of_sq_le
  rw [← one_div,le_div_iff₀ hc,mul_comm]
  exact ((le_div_iff₀ (sq_pos_of_pos hn)).mp h').trans (le_of_lt hx)

namespace AlmostComplex

variable (J : AlmostComplex E M) (Ω : TwoForm E M)

/-- Bilinear form on the model of a single tangent space. -/
def realForm (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  let L := Graphs.Hamiltonian.bilinear (Coupling.Global.val (A := E) Ω x)
  let K : E →ₗ[ℝ] E := J.J x
  let b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => L v (K w)) (by intros; simp)
      (by intros; simp) (by intros; simp) (by intros; simp)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

/-- The inner product before invoking any norm on the tangent space. -/
def innerForm (x : M) : TangentSpace IR x →L[ℝ] TangentSpace IR x →L[ℝ] ℝ := J.realForm Ω x

omit [IsManifold IR ∞ M] in
theorem innerForm_apply (x : M) (v w : TangentSpace IR x) :
    J.innerForm Ω x v w = Ω x ![v,J.J x w] := rfl

theorem continuous_diagonal {J : AlmostComplex E M} {Ω : TwoForm E M}
    (hJ : J.Continuous) (hΩ : SmoothTwo Ω) : _root_.Continuous (diagonal J Ω) := by
  have d := Graphs.continuousForm_of_smooth hΩ
  apply continuous_iff_continuousAt.mpr
  intro z
  exact Graphs.ContinuousForm.eval d (p := fun y : TX => y.1)
    (v := fun y => y.2) (w := fun y => J.J y.1 y.2) continuousAt_id
    (show Continuous _ from hJ).continuousAt
end AlmostComplex

namespace Hermitian

variable {J : AlmostComplex E M} {Ω : TwoForm E M} (h : Hermitian J Ω)

omit [IsManifold IR ∞ M] in
include h in
theorem symmetric (x : M) (v w : TangentSpace IR x) :
    J.innerForm Ω x v w = J.innerForm Ω x w v := by
  let L := Graphs.Hamiltonian.bilinear (Coupling.Global.val (A := E) Ω x)
  have e : L (J.J x w) (J.J x (J.J x v)) = L w (J.J x v) := h.2.1 _ w _
  rw [J.sq] at e
  exact (Coupling.swap_two (Coupling.Global.val (A := E) Ω x) v (J.J x w)).trans
    ((map_neg (L (J.J x w)) v).symm.trans e)

omit [IsManifold IR ∞ M] in
include h in
theorem bounded (x : M) :
    IsVonNBounded ℝ {v : TangentSpace IR x | J.innerForm Ω x v v < 1} :=
  bounded_unit (J.realForm Ω x) fun v hv => h.2.2 ⟨x,v⟩ hv

include h in
theorem continuous_diagonal (hJ : J.Continuous) : Continuous (diagonal J Ω) := by
  exact AlmostComplex.continuous_diagonal hJ h.1

include h in
theorem continuous_eval (hJ : J.Continuous) :
    Continuous (fun p : Pair => J.innerForm Ω p.1 p.2.1 p.2.2) := by
  have d := Graphs.continuousForm_of_smooth h.1
  have diag := (FiberBundle.Prod.isInducing_diag E (TM) E (TM)).continuous
  apply continuous_iff_continuousAt.mpr
  intro p
  exact Graphs.ContinuousForm.eval d (p := fun y : Pair => y.1)
    (v := fun y => y.2.1) (w := fun y => J.J y.1 y.2.2) diag.fst.continuousAt
    ((show Continuous _ from hJ).comp diag.snd).continuousAt

/-- The continuous Riemannian metric associated to a Hermitian form. -/
def riemannianMetric (h : Hermitian J Ω) (hJ : J.Continuous) :
    Bundle.ContinuousRiemannianMetric E (TM) where
  inner := J.innerForm Ω
  symm := h.symmetric
  pos x v hv := h.2.2 ⟨x,v⟩ hv
  isVonNBounded := h.bounded
  continuous := continuous_bilinear_of_eval _ (h.continuous_eval hJ)

theorem inner_diag (h : Hermitian J Ω) (hJ : J.Continuous)
    (x : M) (v : TangentSpace IR x) :
    (h.riemannianMetric hJ).inner x v v = diagonal J Ω ⟨x,v⟩ := rfl

theorem norm_sq (h : Hermitian J Ω) (hJ : J.Continuous)
    (x : M) (v : TangentSpace IR x) :
    letI : Bundle.RiemannianBundle (TM) := ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
    ‖v‖ ^ 2 = diagonal J Ω ⟨x,v⟩ := by
  let _ : Bundle.RiemannianBundle (TM) := ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  rw [← real_inner_self_eq_norm_sq]
  rfl

/-- The path metric on a connected manifold. -/
abbrev metricSpace [T3Space M] [PreconnectedSpace M] (h : Hermitian J Ω) (hJ : J.Continuous) :
    MetricSpace M := by
  letI : Bundle.RiemannianBundle (TM) := ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  exact riemannianMetricSpace IR M

theorem metric_topology [T3Space M] [PreconnectedSpace M]
    (h : Hermitian J Ω) (hJ : J.Continuous) :
    (h.metricSpace hJ).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := rfl

end Hermitian

section Complex

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- In a holomorphic chart the real tangent trivialization commutes
with multiplication by the imaginary unit. -/
theorem continuous_complexJ (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] :
    (complexJ E M).Continuous := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := continuousAt_id (x := z)
  rw [FiberBundle.continuousAt_totalSpace] at h ⊢
  refine ⟨h.1,
    (h.2.const_smul Complex.I).congr_of_eventuallyEq ?_⟩
  let c := chartAt E z.1
  let e := trivializationAt E (fun y : M => TangentSpace 𝓘(ℝ,E) y) z.1
  filter_upwards [h.1.eventually (c.open_source.eventually_mem (mem_chart_source E z.1))] with w hw
  have hw' : w.1 ∈ c.source := hw
  have hwe : w.1 ∈ e.baseSet := hw'
  change (e ⟨w.1, (complexJ E M).J w.1 w.2⟩).2 = Complex.I • (e ⟨w.1,w.2⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hwe,
    ← e.continuousLinearMapAt_apply_of_mem ℝ hwe,
    TangentBundle.continuousLinearMapAt_trivializationAt hw']
  exact complexJ_mfderiv (g := c)
    ((contMDiffOn_chart (I := 𝓘(ℂ,E)) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hw') |>.mdifferentiableAt (by simp))
    ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hw') |>.mdifferentiableAt (by simp)) w.2

theorem continuous_diagonal_of_smooth {Ω : TwoForm E M} (h : SmoothTwo Ω) :
    Continuous (diagonal (complexJ E M) Ω) :=
  AlmostComplex.continuous_diagonal (continuous_complexJ E M) h

end Complex

end NonlinearBKNMorphism.Subfibrations
