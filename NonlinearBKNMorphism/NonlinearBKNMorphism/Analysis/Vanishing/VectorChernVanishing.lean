import NonlinearBKNMorphism.Analysis.Vanishing.VectorWeitzenbock
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

/-!
# Vanishing for holomorphic sections under a sign on the mean curvature

The section is a genuine dependent function on the base. In each chart
the holomorphic frame is related to a unitary frame by a matrix J. We use
the metric and holomorphic-column conditions of the Chern connection to
obtain the equation for the section in unitary coordinates. Compactness and
connectedness are used only through the maximum principle for its norm.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu NonlinearHodge.PaperGeometry
open scoped RealInnerProductSpace

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} {c : OpenPartialHomeomorph S E}

local instance realInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- A holomorphic frame of the fibers, its matrix in a unitary gauge,
and the Chern connection in that gauge. The basis e determines the
Hermitian contraction on the base. -/
structure ChernFrame (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (V : S → Type*) [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    (n : ℕ) (c : OpenPartialHomeomorph S E) where
  frame : ∀ y : E, W ≃ₗ[ℂ] V (c.symm y)
  J : E → W ≃L[ℂ] W
  norm : ∀ y ∈ c.target, ∀ z, ‖frame y z‖ = ‖J y z‖
  regular : ∀ y ∈ c.target, ContDiffAt ℝ 2 (Chern.realMatrix J) y
  A : OneForm E W
  diff : ∀ y ∈ c.target, ∀ v, DifferentiableAt ℝ (component A v) y
  chern : ∀ y ∈ c.target, Chern.At J (fun v a => A y v a) y
  e : E → Module.Basis (Fin n) ℂ E
  continuous : ∀ y ∈ c.target, ∀ i, ContinuousAt (fun z => e z i) y

namespace ChernFrame

variable (R : ChernFrame W V n c) (u : ∀ s, V s)

/-- In holomorphic coordinates the section is tested by complex differentiability. -/
def coeff (x : E) : W := (R.frame x).symm (u (c.symm x))

def Holomorphic : Prop := DifferentiableOn ℂ (R.coeff u) c.target

def unitary (x : E) : W := R.J x (R.coeff u x)

def Positive : Prop :=
  ∀ x ∈ c.target, ∀ a, 0 ≤ ⟪mean R.A x (R.e x) a,a⟫

theorem metric : UnitaryOn R.A c.target :=
  ⟨R.diff,fun x hx => (R.chern x hx).metric⟩

theorem norm_eq {x : E} (hx : x ∈ c.target) : ‖u (c.symm x)‖ = ‖R.unitary u x‖ := by
  simpa [unitary,coeff] using R.norm x hx (R.coeff u x)

theorem norm_germ {x : E} (hx : x ∈ c.target) :
    (fun s => ‖u s‖ ^ 2) ∘ c.symm =ᶠ[𝓝 x] fun y => ‖R.unitary u y‖ ^ 2 := by
  filter_upwards [c.open_target.mem_nhds hx] with y hy
  simp only [Function.comp_apply,R.norm_eq u hy]

theorem differential_apply (h : R.Holomorphic u) {x : E} (hx : x ∈ c.target) (v : E) :
    differential R.A (R.unitary u) x v =
      Chern.column R.J (fun v a => R.A x v a) x v (R.coeff u x) +
        R.J x (fderiv ℝ (R.coeff u) x v) := by
  have ha := (h.differentiableAt (c.open_target.mem_nhds hx)).restrictScalars ℝ
  have hd := (R.chern x hx).diff.hasFDerivAt.clm_apply ha.hasFDerivAt
  change fderiv ℝ (fun y => Chern.realMatrix R.J y (R.coeff u y)) x v +
      R.A x v (R.unitary u x) = _
  rw [hd.fderiv]
  simp only [Chern.column, _root_.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  change R.J x (fderiv ℝ (R.coeff u) x v) + _ + _ = _
  unfold unitary
  abel

theorem covariant_holomorphic (h : R.Holomorphic u) :
    HolomorphicOn R.A (R.unitary u) c.target := by
  intro x hx v
  have ha := h.differentiableAt (c.open_target.mem_nhds hx)
  rw [R.differential_apply u h hx,R.differential_apply u h hx,
    (R.chern x hx).hol,ha.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_add]

variable [FiniteDimensional ℂ E] [CompleteSpace W]

theorem unitary_regular (h : R.Holomorphic u) {x : E} (hx : x ∈ c.target) :
    ContDiffAt ℝ 2 (R.unitary u) x := by
  have ha := MultiComplexRegularity.differentiableOn_contDiffOn_complex c.open_target h
  exact (R.regular x hx).clm_apply
    (((ha.contDiffAt (c.open_target.mem_nhds hx)).restrict_scalars ℝ).of_le (by simp))

theorem norm_regular (h : R.Holomorphic u) {x : E} (hx : x ∈ c.target) :
    ContDiffAt ℝ 2 ((fun s => ‖u s‖ ^ 2) ∘ c.symm) x :=
  ((R.unitary_regular u h hx).norm_sq ℂ).congr_of_eventuallyEq (R.norm_germ u hx)

/-- The scalar Weitzenböck formula in holomorphic coordinates. -/
theorem formula (h : R.Holomorphic u) {x : E} (hx : x ∈ c.target) :
    laplacian ((fun s => ‖u s‖ ^ 2) ∘ c.symm) x (R.e x) =
      2 * (∑ i, ‖differential R.A (R.unitary u) x (R.e x i)‖ ^ 2) +
      ⟪mean R.A x (R.e x) (R.unitary u x),R.unitary u x⟫ := by
  rw [← weitzenbock R.metric c.open_target hx (R.unitary_regular u h hx)
    (R.covariant_holomorphic u h)]
  exact Finset.sum_congr rfl fun i _ => levi_congr (R.norm_germ u hx) _

theorem subharmonic (h : R.Holomorphic u) (hp : R.Positive) {x : E} (hx : x ∈ c.target) :
    0 ≤ laplacian ((fun s => ‖u s‖ ^ 2) ∘ c.symm) x (R.e x) := by
  rw [R.formula u h hx]
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hp x hx _)

theorem rigid (h : R.Holomorphic u) (hp : R.Positive)
    {r : ℝ} (hr : ∀ s, ‖u s‖ ^ 2 = r) {x : E} (hx : x ∈ c.target) :
    differential R.A (R.unitary u) x = 0 ∧ mean R.A x (R.e x) (R.unitary u x) = 0 := by
  have hz : laplacian ((fun s => ‖u s‖ ^ 2) ∘ c.symm) x (R.e x) = 0 :=
    Finset.sum_eq_zero fun _ _ => levi_of_constant (c := r) (Eventually.of_forall fun y => hr _) _
  rw [R.formula u h hx] at hz
  have he := hp x hx (R.unitary u x)
  have hd : 0 ≤ ∑ i, ‖differential R.A (R.unitary u) x (R.e x i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨differential_zero (R.covariant_holomorphic u h) hx (R.e x) (by linarith),
    kernel_of_zero _ (R.metric.mean_symmetric c.open_target hx (R.e x))
      (hp x hx) _ (by linarith)⟩

end ChernFrame

section Global

variable [ChartedSpace E S] [FiniteDimensional ℂ E] [CompleteSpace W]
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)
    (h : ∀ p, (R p).Holomorphic u) (hp : ∀ p, (R p).Positive)

include h in
theorem continuous_section_norm : Continuous (fun s => ‖u s‖ ^ 2) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let c := chartAt E s
  have hs : s ∈ c.source := mem_chart_source E s
  have hw := ((R s).norm_regular u (h s) (c.map_source hs)).continuousAt
  apply (hw.comp (c.continuousAt hs)).congr
  filter_upwards [c.open_source.mem_nhds hs] with y hy
  change ‖u (c.symm (c y))‖ ^ 2 = ‖u y‖ ^ 2
  rw [c.left_inv hy]

variable [CompactSpace S] [ConnectedSpace S]

include h hp in
/-- Constancy follows from the local formula without any Kähler hypothesis. -/
theorem section_norm_constant : ∃ r : ℝ, ∀ s, ‖u s‖ ^ 2 = r := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  apply compact_hermitian_maximum (E := E) (n := n) (continuous_section_norm R u h)
  intro p
  refine ⟨chartAt E p,(R p).e,mem_chart_source E p,?_⟩
  intro x hx
  exact ⟨(R p).norm_regular u (h p) hx, (R p).continuous x hx,
    (R p).subharmonic u (h p) (hp p) hx⟩

include h hp in
/-- Under semipositivity each holomorphic section is Chern-parallel,
and belongs to the kernel of the mean curvature in each chart. -/
theorem parallel_and_kernel (p : S) {x : E} (hx : x ∈ (chartAt E p).target) :
    differential (R p).A ((R p).unitary u) x = 0 ∧
    mean (R p).A x ((R p).e x) ((R p).unitary u x) = 0 := by
  obtain ⟨r,hr⟩ := section_norm_constant R u h hp
  exact (R p).rigid u (h p) (hp p) hr hx

include h hp in
/-- Positivity at one point suffices for the vanishing of all global
holomorphic sections. -/
theorem section_vanishes (p : S) {x : E} (hx : x ∈ (chartAt E p).target)
    (hpos : ∀ z : W, z ≠ 0 → 0 < ⟪mean (R p).A x ((R p).e x) z,z⟫) :
    u = 0 := by
  have he : (R p).unitary u x = 0 := by
    by_contra hn
    have hq := hpos _ hn
    rw [(parallel_and_kernel R u h hp p hx).2,inner_zero_left] at hq
    exact lt_irrefl _ hq
  obtain ⟨r,hr⟩ := section_norm_constant R u h hp
  have hr0 : r = 0 := by
    rw [← hr ((chartAt E p).symm x),(R p).norm_eq u hx,he]
    simp
  funext s
  simpa [hr0] using hr s

end Global

end NonlinearBKNMorphism.Vanishing.Vector
