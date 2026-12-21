import NonlinearBKNMorphism.Geometry.Graphs.Induced
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Integrability in coordinates for an immersed sub-fibration

Li–Sheng, Proposition 6.8(i). A real coordinate system carrying an endomorphism
to multiplication by `I` is a complex chart. The chain rule forces compatibility
on the entire overlap, and also gives holomorphicity of intertwining maps.
The model of a complex atlas need not be the one used for the real manifold.
-/

open scoped Manifold ContDiff Topology
open Filter NonlinearHodge.PaperGeometry
noncomputable section

namespace NonlinearBKNMorphism.Graphs

namespace ComplexCoordinates

variable {D A E G X Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]
/-- The real derivative in the preferred real chart identifications. -/
def realD (D A : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {X Z : Type*}
    [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]
    (f : X → Z) (x : X) : D →L[ℝ] A :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,A) f x

theorem realD_comp {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace Y] [ChartedSpace H Y] (x : X) {f : X → Z} {g : Z → Y}
    (hg : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,H) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,A) f x) :
    realD D H (g ∘ f) x = (realD A H g (f x)).comp (realD D A f x) :=
  mfderiv_comp x hg hf

theorem realD_congr {x : X} {f g : X → Z} (h : f =ᶠ[𝓝 x] g) :
    realD D A f x = realD D A g x := h.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,A))

@[simp] theorem realD_id (x : X) : realD D D id x = ContinuousLinearMap.id ℝ D :=
  mfderiv_id (I := 𝓘(ℝ,D)) (x := x)

@[simp] theorem realD_model (f : D → A) (x : D) : realD D A f x = fderiv ℝ f x :=
  mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)

/-- Differentiate the local left inverse on the real manifolds. -/
theorem realD_left_inv (e : OpenPartialHomeomorph X Z) {x : X} (hx : x ∈ e.source)
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,A) e x)
    (hg : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,D) e.symm (e x)) :
    Function.LeftInverse (realD A D e.symm (e x)) (realD D A e x) := by
  have h : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.eventually_mem hx] with y hy using e.left_inv hy
  have he := realD_congr (D := D) (A := D) h
  rw [realD_comp x hg hf, realD_id] at he
  exact fun v => DFunLike.congr_fun he v

/-- Local coordinates adapted to a real bundle endomorphism. -/
structure Chart (J : X → D →ₗ[ℝ] D) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] where
  e : OpenPartialHomeomorph X E
  forward : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) 1 e x
  inverse : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) 1 e.symm y
  cr : ∀ x ∈ e.source, ∀ v, realD D E e x (J x v) = Complex.I • realD D E e x v

variable {J : X → D →ₗ[ℝ] D} {K : Z → A →ₗ[ℝ] A}

omit [IsScalarTower ℝ ℂ E] in
theorem Chart.left (c : Chart J E) {x : X} (hx : x ∈ c.e.source) :
    Function.LeftInverse (realD E D c.e.symm (c.e x)) (realD D E c.e x) :=
  realD_left_inv c.e hx ((c.forward x hx).mdifferentiableAt one_ne_zero)
    ((c.inverse _ (c.e.map_source hx)).mdifferentiableAt one_ne_zero)

omit [IsScalarTower ℝ ℂ E] in
theorem Chart.right (c : Chart J E) {y : E} (hy : y ∈ c.e.target) :
    Function.LeftInverse (realD D E c.e (c.e.symm y)) (realD E D c.e.symm y) :=
  realD_left_inv c.e.symm hy ((c.inverse y hy).mdifferentiableAt one_ne_zero)
    ((c.forward _ (c.e.map_target hy)).mdifferentiableAt one_ne_zero)

omit [IsScalarTower ℝ ℂ E] in
theorem Chart.cr_inv (c : Chart J E) {y : E} (hy : y ∈ c.e.target) (v : E) :
    realD E D c.e.symm y (Complex.I • v) =
      J (c.e.symm y) (realD E D c.e.symm y v) := by
  apply (c.left (c.e.map_target hy)).injective
  rw [c.cr _ (c.e.map_target hy), c.right hy v, c.right hy]

/-- The map in a pair of adapted charts is complex differentiable at every
point where the intertwining equation holds. -/
theorem Chart.holomorphic (c : Chart J E) (d : Chart K G) {f : X → Z} {y : E}
    (hy : y ∈ c.e.target) (hz : f (c.e.symm y) ∈ d.e.source)
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,A) f (c.e.symm y))
    (hJ : ∀ v, realD D A f (c.e.symm y) (J (c.e.symm y) v) =
      K (f (c.e.symm y)) (realD D A f (c.e.symm y) v)) :
    DifferentiableAt ℂ (d.e ∘ f ∘ c.e.symm) y := by
  have ha := (c.inverse y hy).mdifferentiableAt one_ne_zero
  have hb := (d.forward _ hz).mdifferentiableAt one_ne_zero
  have hu := hf.comp y ha
  refine differentiableAt_complex_of_real
    (mdifferentiableAt_iff_differentiableAt.mp (hb.comp y hu)) ?_
  intro v
  rw [← realD_model, realD_comp y hb hu, realD_comp y hf ha]
  simp only [ContinuousLinearMap.comp_apply, c.cr_inv hy, hJ, Function.comp_apply,
    d.cr _ hz]

private theorem complexC1 {f : E → G} {s : Set E} (hs : IsOpen s)
    (hr : ContDiffOn ℝ 1 f s) (hc : ∀ y ∈ s, DifferentiableAt ℂ f y) :
    ContDiffOn ℂ 1 f s := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs,
    contDiffOn_zero] at hr ⊢
  refine ⟨fun y hy => (hc y hy).differentiableWithinAt, by simp, ?_⟩
  apply (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).isInducing.continuousOn_iff.mpr
  exact hr.2.2.congr fun y hy => ((hc y hy).hasFDerivAt.restrictScalars ℝ).fderiv.symm

/-- The transition on its full natural domain. -/
theorem Chart.transition (c d : Chart J E) :
    ContDiffOn ℂ 1 (d.e ∘ c.e.symm) (c.e.symm.trans d.e).source := by
  apply complexC1 (c.e.symm.trans d.e).open_source
  · intro y hy
    exact (contMDiffAt_iff_contDiffAt.mp
      ((d.forward _ hy.2).comp y (c.inverse y hy.1))).contDiffWithinAt
  · intro y hy
    exact c.holomorphic d (f := id) hy.1 hy.2 mdifferentiableAt_id (by simp)

/-- A covering by adapted charts. No transition law is assumed. -/
structure Cover (J : X → D →ₗ[ℝ] D) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] where
  atPoint : X → Chart J E
  mem : ∀ x, x ∈ (atPoint x).e.source

namespace Cover

variable (C : Cover J E) (T : Cover K G)

@[instance_reducible]
def charts : ChartedSpace E X where
  atlas := Set.range (fun x => (C.atPoint x).e)
  chartAt x := (C.atPoint x).e
  mem_chart_source := C.mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold : letI := C.charts
    IsManifold 𝓘(ℂ,E) 1 X := by
  let _ := C.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ((C.atPoint x).transition (C.atPoint y)).mono fun _ h => h.1

theorem holomorphic {f : X → Z} (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
    (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v)) :
    letI := C.charts
    letI := T.charts
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,G) f := by
  let _ := C.charts
  let _ := T.charts
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨(hf x).continuousAt, ?_⟩
  have hx := C.mem x
  have hz : f ((C.atPoint x).e.symm ((C.atPoint x).e x)) ∈ (T.atPoint (f x)).e.source := by
    rw [(C.atPoint x).e.left_inv hx]
    exact T.mem _
  exact ((C.atPoint x).holomorphic (T.atPoint (f x))
    ((C.atPoint x).e.map_source hx) hz (hf _) (h _)).differentiableWithinAt

/-- The projection to an already charted complex base. The chart at the
image point is exactly the identification used in its real tangent space. -/
theorem holomorphic_base [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    {f : X → Z} (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
    (h : ∀ x v, realD D A f x (J x v) = Complex.I • realD D A f x v) :
    letI := C.charts
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,A) f := by
  let _ := C.charts
  intro x
  let c := C.atPoint x
  let y := c.e x
  let g := f ∘ c.e.symm
  have hy : y ∈ c.e.target := c.e.map_source (C.mem x)
  have hc := (c.inverse y hy).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) g y := (hf _).comp y hc
  have hJ (v : E) : realD E A g y (Complex.I • v) = Complex.I • realD E A g y v := by
    rw [realD_comp y (hf _) hc, ContinuousLinearMap.comp_apply, c.cr_inv hy, h,
      ContinuousLinearMap.comp_apply]
  have hd : DifferentiableWithinAt ℝ ((chartAt A (g y)) ∘ g) (Set.range (id : E → E)) y :=
    hg.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hd
  have he : realD E A g y = fderiv ℝ ((chartAt A (g y)) ∘ g) y := by
    unfold realD mfderiv
    rw [ite_eq_left hg]
    change fderivWithin ℝ ((chartAt A (g y)) ∘ g) (Set.range (id : E → E)) y = _
    rw [Set.range_id, fderivWithin_univ]
  rw [he] at hJ
  have hxy : g y = f x := congrArg f (c.e.left_inv (C.mem x))
  rw [hxy] at hd hJ
  exact mdifferentiableAt_of_complex_realChartDerivative (hf x).continuousAt hd hJ

end Cover
end ComplexCoordinates
end NonlinearBKNMorphism.Graphs

