import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernComponents

/-! # Fiberwise holomorphicity and preservation by the global Chern lift -/

noncomputable section
open Filter Complex
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0) {f : X → S}
    (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)

/-- Express the indicated component of a global tangent field on a chart
domain and extend by zero outside. Only its germ inside the chart is used. -/
private def chartComponent (i : ι)
    (field : (x : (A.charts i).chart.source) → B → V) (b : B) (p : B × V) : V := by
  classical
  exact if h : p ∈ (A.charts i).chart.target then
    let x := ⟨(A.charts i).chart.symm p, (A.charts i).chart.map_target h⟩
    field x (((A.charts i).baseJac x).symm b)
  else 0

def TangentUnitaryAtlas.globalRealVertical (i : ι) (b : B) : B × V → V :=
  chartComponent direct A i (fun x t => ((A.charts i).jac x (A.horizontal direct x.val t)).2) b

def TangentUnitaryAtlas.globalHolVertical (i : ι) (b : B) : B × V → V :=
  chartComponent direct A i (fun x t => (A.inChart10 direct i x t).1.2) b

theorem TangentUnitaryAtlas.real_germ (i : ι) (b : B) {p : B × V}
    (hp : p ∈ (A.charts i).chart.target) :
    A.globalRealVertical direct i b =ᶠ[𝓝 p]
      realHorizontalCoefficient K direct (fun s => spanValue (A.coeff i) s b) := by
  filter_upwards [(A.charts i).chart.open_target.mem_nhds hp] with q hq
  simp only [TangentUnitaryAtlas.globalRealVertical, chartComponent, dif_pos hq,
    A.horizontal_chart direct, ContinuousLinearEquiv.apply_symm_apply, (A.charts i).chart.right_inv hq]
  rfl

theorem TangentUnitaryAtlas.hol_germ (i : ι) (b : B) {p : B × V}
    (hp : p ∈ (A.charts i).chart.target) :
    A.globalHolVertical direct i b =ᶠ[𝓝 p]
      fun y => chernCoefficient direct (A.coeff i) y.1 b y.2 := by
  filter_upwards [(A.charts i).chart.open_target.mem_nhds hp] with q hq
  simp only [TangentUnitaryAtlas.globalHolVertical, chartComponent, dif_pos hq,
    A.inChart10_eq direct, ContinuousLinearEquiv.apply_symm_apply, (A.charts i).chart.right_inv hq]
  rfl

/-- The mixed bracket of the globally constructed (1,0) lift has zero
vertical (1,0) component against a vertical (0,1) tangent. -/
theorem TangentUnitaryAtlas.global_relative (i : ι) (b : B) {p : B × V}
    (hp : p ∈ (A.charts i).chart.target)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (smooth : DifferentiableAt ℝ (fun y : B × V =>
      chernCoefficient direct (A.coeff i) y.1 b y.2) p) (v : V) :
    MixedBracket.projected (A.globalHolVertical direct i b) b p (0,v) = 0 := by
  have hg := A.hol_germ direct i b hp
  have hs := smooth.congr_of_eventuallyEq hg
  rw [MixedBracket.projected_eq_dbar hs]
  have hz := chern_relative direct (A.coeff i) hol p b b v smooth
  rw [MixedBracket.projected_eq_dbar smooth] at hz
  unfold LocalDolbeault.dbar at *
  rw [hg.fderiv_eq]
  exact hz

/-- Vanishing of the Lie derivative along the actual global real lift in
every unitary chart of the fiberwise form. -/
theorem TangentUnitaryAtlas.global_preserves (i : ι) (b : B) {p : B × V}
    (hp : p ∈ (A.charts i).chart.target) (ω : V → V →L[ℝ] V →L[ℝ] ℝ)
    (smooth : DifferentiableAt ℝ (realHorizontalCoefficient K direct
      (fun s => spanValue (A.coeff i) s b)) p)
    (smoothω : ∀ v w, DifferentiableAt ℝ (fun z => ω z v w) p.2)
    (symmetry : ∀ (G : V → V), G ∈ K → ∀ z v w, UnitaryProduct.lieDerivative ω G z v w = 0)
    (v w : V) :
    UnitaryProduct.horizontalLieDerivative ω (A.globalRealVertical direct i b) b p v w = 0 := by
  have hg := A.real_germ direct i b hp
  have H : (fun y => (b,A.globalRealVertical direct i b y)) =ᶠ[𝓝 p]
      (fun y => (b,realHorizontalCoefficient K direct (fun s => spanValue (A.coeff i) s b) y)) := by
    filter_upwards [hg] with y hy using congrArg (Prod.mk b) hy
  have hz := chern_preserves_model_form K direct ω (fun s => spanValue (A.coeff i) s b)
    p b v w smooth smoothω symmetry
  unfold UnitaryProduct.horizontalLieDerivative VectorField.lieBracket at *
  dsimp only [] at *
  rw [H.fderiv_eq, hg.eq_of_nhds]
  exact hz

end NonlinearHodge.PaperGeometry.ChernConnection
