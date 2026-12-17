import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernGeometry
import ComplexFiberBundle.Geometry.ChernConnections.ChernSmoothFrame

/-! # Preservation of a specified global vertical two-form

The theorem `chern_in_unitary_frames` uses smooth product coordinates with a common
complex normed fiber coordinate space and a fixed real space of vector fields on that
space. Its overlap hypotheses specify the derivative of the actual change of chart
and the transformation of the given (0,1) operator. The finite smooth frame exhibits
its coefficients in the complexification of that real space. The form is supplied
on the vertical tangent kernel; its unitary-chart expression is an input.
Representing the paper's arbitrary model manifold Y and its global infinitesimal
automorphisms by such coordinate data requires a separate chart construction.
-/

noncomputable section
open Filter Complex
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.ChernConnection
open ComplexConnections VectorField

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0) {f : X → S}
    (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)

abbrev VerticalTangent (f : X → S) (x : X) :=
  LinearMap.ker (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x).toLinearMap

def TangentUnitaryAtlas.vertical (i : ι) (x : (A.charts i).chart.source) (v : V) :
    VerticalTangent (E := E) (B := B) f x.val := by
  refine ⟨((A.charts i).jac x).symm (0,v), ?_⟩
  apply ((A.charts i).baseJac x).injective
  change (A.charts i).baseJac x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x.val _) = (A.charts i).baseJac x 0
  rw [← (A.charts i).base_block A.differentiable, ContinuousLinearEquiv.apply_symm_apply, map_zero]

/-- A family of two-form coefficients on the actual vertical tangents. -/
abbrev VerticalForm (f : X → S) := (x : X) →
  VerticalTangent (E := E) (B := B) f x →ₗ[ℝ] VerticalTangent (E := E) (B := B) f x →ₗ[ℝ] ℝ

variable (Ω : VerticalForm (E := E) (B := B) f)
  (ω : V → V →L[ℝ] V →L[ℝ] ℝ)

def TangentUnitaryAtlas.formCoefficient (i : ι) (p : B × V) (v w : V) : ℝ := by
  classical
  exact if h : p ∈ (A.charts i).chart.target then
    let x := ⟨(A.charts i).chart.symm p,(A.charts i).chart.map_target h⟩
    Ω x.val (A.vertical direct i x v) (A.vertical direct i x w)
  else 0

/-- The coordinates of the specified global vertical form equal the pullback
of the model form from the fiber, as required in a unitary trivialization. -/
def TangentUnitaryAtlas.IsUnitaryFor : Prop :=
  ∀ i (x : (A.charts i).chart.source) v w,
    Ω x.val (A.vertical direct i x v) (A.vertical direct i x w) = ω ((A.charts i).chart x.val).2 v w

theorem TangentUnitaryAtlas.formCoefficient_eq (h : A.IsUnitaryFor direct Ω ω) (i : ι)
    {p : B × V} (hp : p ∈ (A.charts i).chart.target) (v w : V) :
    A.formCoefficient direct Ω i p v w = ω p.2 v w := by
  simp only [TangentUnitaryAtlas.formCoefficient, dif_pos hp]
  simpa only [(A.charts i).chart.right_inv hp] using
    h i ⟨(A.charts i).chart.symm p, (A.charts i).chart.map_target hp⟩ v w

/-- Lie derivative of the given vertical form, tested against constant
vertical chart fields, along the global real Chern lift. -/
def TangentUnitaryAtlas.relativeLie (i : ι) (b : B) (p : B × V) (v w : V) : ℝ :=
  let H : B × V → B × V := fun y => (b,A.globalRealVertical direct i b y)
  fderiv ℝ (fun y => A.formCoefficient direct Ω i y v w) p (H p) -
    A.formCoefficient direct Ω i p (lieBracket ℝ H (fun _ => (0,v)) p).2 w -
    A.formCoefficient direct Ω i p v (lieBracket ℝ H (fun _ => (0,w)) p).2

/-- The specific fiberwise form supplied to the theorem is preserved in
every unitary chart. All derivative and bracket terms use the global lift. -/
theorem TangentUnitaryAtlas.preserves_vertical_form (h : A.IsUnitaryFor direct Ω ω)
    (i : ι) (b : B) {p : B × V} (hp : p ∈ (A.charts i).chart.target)
    (smooth : DifferentiableAt ℝ (realHorizontalCoefficient K direct
      (fun s => spanValue (A.coeff i) s b)) p)
    (smoothω : ∀ v w, DifferentiableAt ℝ (fun z => ω z v w) p.2)
    (symmetry : ∀ (G : V → V), G ∈ K → ∀ z v w, UnitaryProduct.lieDerivative ω G z v w = 0)
    (v w : V) : A.relativeLie direct Ω i b p v w = 0 := by
  have eq : (fun y => A.formCoefficient direct Ω i y v w) =ᶠ[𝓝 p] fun y => ω y.2 v w := by
    filter_upwards [(A.charts i).chart.open_target.mem_nhds hp] with y hy
    exact A.formCoefficient_eq direct Ω ω h i hy v w
  unfold TangentUnitaryAtlas.relativeLie
  dsimp only []
  rw [eq.fderiv_eq, A.formCoefficient_eq direct Ω ω h i hp, A.formCoefficient_eq direct Ω ω h i hp]
  exact A.global_preserves direct i b hp ω smooth smoothω symmetry v w

/-- The global lift is smooth, is a right inverse to the tangent
projection, and is pure, relatively holomorphic and metric-preserving. -/
def TangentUnitaryAtlas.ChernLiftConditions : Prop :=
    A.ChartSmooth direct (A.horizontal direct) ∧
    (∀ x b, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x (A.horizontal direct x b) = b) ∧
    (∀ i (x : (A.charts i).chart.source) b,
      quotientProjection (LinearMap.fst ℂ B V) (conjugateVector (A.inChart10 direct i x b)) =
        (productDbar (A.coeff i) ((A.charts i).chart x.val)).val (toConj ((A.charts i).baseJac x b))) ∧
    (∀ i b (p : B × V), p ∈ (A.charts i).chart.target → ∀ v : V,
      MixedBracket.projected (A.globalHolVertical direct i b) b p (0,v) = 0) ∧
    (∀ i b (p : B × V), p ∈ (A.charts i).chart.target → ∀ v w : V,
      A.relativeLie direct Ω i b p v w = 0)

/-- The Chern construction in finite unitary frames: a smooth global splitting,
agreement with the prescribed quotient operator, relative holomorphicity, and
preservation of the supplied fiberwise form. -/
theorem TangentUnitaryAtlas.chern_in_unitary_frames
    (frames : ∀ i, SmoothFrameCoefficients direct (A.coeff i) (A.charts i).chart.target)
    (unitary : A.IsUnitaryFor direct Ω ω) (hol : ∀ a : K, Differentiable ℂ a.val)
    (formSmooth : ∀ z v w, DifferentiableAt ℝ (fun y => ω y v w) z)
    (symmetry : ∀ (G : V → V), G ∈ K → ∀ z v w, UnitaryProduct.lieDerivative ω G z v w = 0) :
    A.ChernLiftConditions direct Ω := by
  refine ⟨A.horizontal_chartSmooth direct (fun i => (frames i).smooth_real direct),
    A.horizontal_projects direct, A.global_purity direct, ?_, ?_⟩
  · intro i b p hp v
    apply A.global_relative direct i b hp hol _ v
    exact fixed_tangent_differentiable (A.charts i).chart.open_target
      ((frames i).smooth_hol direct) hp b
  · intro i b p hp v w
    apply A.preserves_vertical_form direct Ω ω unitary i b hp _ (formSmooth p.2) symmetry v w
    exact fixed_tangent_differentiable (A.charts i).chart.open_target
      ((frames i).smooth_real direct) hp b

end NonlinearHodge.PaperGeometry.ChernConnection
