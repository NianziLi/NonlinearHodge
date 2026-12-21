import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal
import NonlinearBKNMorphism.Geometry.Correspondence.ComponentAction

/-!
# The Definition 5.20 action in the matrix exponential atlas

The holomorphic parameter test on the matrix embedding implies joint
manifold holomorphy. In particular it supplies all the action charts
used by the associated principal bundle calculus.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open Set Filter
open scoped Manifold Topology ContDiff

universe u

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

/-- The action of the original matrix subgroup, with its exponential atlas. -/
@[instance_reducible] def matrixAction : MulAction L.G.MatrixCarrier L.Y.carrier where
  smul x y := L.act x y
  one_smul y := by
    change evalAut _ (L.action 1) y = _
    rw [map_one]
    rfl
  mul_smul x y z := by
    change evalAut _ (L.action ((show L.G.Points from x) * (show L.G.Points from y))) z = _
    rw [map_mul]
    rfl

local notation "I" => 𝓘(ℂ,L.G.Lie)
local notation "J" => 𝓘(ℂ,L.Y.model)
local notation "T" => 𝓘(ℂ,L.G.Lie × L.Y.model)
local notation "P" => (ModelWithCorners.prod I J)

theorem matrix_action_holomorphic :
    MDifferentiable P J (fun p : L.G.MatrixCarrier × L.Y.carrier => L.act p.1 p.2) := by
  rintro ⟨x,y⟩
  let e := L.G.matrixChart x
  let j := chartAt L.Y.model y
  let U := (Set.univ : Set L.G.Lie) ×ˢ j.target
  let p := fun z : L.G.Lie × L.Y.model => (show L.G.Points from e.symm z.1)
  let u := fun z : L.G.Lie × L.Y.model => j.symm z.2
  let q := fun a : L.G.MatrixCarrier × L.Y.carrier => (e a.1,j a.2)
  have ho : IsOpen U := isOpen_univ.prod j.open_target
  have hp : DifferentiableOn ℂ (L.G.coord ∘ p) U :=
    ((L.G.embed_chart_back x).comp differentiable_fst).differentiableOn
  have hu : MDifferentiableOn T J u U := by
    intro z hz
    have hd : MDifferentiableAt J J j.symm z.2 :=
      (mdifferentiable_chart y).mdifferentiableAt_symm hz.2
    exact (hd.comp z (ContinuousLinearMap.snd ℂ L.G.Lie L.Y.model).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  have hx : x ∈ e.source := L.G.matrixChart_mem _
  have hy : y ∈ j.source := mem_chart_source _ _
  have hq : MDifferentiableAt P T q (x,y) := by
    have hf : MDifferentiableAt I I e x := (mdifferentiable_chart x).mdifferentiableAt hx
    have hg : MDifferentiableAt J J j y := (mdifferentiable_chart y).mdifferentiableAt hy
    exact (hf.comp (x,y) mdifferentiableAt_fst).prodMk_space (hg.comp (x,y) mdifferentiableAt_snd)
  have hs : q (x,y) ∈ U := ⟨mem_univ _,j.map_source hy⟩
  have h := (L.act_on_parameters ho hp hu).mdifferentiableAt (ho.mem_nhds hs)
  refine (h.comp (x,y) hq).congr_of_eventuallyEq ?_
  filter_upwards [(e.open_source.prod j.open_source).mem_nhds
    (show (x,y) ∈ e.source ×ˢ j.source from ⟨hx,hy⟩)] with a ha
  change L.act a.1 a.2 = L.act (show L.G.Points from e.symm (e a.1)) (j.symm (j a.2))
  exact congrArg₂ (fun g : L.G.MatrixCarrier => L.act g) (e.left_inv ha.1).symm
    (j.left_inv ha.2).symm

section Application

open NonlinearBKNMorphism.ClassicalBundles.Principal

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B)

local instance action_on_fiber : MulAction X.G.manifold.carrier X.Y.carrier := X.matrixAction

theorem actionCharts : ActionCharts X.G.manifold X.Y :=
  actionCharts_of_joint (G := X.G.manifold) (Y := X.Y) X.matrix_action_holomorphic

theorem algebra_bracket (a b : X.G.manifold.model) :
    algebraBracket (multiplicationChart X.G.manifold) a b =
      ClassicalBundles.Principal.bracket (ofGroup X.G.lieCharts X.G.radial) a b := by
  let c := ofGroup X.G.lieCharts X.G.radial
  change -(fderiv ℂ (horizontal c b) 0 (horizontal c a 0) -
    fderiv ℂ (horizontal c a) 0 (horizontal c b 0)) = ClassicalBundles.Principal.bracket c a b
  rw [horizontal_eq,horizontal_eq,(invariant_smooth c b).hasFDerivAt.neg.fderiv,
    (invariant_smooth c a).hasFDerivAt.neg.fderiv]
  simp only [Pi.neg_apply,neg_apply,map_neg,neg_neg,invariant_origin,neg_sub]
  exact alternated_linearization c a b

theorem matrix_field_bracket
    [NormedSpace ℝ X.G.manifold.model] [IsScalarTower ℝ ℂ X.G.manifold.model]
    [NormedSpace ℝ X.Y.model] [IsScalarTower ℝ ℂ X.Y.model]
    (j : Patch X.Y) (z : X.Y.model) (hz : z ∈ j.window) (a b : X.G.manifold.model) :
    fieldBracket (fun w => tau (actionChart X.G.manifold X.Y j) w a)
      (fun w => tau (actionChart X.G.manifold X.Y j) w b) z =
      tau (actionChart X.G.manifold X.Y j) z (ClassicalBundles.Principal.bracket (ofGroup X.G.lieCharts X.G.radial) a b) := by
  rw [chart_bracket X.G.lieCharts X.actionCharts j z hz,X.algebra_bracket]

/-- Both lifts of any principal connection with this action satisfy
the relative holomorphy conditions of Lemma 2.30. -/
theorem induced_lifts {S : ComplexManifold.{0}} {Z V : Type}
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ X.G.manifold.model] [IsScalarTower ℝ ℂ X.G.manifold.model]
    [NormedSpace ℝ X.Y.model] [IsScalarTower ℝ ℂ X.Y.model]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Z] [ChartedSpace V Z]
    (D : Principal S X.G.manifold Z V) (A : PrincipalConnection D) :
    RelativelyHolomorphic D X.Y (induced10 D X.Y A) ∧
      MixedRelativelyHolomorphic D X.Y (induced01 D X.Y A) :=
  lemma230 D X.Y X.matrix_action_holomorphic A

end Application

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
