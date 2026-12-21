import NonlinearBKNMorphism.Geometry.Correspondence.BracketAxes
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAction

/-!
# Curvature in a local Lie action

The realization of the horizontal fields uses a chart centered at the
chosen fiber. Under a change of chart the two derivative terms of the
bracket are the corresponding entries of one Hessian. They cancel,
so agreement of the curvature action in the centered chart suffices
to identify the global comoment of curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

open VectorField Filter Coupling.Global
open scoped Topology

variable [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
private theorem change_axis_deriv {x : X} (T : S → B →L[ℝ] B)
    (ht : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) ∞ T (P.f x)) (a : B) (v : B × V) :
    mvfderiv 𝓘(ℝ,B × V) (fun y => T (P.f y) a) x v =
      mvfderiv 𝓘(ℝ,B) T (P.f x) (D (B × V) B P.f x v) a := by
  let L := ContinuousLinearMap.apply ℝ B a
  have h := ht.mdifferentiableAt (by simp)
  have k := (P.smooth x).mdifferentiableAt (by simp)
  have d := mfderiv_comp x (L.differentiableAt (x := T (P.f x))).mdifferentiableAt (h.comp x k)
  rw [mfderiv_eq_fderiv,L.fderiv,mfderiv_comp x h k] at d
  exact DFunLike.congr_fun d v

/-- Equality of the two curvature brackets on each point of the fiber.
The input axes in the second chart represent the same two vectors. -/
theorem curvature_axis_change (H : RealConnection B V P.f)
    (r : S) (x : X) (hx : P.f x ∈ (chartAt B r).source) (a b : B) :
    curvatureAxis H r a b x = curvatureAxis H (P.f x)
      (axisCoord (P.f x) (baseAxis r a (P.f x)))
      (axisCoord (P.f x) (baseAxis r b (P.f x))) x := by
  let _ := realBaseSmooth B S
  let s := P.f x
  let e := chartAt B s
  let f := chartAt B r
  have he : s ∈ e.source := mem_chart_source _ _
  have hf : s ∈ f.source := hx
  have ce : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e e.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e.symm e.target := contMDiffOn_chart_symm
  have cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f f.source := contMDiffOn_chart
  have fi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f.symm f.target := contMDiffOn_chart_symm
  let W (y : X) : B →ₗ[ℝ] TangentSpace 𝓘(ℝ,B × V) y :=
    (H.lift y).comp (anchor e s (P.f y)).toLinearMap
  let T := transition e f s
  let u (v : B) (y : X) := T (P.f y) v
  have ht : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) ∞ T s :=
    transition_smooth e f s he hf ce cf fi
  have hu (v : B) : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ (u v) x :=
    (ht.comp x (P.smooth x)).clm_apply contMDiffAt_const
  have hw (v : B) : ContMDiffAt 𝓘(ℝ,B × V)
      (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,W y v⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x :=
    horizontal_smooth (P := P) (K := H) (r := s) he (axisCoord s v)
  have germ (v : B) : horizontalAxis H r v =ᶠ[𝓝 x] (fun y => W y (u v y)) := by
    filter_upwards [(P.smooth x).continuousAt.eventually
      (transition_comp e f s he hf ce ci fi)] with y hy
    exact congrArg (H.lift y) (DFunLike.congr_fun hy.symm v)
  have dp (v : B) : D (B × V) B P.f x (W x (u v x)) = D B B f.symm (f s) v := by
    rw [← (germ v).eq_of_nhds]
    exact H.right _ _
  have symm : mvfderiv 𝓘(ℝ,B × V) (u b) x (W x (u a x)) =
      mvfderiv 𝓘(ℝ,B × V) (u a) x (W x (u b x)) := by
    have ha := change_axis_deriv (P := P) (x := x) T ht b (W x (u a x))
    have hb := change_axis_deriv (P := P) (x := x) T ht a (W x (u b x))
    rw [dp] at ha hb
    exact ha.trans ((transition_symm e f s he hf ce cf fi a b).trans hb.symm)
  have eq := ((germ a).mlieBracket_vectorField_eq (germ b)).trans
    (bracket_freeze W hw (hu a) (hu b) symm)
  have point (v : B) : u v x = baseAxis r v s :=
    DFunLike.congr_fun (transition_point e f s he hf ce ci fi) v
  rw [point,point] at eq
  exact eq

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))

/-- The real horizontal Lie algebra elements in a presentation. -/
def horizontalElement (x : X) (a : B) : L x := real (c x).A (c x).D a

/-- The action extends to horizontal brackets. Only these brackets
need belong to the comoment domain in addition to k. The comoment
is evaluated after restricting the represented field to the fiber. -/
structure CurvatureAction (m : FiberComoment B V P.f) extends FiberAction c m where
  horizontal_bracket : ∀ x a b y, P.f y = P.f x →
    field x ⁅horizontalElement c x a,horizontalElement c x b⁆ y =
      mlieBracket 𝓘(ℝ,B × V) (field x (horizontalElement c x a))
        (field x (horizontalElement c x b)) y
  curvature_member : ∀ x a b,
    FiberComoment.along P.f
      (field x ⁅horizontalElement c x a,horizontalElement c x b⁆) (P.f x) ∈ m.space (P.f x)
  curvature_value : ∀ x a b, (c x).comoment ⟨_,(c x).curvature a b⟩ =
    m.μ x ⟨_,curvature_member x a b⟩

namespace CurvatureAction
variable {c} {m : FiberComoment B V P.f} (ρ : CurvatureAction c m)

theorem along_curvature (r : S) (a b : B) (x : X) (hx : P.f x ∈ (chartAt B r).source) :
    FiberComoment.along P.f (ρ.field x
      ⁅horizontalElement c x (baseAxis r a (P.f x)),
        horizontalElement c x (baseAxis r b (P.f x))⁆) (P.f x) =
      FiberComoment.along P.f (curvatureAxis H r a b) (P.f x) := by
  funext y
  let u := baseAxis r a (P.f x)
  let v := baseAxis r b (P.f x)
  have br := ρ.horizontal_bracket x u v y.val y.property
  have hc := curvature_axis_change H r y.val (by rw [y.property]; exact hx) a b
  rw [y.property] at hc
  exact (br.trans ((ρ.horizontal x u _ y.property).mlieBracket_vectorField_eq
    (ρ.horizontal x v _ y.property))).trans hc.symm

include ρ in
/-- Identification of the curvature potential in every base chart. -/
theorem represents : m.Represents H (realPotential c) := by
  intro r a b x hx
  let u := baseAxis r a (P.f x)
  let v := baseAxis r b (P.f x)
  have eq := ρ.along_curvature r a b x hx
  have h : FiberComoment.along P.f (curvatureAxis H r a b) (P.f x) ∈ m.space (P.f x) := by
    rw [← eq]
    exact ρ.curvature_member x u v
  refine ⟨h,?_⟩
  rw [coefficients, eval_comp, FiberComoment.value_eq _ _ h]
  change (c x).μ ⁅real (c x).A (c x).D u,real (c x).A (c x).D v⁆ = _
  rw [(c x).mu_on _ ((c x).curvature u v),ρ.curvature_value x u v]
  exact congrArg (m.μ x) (Subtype.ext eq)

end CurvatureAction

end Hamiltonian
end NonlinearBKNMorphism.Graphs
