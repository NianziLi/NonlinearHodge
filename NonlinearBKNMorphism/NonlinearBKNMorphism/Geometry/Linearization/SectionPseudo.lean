import NonlinearBKNMorphism.Geometry.Linearization.FiberConnection

/-!
# The pseudo-curvatures on actual sections

Contract the given almost Higgs tensor with a moving coordinate vector
on the base. Its fiberwise bracket condition gives the vertical complex
derivative used in the pseudo-curvature identities. In the mixed identity
the Christoffel symbols can have arbitrary torsion.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local instance pseudoSectionBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

/-- The direct-image condition on contractions of the Higgs tensor.
The bracket here is the scalar bracket on the original bundle. -/
def RelativeField (θ : AlmostHiggsField P) : Prop :=
  ∀ (a : S → B) (x : X), SmoothBaseAt B V P.f (fun y => incl10 (a (P.f y))) x →
    P.FiberwiseHolomorphicAt (fun y => θ.field y (a (P.f y))) x

namespace ProductChart

variable (C : ProductChart P W)

/-- Transport a constant coordinate vector into the tangent spaces of the base. -/
def argument (b : B) (s : S) := baseD C.d.symm (C.d s) b

theorem argument_smooth (hx : x ∈ C.c.source) (b : B) :
    SmoothBaseAt B V P.f (fun y => incl10 (C.argument b (P.f y))) x := by
  have hs := (C.over x hx).1
  have h₁ : ContMDiffAt IX IB ∞
      (fun y => chartVector ℂ B (P.f x) (P.f y) (C.argument b (P.f y))) x := by
    apply smooth_base_input (e := C.d.symm) (d := C.d)
      (C.baseAt hs) (C.invBaseAt (C.d.map_source hs)) _ _ b
    · filter_upwards [C.d.open_source.mem_nhds hs] with y hy
      exact C.d.left_inv hy
    · filter_upwards [C.d.open_source.mem_nhds hs] with y hy
      exact (C.invBaseAt (C.d.map_source hy)).mdifferentiableAt (by simp)
  refine ⟨P.f x,mem_chart_source _ _,h₁,?_⟩
  change ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (_root_.chartAt B (P.f x)) (P.f y)
    (-(Complex.I • C.argument b (P.f y)))) x
  simp only [map_neg,map_smul]
  let I : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
  have di : ContMDiffAt IB IB ∞ I
      (chartVector ℂ B (P.f x) (P.f x) (C.argument b (P.f x))) :=
    contMDiffAt_iff_contDiffAt.mpr I.contDiff.contDiffAt
  exact (di.comp x h₁).neg

/-- A contraction on the total space and its vertical components. -/
def contracted (θ : AlmostHiggsField P) (b : B) (x : X) :=
  θ.field x (C.argument b (P.f x))

def higgsLocal (θ : AlmostHiggsField P) (b : B) :=
  C.components (C.contracted θ b)

theorem higgs_smooth (θ : AlmostHiggsField P) (hx : x ∈ C.c.source) (b : B) :
    ContDiffAt ℝ ∞ (C.higgsLocal θ b) (C.c x) :=
  C.components_smooth _ hx (θ.smooth _ _ (C.argument_smooth hx b))

theorem higgs_relative (hθ : RelativeField θ) (hx : x ∈ C.c.source) (b : B) :
    RelativeAt (C.higgsLocal θ b) (C.c x) := by
  have h := hθ (C.argument b) x (C.argument_smooth hx b)
  apply C.relative_of_bracket hx ((C.higgs_smooth θ hx b).differentiableAt (by simp)) _ h
  filter_upwards [C.c.open_source.mem_nhds hx] with y hy
  exact (C.components_frame (C.contracted θ b) hy).symm

theorem higgs_local_eq (θ : AlmostHiggsField P) {y : B × W} (hy : y ∈ C.c.target) (b : B) :
    C.higgsLocal θ b y =
      readCoord (fiberComponentD B V C.g (C.c.symm y))
        (θ.field (C.c.symm y) (baseD C.d.symm y.1 b)).val := by
  have e := (C.over _ (C.c.map_target hy)).2
  rw [C.c.right_inv hy] at e
  unfold higgsLocal components contracted argument
  rw [← e]

theorem restriction (θ : AlmostHiggsField P) (hs : s ∈ C.domain u) (b : B) :
    C.higgsLocal θ b (C.point u s) =
      C.frame (x := u.map s) hs (higgsRestriction P u θ s (C.argument b s)) := by
  rw [C.point_eq hs,higgsLocal,C.components_frame _ hs]
  unfold contracted
  rw [u.right]
  rfl

theorem dbar_read (D : QuotientDbar P) (hs : s ∈ C.domain u) (b : B) :
    C.frame (x := u.map s) hs (Sections.dbar P u D s (baseBar (C.argument b s))) =
      defect false (dbarCoefficient P D C.d.symm C.g C.c.symm b)
        (C.localGraph u) b (C.d s) := by
  let t := C.d s
  let a := C.argument b s
  let g := C.g
  let z := Classical.choose ((P.T01 (u.map s)).mkQ_surjective
    (dbarLift P D (u.map s) (baseBar a)))
  have hz : (P.T01 (u.map s)).mkQ z = dbarLift P D (u.map s) (baseBar a) :=
    Classical.choose_spec ((P.T01 (u.map s)).mkQ_surjective _)
  have h := C.adapted hs
  have hδ : readCoord (baseComponentD P u g s) (incl01 a) =
      delta false (C.localGraph u) t b := by
    unfold delta
    rw [graph_fderiv P u h,graph_fderiv P u h,h.complex,C.d.left_inv (C.in_base hs)]
    rfl
  have hc : dbarCoefficient P D C.d.symm g C.c.symm b (C.point u s) =
      readCoord (fiberComponentD B V g (u.map s)) z := by
    exact congrArg (fun x => readCoord (fiberComponentD B V g x)
      (Classical.choose ((P.T01 x).mkQ_surjective (dbarLift P D x (baseBar a))))) (C.point_inv hs)
  change readCoord (fiberComponentD B V g (u.map s)) _ =
    delta false (C.localGraph u) t b - dbarCoefficient P D C.d.symm g C.c.symm b (C.point u s)
  rw [← hδ,hc]
  exact dbar_local P u D g _ ((C.fiberAt hs).mdifferentiableAt (by simp)) (C.cr _ hs) a z hz

/-- Proposition 2.26. Only the Dolbeault splitting occurs. Neither
a (1,0) lift nor any symmetry of the fiber coefficients is used. -/
theorem mixed_section (D : QuotientDbar P) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (M : B × W → W →L[ℂ] W →L[ℂ] W) (a b : B) :
    let f := C.localGraph u
    let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm b
    let T := C.higgsLocal θ a
    let ξ := C.frame (x := u.map s) hs (Sections.dbar P u D s (baseBar (C.argument b s)))
    (-pullbackD false M Γ f b (fun t => T (t,f t)) (C.d s)) +
      linearHiggs M T f (C.d s) ξ = mixedPseudo Γ T (C.point u s) b := by
  have hr := C.higgs_relative hθ (x := u.map s) hs a
  rw [← C.point_eq hs] at hr
  dsimp only
  rw [C.dbar_read D hs b]
  exact pseudoCurvature11 ((C.graph_smooth hs).differentiableAt (by simp)) hr.real hr.fiber _ M b

end ProductChart
end NonlinearBKNMorphism.Linearization.Curved
