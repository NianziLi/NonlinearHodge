import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts
import NonlinearBKNMorphism.Geometry.Correspondence.WedgeAction
import NonlinearBKNMorphism.Analysis.Vanishing.ChartPrimitive

/-!
# Exterior derivative of the section comoment

The one-form on the base is the pullback of the comoment of K.
Its differential is computed at the centre of a preferred chart,
without compactness, a balanced metric, or a curvature equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner MeasureTheory

local instance alphaRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance alphaReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
open SmoothMorphism Transgression Filter

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E J : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (J x))
    (u : SmoothSection B V P.f)
    {m : FiberComoment B V P.f}
    (ρ : FiberAction c m)
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "V₀" => (fun s => verticalModel g (u.map s))
local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "δ₀" => (fun s r => BundleDirection.inModel (Presentation.direction (c (u.map s)) r) (verticalModel g (u.map s)))

/-- The comoment of K at x is minus twice the comoment of U. -/
def sectionAlpha (s : S) : B →L[ℝ] ℝ :=
  -(obs c (u.map s) + obs c (u.map s))

theorem sectionAlpha_value (s : S) (r : B) :
    sectionAlpha c u s r = (δ₀ s r).μ (δ₀ s r).kx := by
  rw [sectionAlpha, neg_apply, add_apply, obs_eq]
  change _ = (c (u.map s)).μ (-(((c (u.map s)).U r).val + ((c (u.map s)).U r).val))
  rw [map_neg,map_add]

private theorem alpha_inChart (s t : S) (ht : t ∈ (chartAt B s).source) :
    plotOne (sectionAlpha c u) (chartAt B s).symm (chartAt B s t) =
      inChart c (chartAt B s) (u.map t) := by
  apply ContinuousLinearMap.ext
  intro b
  simp only [plotOne, (chartAt B s).left_inv ht, sectionAlpha, inChart, kForm,
    ContinuousLinearMap.comp_apply, neg_apply, add_apply, u.right]

private theorem alpha_germ (s : S) :
    plotOne (sectionAlpha c u) (chartAt B s).symm =ᶠ[𝓝 (chartAt B s s)]
      inChart c (chartAt B s) ∘ u.map ∘ (chartAt B s).symm := by
  let e := chartAt B s
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source _ _))] with t ht
  have h := alpha_inChart c u s (e.symm t) (e.map_target ht)
  rw [e.right_inv ht] at h
  exact h

include ρ hs law in
theorem alpha_smooth (s : S) :
    ContDiffAt ℝ ∞ (plotOne (sectionAlpha c u) (chartAt B s).symm) (chartAt B s s) := by
  let e := chartAt B s
  have hx : P.f (u.map s) ∈ e.source := by rw [u.right]; exact mem_chart_source _ _
  have h := ρ.regular hs law s (u.map s) hx
  have he : inChart c e = -(baseObs c e s + baseObs c e s) := by
    funext x
    apply ContinuousLinearMap.ext
    intro b
    simp only [inChart, kForm, baseObs, anchor, Pi.neg_apply, Pi.add_apply,
      neg_apply, add_apply, ContinuousLinearMap.comp_apply, e, center_chart_derivative]
  have hv : ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] ℝ) ∞ (inChart c e) (u.map s) := by
    rw [he]
    exact (h.add h).neg
  have ha : ContMDiffAt IB 𝓘(ℝ,B →L[ℝ] ℝ) ∞ (inChart c e ∘ u.map) s :=
    hv.comp s (u.smooth s)
  have hi := e.left_inv (mem_chart_source _ s)
  have ht : ContMDiffAt IB 𝓘(ℝ,B →L[ℝ] ℝ) ∞ (inChart c e ∘ u.map) (e.symm (e s)) := by
    rw [hi]; exact ha
  have hc : ContMDiffAt IB IB ∞ e.symm (e s) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source _ s)))
  exact (ht.comp _ hc).contDiffAt.congr_of_eventuallyEq (alpha_germ c u s)

include ρ hs law in
theorem sectionAlpha_primitive : PrimitiveOf (sectionAlpha c u) (derivativeOne (sectionAlpha c u)) :=
  primitiveOf_center _ (alpha_smooth c u ρ hs law)

include ρ hs law in
theorem sectionAlpha_differential (s : S) (r b w : B) {z : L (u.map s)} {a : ℝ}
    (hh : HamiltonianJet ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      (u.map s) b (fiberHermitian P g (u.map s)) (V₀ s) (δ₀ s r) z a
        (fun y => inChart c (chartAt B s) y w)) :
    fderiv ℝ (plotOne (sectionAlpha c u) (chartAt B s).symm) (chartAt B s s) b w =
      Transgression.symp ((V₀ s).toEuclidean (realDerivative u H s b)) ((δ₀ s r).ev z) + a := by
  have ht : MDifferentiableAt IB IB (chartAt B s) s :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt
      ((chartAt B s).open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
  have he := graph_differential (h := fun _ => (0 : ℝ)) w ht
    (u.smooth.mdifferentiable (by decide) s)
    ((alpha_smooth c u ρ hs law s).differentiableAt (by simp))
    mdifferentiableAt_const hh.diff
    (by
      filter_upwards [(chartAt B s).open_source.mem_nhds (mem_chart_source _ _)] with y hy
      rw [alpha_inChart c u s y hy, zero_add]) b
  have hd : du u s b = (realDerivative u H s b).val +
      ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ)).lift (u.map s) b := by
    rw [shifted_unshift, realDerivative_apply, sub_add_cancel]
  have hj : mvfderiv IB (chartAt B s) s b = b := center_chart_derivative s b
  rw [hj] at he
  rw [he]
  change mvfderiv IB (fun _ : S => (0 : ℝ)) s b +
    mvfderiv IX (fun y => inChart c (chartAt B s) y w) (u.map s) (du u s b) = _
  rw [hd, map_add, hh.vertical, hh.parallel, mvfderiv_const]
  exact zero_add _

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B)

local notation "C₀" => sectionComponents P u A D θ θbar fr e₀

include ρ hs law par ind hA hD in
theorem sectionAlpha_exterior (s : S) (i : Fin n) :
    let r := fr s i
    Global.val (derivativeOne (sectionAlpha c u)) s ![r,Complex.I • r] =
      (δ₀ s r).dAlpha (C₀ s i).p (C₀ s i).q := by
  let r := fr s i
  have hx : P.f (u.map s) ∈ (chartAt B s).source := by rw [u.right]; exact mem_chart_source _ _
  have he (a : B) : Global.D B B (chartAt B s).symm (chartAt B s (P.f (u.map s))) a = a := by
    rw [u.right]
    have h := GeometricData.center_axis s a
    unfold axisCoord at h
    rw [center_chart_derivative] at h
    exact h
  obtain ⟨δ,tx,ty⟩ := (ρ.localParallel hs law par ind (u.map s)).tests hx
    contMDiffOn_chart contMDiffOn_chart_symm hs (V₀ s) r r (Complex.I • r) (he _) (he _)
  have hx' := sectionAlpha_differential c u ρ hs law s r r _ tx
  have hy' := sectionAlpha_differential c u ρ hs law s r (Complex.I • r) _ ty
  obtain ⟨h₀,h₁⟩ := SectionPotentials.velocities (g := g) (fr := fr) (θ := θ)
    (θbar := θbar) u A D hA hD s i
  dsimp only [r] at hx' hy'
  rw [h₀] at hx'
  rw [h₁] at hy'
  dsimp only
  rw [derivativeOne_apply _ s ((alpha_smooth c u ρ hs law s).differentiableAt (by simp))]
  refine (congrArg₂ (· - ·) hx' hy').trans ?_
  unfold Direction.dAlpha Direction.xDerivative Direction.yDerivative
    Transgression.symp Transgression.alongX Transgression.alongY
  abel

end NonlinearBKNMorphism.Graphs.Hamiltonian
