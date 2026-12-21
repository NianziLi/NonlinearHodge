import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateIdentity

/-!
# Exterior derivative of the total-space comoment form

The antisymmetrized derivative is computed on the total space, with
no section or source chart assumptions. The two second derivatives
of the projection agree by symmetry and cancel.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance ambExtBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance ambExtBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance ambExtBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance ambExtMeasV : MeasurableSpace V := borel V
local instance ambExtMeasY : MeasurableSpace Y := borel Y
local instance ambExtBorelV : BorelSpace V := ⟨rfl⟩
local instance ambExtBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open SmoothMorphism Transgression Filter

private theorem pull_skew {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {h : E → B →L[ℝ] ℝ} {π : E → B} {x : E}
    (hh : ContDiffAt ℝ 1 h x) (hp : ContDiffAt ℝ 2 π x) (v w : E) :
    fderiv ℝ (fun y => (h y).comp (fderiv ℝ π y)) x v w -
      fderiv ℝ (fun y => (h y).comp (fderiv ℝ π y)) x w v =
    fderiv ℝ h x v (fderiv ℝ π x w) - fderiv ℝ h x w (fderiv ℝ π x v) := by
  have ht := (hh.differentiableAt one_ne_zero).hasFDerivAt.clm_comp
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [ht.fderiv]
  simp [(hp.isSymmSndFDerivAt (by simp)).eq v w]

namespace GeneratorAction
variable (a : GeneratorAction g H θ θbar m)
    (hl : RelativeLaw g m) (hp : m.Parallel H)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "c₀" => a.presentation

omit [T2Space S] [SecondCountableTopology S] in
theorem chart_inverse_id (s : S) (b : B) :
    Global.D B B (chartAt B s).symm (chartAt B s s) b = b := by
  have h := GeometricData.center_axis s b
  unfold axisCoord at h
  rw [center_chart_derivative] at h
  exact h

private theorem chart_alpha (x : X) :
    let e := chartAt B (P.f x)
    let p := (chartAt (B × V) x).symm
    let t := e ∘ P.f ∘ p
    plotOne (totalAlpha c₀) p =ᶠ[𝓝 (chartAt (B × V) x x)]
      (fun z => (inChart c₀ e (p z)).comp (fderiv ℝ t z)) := by
  let e := chartAt B (P.f x)
  let p := (chartAt (B × V) x).symm
  let y := chartAt (B × V) x x
  let t := e ∘ P.f ∘ p
  have hy : y ∈ (chartAt (B × V) x).target := (chartAt (B × V) x).map_source (mem_chart_source _ _)
  have h₁ : p y = x := (chartAt (B × V) x).left_inv (mem_chart_source _ _)
  have hv : ContMDiffAt IX IX ∞ p y := (contMDiffOn_chart_symm (x := x)).contMDiffAt
    ((chartAt (B × V) x).open_target.mem_nhds hy)
  have hq : ContMDiffAt IX IB ∞ (P.f ∘ p) y := (P.smooth _).comp y hv
  have he : P.f (p y) ∈ e.source := by rw [h₁]; exact mem_chart_source _ _
  filter_upwards [hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he),
    (chartAt (B × V) x).open_target.mem_nhds hy] with z hz hzy
  have hz' : P.f (p z) ∈ e.source := hz
  have hp' : MDifferentiableAt IX IX p z :=
    ((contMDiffOn_chart_symm (x := x) (n := ∞)).contMDiffAt
      ((chartAt (B × V) x).open_target.mem_nhds hzy)).mdifferentiableAt (by simp)
  have hq' := (P.smooth (p z)).mdifferentiableAt (by simp)
  have hte := (((contMDiffOn_chart (x := P.f x) (I := IB) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds hz')).mdifferentiableAt (by simp))
  have hd : fderiv ℝ t z = (Global.D B B e (P.f (p z))).comp
      ((Global.D (B × V) B P.f (p z)).comp (Global.D (B × V) (B × V) p z)) := by
    have hh := mfderiv_comp z hte (hq'.comp z hp')
    rw [mfderiv_eq_fderiv,mfderiv_comp z hq' hp'] at hh
    exact hh
  apply ContinuousLinearMap.ext
  intro v
  change plotOne (totalAlpha c₀) p z v = inChart c₀ e (p z) (fderiv ℝ t z v)
  simp only [plotOne,totalAlpha,inChart,kForm,hd,ContinuousLinearMap.comp_apply,
    neg_apply,add_apply]
  have heq := anchor_at e _ hz' contMDiffOn_chart contMDiffOn_chart_symm
  exact congrArg (fun b => -(obs c₀ (p z) b + obs c₀ (p z) b))
    (DFunLike.congr_fun heq.symm _)

include hl hp in
theorem exterior (x : X) (v w : B × V) :
    let k := inChart c₀ (chartAt B (P.f x))
    Global.val (derivativeOne (totalAlpha c₀)) x ![v,w] =
      mvfderiv IX (fun z => k z (Global.D (B × V) B P.f x w)) x v -
      mvfderiv IX (fun z => k z (Global.D (B × V) B P.f x v)) x w := by
  let e := chartAt B (P.f x)
  let c := chartAt (B × V) x
  let p := c.symm
  let y := c x
  let t := e ∘ P.f ∘ p
  let A := inChart c₀ e
  have hy : y ∈ c.target := c.map_source (mem_chart_source _ _)
  have h₁ : p y = x := c.left_inv (mem_chart_source _ _)
  have hv : ContMDiffAt IX IX ∞ p y := (contMDiffOn_chart_symm (x := x)).contMDiffAt
    (c.open_target.mem_nhds hy)
  have hq : ContMDiffAt IX IB ∞ (P.f ∘ p) y := (P.smooth _).comp y hv
  have he : P.f (p y) ∈ e.source := by rw [h₁]; exact mem_chart_source _ _
  have ht : ContDiffAt ℝ ∞ t y :=
    (((contMDiffOn_chart (x := P.f x) (I := IB) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds he)).comp y hq).contDiffAt
  have par := a.action.localParallel a.conjugate (hl.canonical H) hp (connectionTwo_induces g H)
  have hu : ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] ℝ) 1 A x :=
    (inChart_regular (f := e) contMDiffOn_chart contMDiffOn_chart_symm par).contMDiffAt
      ((P.smooth x).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source _ _)))
  have hu' : ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] ℝ) 1 A (p y) := by rw [h₁]; exact hu
  have hk : ContDiffAt ℝ 1 (A ∘ p) y :=
    (hu'.comp y (hv.of_le (by simp))).contDiffAt
  have hy' (b : B × V) : Global.D (B × V) (B × V) p y b = b := by
    have h := anchor_at c _ (mem_chart_source _ _) contMDiffOn_chart contMDiffOn_chart_symm
    have d := DFunLike.congr_fun h b
    rw [anchor,ContinuousLinearMap.comp_apply,center_chart_derivative] at d
    exact d
  have dt (b : B × V) : fderiv ℝ t y b = Global.D (B × V) B P.f x b := by
    have he' := (((contMDiffOn_chart (x := P.f x) (I := IB) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds he)).mdifferentiableAt (by simp))
    have h := mfderiv_comp y he' (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,mfderiv_comp y ((P.smooth _).mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))] at h
    refine (DFunLike.congr_fun h b).trans ?_
    change Global.D B B e (P.f (p y)) (Global.D (B × V) B P.f (p y)
      (Global.D (B × V) (B × V) p y b)) = _
    rw [hy',h₁,center_chart_derivative]
  have da (u : B × V) (b : B) : fderiv ℝ (A ∘ p) y u b = mvfderiv IX (fun z => A z b) x u := by
    have d := graph_differential (h := fun _ => (0 : ℝ)) (c := c) (f := id)
      (k := fun z => A z b) b ((mdifferentiable_chart x).mdifferentiableAt (mem_chart_source _ _))
      mdifferentiableAt_id (hk.differentiableAt one_ne_zero) mdifferentiableAt_const
      ((hu.mdifferentiableAt one_ne_zero).clm_apply mdifferentiableAt_const)
      (by filter_upwards [c.open_source.mem_nhds (mem_chart_source _ x)] with z hz
          simp only [Function.comp_apply,show p (c z) = z from c.left_inv hz,id_eq,zero_add]) u
    rw [show mvfderiv IX c x u = u from center_chart_derivative _ _,mvfderiv_const,
      mfderiv_id] at d
    exact d.trans (zero_add _)
  have germ : plotOne (totalAlpha c₀) p =ᶠ[𝓝 y]
      fun z => ((A ∘ p) z).comp (fderiv ℝ t z) := a.chart_alpha x
  have reg := hk.clm_comp (ht.fderiv_right (m := 1) (by simp))
  rw [derivativeOne_apply _ x ((reg.differentiableAt one_ne_zero).congr_of_eventuallyEq germ),
    germ.fderiv_eq,pull_skew hk (ht.of_le (by simp)),dt,dt,da,da]

end GeneratorAction
end NonlinearBKNMorphism.Graphs.Hamiltonian
