import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveAction

/-!
# Smoothness of the projectivized endomorphism and its adjoint

The local test evaluates a vector Higgs form on a moving base germ.
Unitary frame changes give the same covariance for its adjoint.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance projectiveFieldBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveFieldRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
open Graphs.ComplexCoordinates Graphs
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open private Graphs.base_chart_inverse from NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift
open private chart_identity from NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVertical

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "IX" => 𝓘(ℝ,X₀)
local notation "IB" => 𝓘(ℝ,B)
local notation "IE" => 𝓘(ℝ,E)
local notation "Mat" => E →L[ℂ] E
set_option maxHeartbeats 1200000

omit [T2Space S] [SecondCountableTopology S]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem adjoint_gauge (T : Higgs D.frames) {i j : ι} {s : S}
    (hi : s ∈ D.frames.baseSet i) (hj : s ∈ D.frames.baseSet j) (b : B) :
    (T.form j s b).adjoint.comp (D.frames.coordChange i j s) =
      (D.frames.coordChange i j s).comp (T.form i s b).adjoint := by
  let U := D.unitary.rotation i j s
  have e (v : E) : U v = D.frames.coordChange i j s v := D.unitary.rotation_apply hi hj v
  have eq (v : E) : T.form j s b (U v) = U (T.form i s b v) := by
    rw [e,e]
    exact DFunLike.congr_fun (T.gauge i j s hi hj b) v
  ext v
  change (T.form j s b).adjoint (D.frames.coordChange i j s v) =
    D.frames.coordChange i j s ((T.form i s b).adjoint v)
  rw [← e,← e]
  apply ext_inner_right ℂ
  intro w
  obtain ⟨z,rfl⟩ := U.surjective w
  rw [ContinuousLinearMap.adjoint_inner_left,eq,U.inner_map_map,U.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

private def realAdjoint : Mat →L[ℝ] Mat where
  toFun M := M.adjoint
  map_add' M N := map_add _ _ _
  map_smul' r M := by
    change (r • M).adjoint = r • M.adjoint
    rw [← Complex.coe_smul,← Complex.coe_smul,map_smulₛₗ]
    simp
  cont := ContinuousLinearMap.adjoint.continuous

private theorem base_change {a : D.Space → B} {x : D.Space}
    {s : S} (hs : D.proj x ∈ (chartAt B s).source)
    (ha : ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B s) (D.proj y) (a y)) x) :
    ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B (D.proj x)) (D.proj y) (a y)) x := by
  let c := chartAt B s
  let d := chartAt B (D.proj x)
  have hd := mem_chart_source B (D.proj x)
  have hc : ContMDiffAt IX IB ∞ (c ∘ D.proj) x :=
    ((contMDiffOn_chart (x := s) (I := IB) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hs)).comp x (D.smooth_proj x)
  have h₁ : ContMDiffAt IB IB ∞ c.symm (c (D.proj x)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  have h₂ : ContMDiffAt IB IB ∞ d (c.symm (c (D.proj x))) := by
    rw [c.left_inv hs]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
  have h₃ := contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)
  have hj := (h₃.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x hc
  apply (hj.clm_apply ha).congr_of_eventuallyEq
  have h := (D.smooth_proj x).continuousAt
  filter_upwards [h.eventually (c.open_source.eventually_mem hs),
    h.eventually (d.open_source.eventually_mem hd)] with y hy hz
  have hh : MDifferentiableAt IB IB c.symm (c (D.proj y)) :=
    ((contMDiffOn_chart_symm (x := s) (I := IB) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt IB IB d (D.proj y) :=
    (mdifferentiable_chart (D.proj x)).mdifferentiableAt hz
  have hk' : MDifferentiableAt IB IB d (c.symm (c (D.proj y))) := by rw [c.left_inv hy]; exact hk
  change inChartD ℂ d (D.proj y) (a y) =
    fderiv ℝ (d ∘ c.symm) (c (D.proj y)) (inChartD ℂ c (D.proj y) (a y))
  have hEq := (Graphs.base_chart_inverse s (D.proj y) hy).1 (a y)
  rw [← realD_model,realD_comp _ hk' hh,ContinuousLinearMap.comp_apply,c.left_inv hy,
    hEq]
  exact Linearization.Curved.base_deriv_real
    ((mdifferentiable_chart (I := 𝓘(ℂ,B)) (D.proj x)).mdifferentiableAt hz) hk _

theorem matrix_smooth (T : Higgs D.frames) {a : D.Space → B} {x : D.Space}
    {s : S} (hs : D.proj x ∈ (chartAt B s).source)
    (ha : ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B s) (D.proj y) (a y)) x) :
    ContMDiffAt IX 𝓘(ℝ,Mat) ∞ (fun y => T.form (D.frameIndex x) (D.proj y) (a y)) x := by
  let d := chartAt B (D.proj x)
  have hd := mem_chart_source B (D.proj x)
  have hc : ContMDiffAt IX IB ∞ (d ∘ D.proj) x :=
    ((contMDiffOn_chart (x := D.proj x) (I := IB) (n := ∞)).contMDiffAt
      (d.open_source.mem_nhds hd)).comp x (D.smooth_proj x)
  have h := (T.smooth (D.frameIndex x) (D.proj x) (D.frames.mem_baseSet_at _)).contMDiffAt.comp x hc
  apply (h.clm_apply (D.base_change (a := a) hs ha)).congr_of_eventuallyEq
  filter_upwards [(D.smooth_proj x).continuousAt.eventually (d.open_source.eventually_mem hd)]
    with y hy
  unfold inBase
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [d.left_inv hy]
  have hi : MDifferentiableAt IB IB d.symm (d (D.proj y)) :=
    ((contMDiffOn_chart_symm (x := D.proj x) (I := IB) (n := ∞)).contMDiffAt
      (d.open_target.mem_nhds (d.map_source hy))).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt IB IB (chartAt B (D.proj y)) (d.symm (d (D.proj y))) := by
    rw [d.left_inv hy]
    exact (mdifferentiable_chart _).mdifferentiableAt (mem_chart_source _ _)
  have hEq := (Graphs.base_chart_inverse (D.proj x) (D.proj y) hy).1 (a y)
  rw [← realD_model,realD_comp _ hj hi,ContinuousLinearMap.comp_apply,d.left_inv hy,
    chart_identity,hEq]

private theorem coord_action_smooth {N : D.Space → Mat} {x : D.Space}
    (hn : ContMDiffAt IX 𝓘(ℝ,Mat) ∞ N x) :
    ContMDiffAt IX 𝓘(ℝ,W₀) ∞ (fun y => D.actionValue x y (N y)) x := by
  let G := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hw := D.frame_smooth (a := x) (x := x) (mem_chart_source X₀ x)
  have hg := (G.contDiff.contDiffAt.contMDiffAt.comp x hn).clm_apply hw
  have h := (ratio_smooth (D.preferred x) _ (D.frame_index x)).restrict_scalars ℝ
  have hd := (h.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x hw
  exact hd.clm_apply hg

theorem action_smooth {A N : D.Space → Mat} {x : D.Space}
    (hn : ContMDiffAt IX 𝓘(ℝ,Mat) ∞ N x)
    (h : ∀ y ∈ D.inFrame x,
      (N y).comp (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)) =
       (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)).comp (A y)) :
    SmoothTangentAt B W₀ (fun y => (0,D.actionValue y y (A y))) x := by
  unfold SmoothTangentAt
  apply (contMDiffAt_const.prodMk_space (D.coord_action_smooth hn)).congr_of_eventuallyEq
  filter_upwards [(chartAt X₀ x).open_source.eventually_mem (mem_chart_source X₀ x)] with y hy
  exact D.action_change hy (A y) (N y) (h y hy)

theorem higgs_real_smooth (T : Higgs D.frames) {a : D.Space → B} {x : D.Space}
    {s : S} (hs : D.proj x ∈ (chartAt B s).source)
    (ha : ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B s) (D.proj y) (a y)) x) :
    SmoothTangentAt B W₀ (fun y => (0,D.actionValue y y (T.action (D.proj y) (a y)))) x ∧
    SmoothTangentAt B W₀ (fun y => (0,D.actionValue y y (T.action (D.proj y) (a y)).adjoint)) x := by
  have h := D.matrix_smooth T hs ha
  refine ⟨D.action_smooth h ?_,
    D.action_smooth ((realAdjoint (E := E)).contDiff.contDiffAt.contMDiffAt.comp x h) ?_⟩
  · exact fun y hy => T.gauge _ _ _ (D.frames.mem_baseSet_at _) (D.frame_mem hy) _
  · exact fun y hy => D.adjoint_gauge T (D.frames.mem_baseSet_at _) (D.frame_mem hy) _

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
