import NonlinearBKNMorphism.Examples.Morphisms.NoncompactBundles
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactComoment
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactDisk
import NonlinearBKNMorphism.Geometry.Correspondence.BundleMetrics
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# The two Higgs fields of the noncompact example

We regard the vertical Euler coefficient as a section of the actual
(1,0) relative tangent space. Its conjugate is represented on the
antiholomorphic base tangent. Their real generator is a rotation.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff ComplexConjugate NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X" => Source q h₀ h₁
local notation "P" => sourceBundle q h₀ h₁
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)
local notation "π₀" => projection q h₀ h₁

def verticalAt (x : X) (z : ℂ) : verticalSpace ℂ ℂ (P).f x :=
  ⟨(0,z),projection_derivative q h₀ h₁ ℝ x _⟩

theorem vertical_eq_at (x : X) (v : verticalSpace ℂ ℂ (P).f x) :
    verticalAt q h₀ h₁ x (show ℂ × ℂ from v.val).2 = v := by
  apply Subtype.ext
  let w : ℂ × ℂ := v.val
  have e : w.1 = 0 := (projection_derivative q h₀ h₁ ℝ x w).symm.trans v.property
  exact Prod.ext e.symm rfl

/-- The preferred local vertical coordinate on the relative tangent. -/
def verticalFrame (x : X) : (P).T10 x ≃ₗ[ℂ] ℂ where
  toFun v := (show ℂ × ℂ from vr v.val).2
  invFun z := graph10 P x (verticalAt q h₀ h₁ x z)
  left_inv v := by
    change graph10 P x (verticalAt q h₀ h₁ x (show ℂ × ℂ from (realVertical P x v).val).2) = v
    rw [vertical_eq_at, realVertical_eq, Bochner.graph10_representative]
  right_inv z := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    change (show ℂ × ℂ from vr (c • v.val)).2 = c * (show ℂ × ℂ from vr v.val).2
    obtain ⟨w,hw⟩ := v.property
    have e := vr_smul c v.val
    rw [hw] at e
    rw [hw]
    refine (congrArg (fun z : RealT ℂ ℂ x => (show ℂ × ℂ from z).2) e).trans ?_
    let z : ℂ × ℂ := w.val
    change (c.re • z - c.im • (-(I • z))).2 = c * z.2
    simp [real_smul]
    apply Complex.ext <;> simp
    ring


private theorem base_in_eq {s y : Torus} (hy : y ∈ (chartAt ℂ s).source) (b : ℂ) :
    inChartD ℂ (chartAt ℂ s) y b = b := by
  let c := chartAt ℂ y
  have hc := (contMDiffOn_chart (I := C₁) (x := s) (n := ∞)).contMDiffAt
    ((chartAt ℂ s).open_source.mem_nhds hy)
  have hs : πT (c y) ∈ (sheet (center s)).source := by
    rw [show πT (c y) = y from sheet_right (center y) (center_mem y)]
    exact hy
  obtain ⟨m,n,he⟩ := sheet_change _ _ hs
  change (mfderiv C₁ C₁ (chartAt ℂ s) y b : ℂ) = b
  unfold mfderiv
  rw [ite_eq_left (hc.mdifferentiableAt (by simp))]
  change fderivWithin ℂ (fun w => sheet (center s) (c.symm w)) (Set.range (id : ℂ → ℂ))
    (c y) b = _
  rw [show ⇑c.symm = πT from sheet_symm _, Set.range_id, fderivWithin_univ,he.fderiv_eq]
  exact DFunLike.congr_fun (((hasFDerivAt_id (𝕜 := ℂ) (c y)).add_const
    ((m : ℂ) + n * I)).fderiv) b

private theorem test_base (a : X → ℂ) (x : X)
    (ha : SmoothBaseAt ℂ ℂ (P).f (fun y => incl10 (a y)) x) : ContMDiffAt R₂ R₁ ∞ a x := by
  obtain ⟨s,hs,hr,_⟩ := ha
  apply hr.congr_of_eventuallyEq
  filter_upwards [(projection_continuous q h₀ h₁).continuousAt.eventually
    ((chartAt ℂ s).open_source.eventually_mem hs)] with y hy
  exact (base_in_eq hy (a y)).symm

private theorem test_vertical (a : X → ℂ) (x : X) (ha : ContMDiffAt R₂ R₁ ∞ a x) :
    SmoothTangentAt ℂ ℂ (fun y => higgs q h₀ h₁ y (a y)) x := by
  let c := chartAt (ℂ × ℂ) x
  have h : ContMDiffAt R₂ R₂ ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have k : ContMDiffAt R₂ R₂ ∞ (fun y : X => ((0 : ℂ), Metric.T q (a y) (c y))) x := by
    have ht : ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => ((0 : ℂ), Metric.T q p.1 p.2)) := by
      unfold Metric.T HarmonicMetric.RankOne.coeff
      fun_prop
    have he := (ht.contMDiff.contMDiffAt (x := (a x, c x))).comp x (ha.prodMk_space h)
    exact he
  apply k.congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem (mem_chart_source _ _)] with y hy
  exact higgs_chart q h₀ h₁ (center (π₀ x)) y hy (a y)

def verticalHiggs (x : X) : ℂ →ₗ[ℂ] (P).T10 x :=
  (verticalFrame q h₀ h₁ x).symm.toLinearMap.comp ((Metric.T_linear q (chartAt (ℂ × ℂ) x x)).mk' _)

theorem verticalHiggs_value (x : X) (b : ℂ) :
    realVertical P x (verticalHiggs q h₀ h₁ x b) = (sourceTensor q h₀ h₁).theta x b := by
  apply Subtype.ext
  rfl

def sourceAlmostHiggs : AlmostHiggsField P where
  field := verticalHiggs q h₀ h₁
  smooth a x ha := by
    have hb := test_base q h₀ h₁ a x ha
    refine ⟨test_vertical q h₀ h₁ a x hb,?_⟩
    have hk : ContMDiffAt R₂ R₁ ∞ (fun y : X => -(I * a y)) x :=
      (show ContDiff ℝ ∞ (fun z : ℂ => -(I * z)) by fun_prop).contMDiff.contMDiffAt.comp x hb
    have he : (fun y : X => vi (verticalHiggs q h₀ h₁ y (a y)).val) =
        (fun y => (higgs q h₀ h₁ y (-(I * a y)) : RealT ℂ ℂ y)) := by
      funext y
      let p := chartAt (ℂ × ℂ) y y
      change -(I • ((0 : ℂ),Metric.T q (a y) p)) = ((0 : ℂ),Metric.T q (-(I * a y)) p)
      apply Prod.ext
      · simp
      · simp [Metric.T,HarmonicMetric.RankOne.coeff]
        ring
    rw [he]
    exact test_vertical q h₀ h₁ (fun y => -(I * a y)) x hk

private def antiScalar : antiSpace ℂ →ₗ[ℂ] ℂ where
  toFun a := conj (vr a.val)
  map_add' a b := map_add (starRingEnd ℂ) (vr a.val) (vr b.val)
  map_smul' c a := by
    obtain ⟨b,rfl⟩ := baseBar_surjective a
    have he : c • baseBar b = baseBar (conj c • b) := by
      rw [map_smulₛₗ,starRingEnd_self_apply]
    rw [he]
    change conj (conj c * b) = c * conj b
    simp

def sourceThetaBar (x : X) : antiSpace ℂ →ₗ[ℂ] (P).T10 x :=
  (verticalHiggs q h₀ h₁ x).comp antiScalar

theorem sourceThetaBar_value (x : X) (b : ℂ) :
    (realVertical P x (sourceThetaBar q h₀ h₁ x (baseBar b))).val =
      ((0 : ℂ),Metric.U q b (chartAt (ℂ × ℂ) x x)) := rfl

theorem realGenerator_eq (s : Torus) (b : ℂ) :
    realGenerator (sourceAlmostHiggs q h₀ h₁) (sourceThetaBar q h₀ h₁) s b =
      rotationField q h₀ h₁ (-(Real.log q)/2 * b.im) := by
  funext x
  unfold realGenerator
  rw [torus_baseAxis]
  let z := intrinsic (sourceAlmostHiggs q h₀ h₁) (sourceThetaBar q h₀ h₁) x b
  let p := chartAt (ℂ × ℂ) x x
  have e : verticalFrame q h₀ h₁ x z =
      (2 : ℂ)⁻¹ * (Metric.T q b p - Metric.T q (conj b) p) := by
    unfold z intrinsic
    rw [map_smul,map_sub]
    rfl
  have he := congrArg Subtype.val (vertical_eq_at q h₀ h₁ x (realVertical P x z))
  refine he.symm.trans ?_
  change ((0 : ℂ),verticalFrame q h₀ h₁ x z) = (0,Metric.rotation (-(Real.log q)/2 * b.im) p.2)
  rw [e]
  apply Prod.ext
  · rfl
  · simp [Metric.T,HarmonicMetric.RankOne.coeff,Metric.rotation]
    apply Complex.ext <;> simp <;> ring

end NonlinearBKNMorphism.GraphDegree.Noncompact
