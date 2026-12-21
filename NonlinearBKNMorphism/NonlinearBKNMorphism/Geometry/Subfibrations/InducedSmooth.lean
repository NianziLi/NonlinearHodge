import NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultCoefficient

/-!
# Smoothness of the induced almost complex structure

A moving antiholomorphic base vector has a smooth local representative
after applying the quotient Dolbeault operator. Its real part differs
from the prescribed vector field by a vertical field. The given vertical
complex structure supplies precisely the missing imaginary part.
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

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs ChartedSpace
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {F : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace V F] [IsManifold 𝓘(ℝ, V) ∞ F]
  {P : ComplexFiberBundleOver B V X S F}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

private theorem smooth_projected_bar {Y : (t : X) → RealT B V t} {x : X}
    (hY : SmoothTangentAt B V Y x) :
    SmoothBaseAt B V P.f (fun t => (baseBar
      (bundleD (B := B) (V := V) P.f t (Y t))).val) x := by
  let _ : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
  let e := chartAt B (P.f x)
  let a (t : X) := bundleD (B := B) (V := V) P.f t (Y t)
  have he : ContMDiffAt IB IB ∞ e (P.f x) := contMDiffAt_extChartAt
  have hs : ContMDiffAt IX IB ∞ (fun t => chartVector ℂ B (P.f x) (P.f t) (a t)) x := by
    apply (tangent_eval (he.comp x (P.smooth x)) hY).congr_of_eventuallyEq
    filter_upwards [(P.smooth x).continuousAt.eventually
      (e.open_source.mem_nhds (mem_chart_source _ _))] with t ht
    have hc : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 e (P.f t) :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds ht)
    have hr : ContMDiffAt IB IB ∞ e (P.f t) :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds ht)
    have hd := hr.mdifferentiableAt (by simp)
    exact (base_deriv_real (hc.mdifferentiableAt one_ne_zero) hd (a t)).trans
      (DFunLike.congr_fun (mfderiv_comp t hd ((P.smooth t).mdifferentiableAt (by simp))).symm
        (Y t))
  refine ⟨P.f x,mem_chart_source _ _,hs,?_⟩
  let J : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
  have hj : ContMDiffAt IB IB ∞ J (chartVector ℂ B (P.f x) (P.f x) (a x)) :=
    contMDiffAt_iff_contDiffAt.mpr J.contDiff.contDiffAt
  apply (hj.comp x hs).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => map_smul
    (inChartD ℂ e (P.f t)) Complex.I (a t)

/-- The complex structure constructed from the quotient Dolbeault
operator preserves smooth germs of tangent fields. -/
theorem induced_smooth (D : QuotientDbar P) {Y : (t : X) → RealT B V t} {x : X}
    (hY : SmoothTangentAt B V Y x) :
    SmoothTangentAt B V (fun t => Sections.inducedJ P D t (Y t)) x := by
  classical
  let a (t : X) := baseBar (bundleD (B := B) (V := V) P.f t (Y t))
  obtain ⟨L,⟨hr,hi⟩,hq⟩ := dbar_germ D (a := a) (smooth_projected_bar (P := P) hY)
  let Z (t : X) := Y t - vr (L t)
  have hv : ∀ᶠ t in 𝓝 x, Z t ∈ verticalSpace B V P.f t := by
    filter_upwards [hq] with t ht
    have he : cMap (bundleD (B := B) (V := V) P.f t) (L t) = (a t).val := by
      rw [← dbarLift_right P D t (a t),← ht]
      rfl
    have hp : bundleD (B := B) (V := V) P.f t (vr (L t)) =
        bundleD (B := B) (V := V) P.f t (Y t) := congrArg vr he
    change bundleD (B := B) (V := V) P.f t (Y t - vr (L t)) = 0
    rw [map_sub,hp,sub_self]
  let k (t : X) : verticalSpace B V P.f t :=
    if h : Z t ∈ verticalSpace B V P.f t then ⟨Z t,h⟩ else 0
  have hk : ∀ᶠ t in 𝓝 x, (k t).val = Z t := hv.mono fun t ht => by simp only [k,dite_eq_left ht]
  have hks : SmoothTangentAt B V (fun t => (k t).val) x := by
    unfold SmoothTangentAt at hY hr ⊢
    apply (hY.sub hr).congr_of_eventuallyEq
    filter_upwards [hk] with t ht
    simp only [ht,Z,map_sub]
  have hJ := P.smooth_J k x hks
  unfold SmoothTangentAt at hJ hi ⊢
  apply (hJ.add hi).congr_of_eventuallyEq
  filter_upwards [hk,hq] with t ht ht'
  have he : vi (L t) = Sections.inducedJ P D t (vr (L t)) := by
    apply (mem_antiPlane_iff P D t _ _).mp
    refine ⟨a t,?_⟩
    rw [show vec (vr (L t)) (vi (L t)) = L t from vec_ext rfl rfl,ht']
  simp only [Pi.add_apply,← inducedJ_vertical P D t (k t),ht,he,Z,map_sub,sub_add_cancel]

end NonlinearBKNMorphism.Subfibrations
