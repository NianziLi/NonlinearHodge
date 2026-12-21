import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings
import NonlinearBKNMorphism.Geometry.Graphs.InducedTransition
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# The two quotient operators of a real connection

Restrict the complexified lift to either summand of the base tangent
bundle and take classes modulo the relative antiholomorphic tangent.
-/

noncomputable section
namespace NonlinearBKNMorphism.Sections

open scoped Manifold ContDiff Topology
open Filter Bundle
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open private smoothColumns from NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalQuotientCharts

namespace RealConnection

set_option maxHeartbeats 1400000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (H : RealConnection B V P.f)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

/-- Smooth complexification in the original lifting conventions. -/
def complexLift : ComplexConnection P where
  lift x := cMap (H.lift x)
  right x a := vec_ext (H.right x (vr a)) (H.right x (vi a))
  smooth a x ha := by
    obtain ⟨s,hs,hr,hi⟩ := ha
    exact ⟨ConnectionFields.smooth_lift P H (fun y => vr (a y)) x ⟨s,hs,hr⟩,
      ConnectionFields.smooth_lift P H (fun y => vi (a y)) x ⟨s,hs,hi⟩⟩

/-- The smooth quotient Dolbeault operator, including its smoothness
as a morphism of the two actual bundles. -/
def quotientDbar : QuotientDbar P := by
  let d : MapFamily P := fun x => (barred (P.T10 x)).mkQ.comp
    (((complexLift P H).lift x).comp (antiSpace B).subtype)
  refine ⟨d,(isDbar_iff_liftedColumns P d).mpr ⟨?_,?_⟩⟩
  · intro x a
    exact (complexLift P H).right x a.val
  · intro A x hx v
    let f := fun j y => (complexLift P H).lift y (A.u j y)
    refine ⟨_,smoothColumns f v (fun j =>
        (complexLift P H).smooth _ _ (A.uSmooth x hx j)),?_⟩
    filter_upwards [A.openDom.mem_nhds hx] with y hy
    change (barred (P.T10 y)).mkQ (frameMap (fun j => f j y) v) =
      (barred (P.T10 y)).mkQ ((complexLift P H).lift y
        (frameIn (antiSpace B) (fun j => A.u j y) v).val)
    rw [frameIn_val (A.uFrame y hy)]
    change (barred (P.T10 y)).mkQ (∑ j, v j • f j y) =
      (barred (P.T10 y)).mkQ ((complexLift P H).lift y (∑ j, v j • A.u j y))
    simp only [map_sum,map_smul,f]

theorem inducesDbar : InducesDbar P H (quotientDbar P H) := fun _ _ => rfl

local instance realBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

/-- A real lift in fixed coordinates for the pulled-back base tangent
and for the total tangent. -/
private def inCharts (p y : X) : B →ₗ[ℝ] B × V :=
  let d := chartAt B (P.f p)
  (chartD B V p y).comp ((H.lift y).comp (Linearization.baseD d.symm (d (P.f y))).toLinearMap)

private theorem inCharts_fixed (p : X) {x : X}
    (hx : x ∈ (chartAt (B × V) p).source) (hs : P.f x ∈ (chartAt B (P.f p)).source)
    (b : B) : ContMDiffAt IX IX ∞ (fun y => inCharts P H p y b) x := by
  let d := chartAt B (P.f p)
  have hd : ContMDiffAt IB IB ∞ d (P.f x) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hs)
  have he : ∀ s ∈ d.source, ContMDiffAt IB IB ∞ d.symm (d s) :=
    fun _ h => contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source h))
  have hb := smooth_base_input (P := P) hd (he _ hs)
    ((d.open_source.eventually_mem hs).mono fun _ h => d.left_inv h)
    ((d.open_source.eventually_mem hs).mono fun _ h => (he _ h).mdifferentiableAt (by simp)) b
  have ha := ConnectionFields.smooth_lift P H
    (fun y => Linearization.baseD d.symm (d (P.f y)) b) x ⟨P.f x,mem_chart_source _ _,hb⟩
  have hc : ContMDiffAt IX IX ∞ (chartAt (B × V) p) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt (B × V) p).open_source.mem_nhds hx)
  exact tangent_eval hc ha

private theorem inCharts_eval (p x : X) (hx : P.f x ∈ (chartAt B (P.f p)).source)
    (b : B) : inCharts P H p x (chartVector ℂ B (P.f p) (P.f x) b) =
      chartVector ℝ (B × V) p x (H.lift x b) := by
  let d := chartAt B (P.f p)
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ,B)) (P.f p)).mdifferentiableAt hx
  have hr := (mdifferentiable_chart (I := IB) (P.f p)).mdifferentiableAt hx
  have hi : ContMDiffAt IB IB ∞ d.symm (d (P.f x)) :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hx))
  have hb : Linearization.baseD d.symm (d (P.f x)) (chartVector ℂ B (P.f p) (P.f x) b) = b := by
    unfold chartVector
    rw [base_deriv_real hc hr]
    exact Graphs.ComplexCoordinates.realD_left_inv d hx hr (hi.mdifferentiableAt (by simp)) b
  exact congrArg (fun w => chartVector ℝ (B × V) p x (H.lift x w)) hb

/-- Both components of the lift are smooth in the input vector as well
as the foot point. -/
private theorem inCharts_joint (p : X) {z : (B × V) × B}
    (hz : z.1 ∈ (chartAt (B × V) p).target)
    (hs : P.f ((chartAt (B × V) p).symm z.1) ∈ (chartAt B (P.f p)).source)
    (t : B →L[ℝ] B) :
    ContDiffAt ℝ ∞ (fun y : (B × V) × B =>
      inCharts P H p ((chartAt (B × V) p).symm y.1) (t y.2)) z := by
  let _ := FiniteDimensional.trans ℝ ℂ B
  let e := Module.finBasis ℝ B
  let c := chartAt (B × V) p
  have h : ContMDiffAt IX IX ∞ c.symm z.1 :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have f (b : B) := contMDiffAt_iff_contDiffAt.mp
    ((inCharts_fixed P H p (c.map_target hz) hs b).comp z.1 h)
  have eq (y : (B × V) × B) :
      inCharts P H p (c.symm y.1) (t y.2) =
        ∑ i, e.coord i (t y.2) • inCharts P H p (c.symm y.1) (e i) := by
    simpa only [map_sum,map_smul,Module.Basis.coord_apply] using
      (congrArg (inCharts P H p (c.symm y.1)) (e.sum_repr (t y.2))).symm
  rw [funext eq]
  apply ContDiffAt.sum
  intro i _
  have hg : ContDiff ℝ ∞ (fun b => e.coord i (t b)) :=
    ((e.coord i).toContinuousLinearMap.comp t).contDiff
  have h₁ := hg.contDiffAt.comp z (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
  have h₂ := (f (e i)).comp z contDiffAt_fst
  exact h₁.smul h₂

/-- The almost connection on the holomorphic summand. -/
def quotientPartial : AlmostConnection P where
  sectionMap x := (P.T01 x).mkQ.comp (((complexLift P H).lift x).comp (holomorphicInclusion (B := B)))
  rightInverse x b := (complexLift P H).right x (holomorphicInclusion (B := B) b)
  smooth := by
    intro p v
    let c := chartAt (B × V) p
    let d := chartAt B (P.f p)
    let U := c.symm ⁻¹' (P.f ⁻¹' d.source) ∩ c.target
    have ho : IsOpen U :=
      isOpen_iff_mem_nhds.mpr fun y hy =>
        Filter.inter_mem ((c.symm.continuousAt hy.2).preimage_mem_nhds
          ((d.open_source.preimage P.smooth.continuous).mem_nhds hy.1))
          (c.open_target.mem_nhds hy.2)
    let J : B →L[ℝ] B := (-Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
    let f := fun y : (B × V) × B => inCharts P H p (c.symm y.1)
    refine ⟨Prod.fst ⁻¹' U, fun y => (f y y.2,f y (J y.2)),ho.preimage continuous_fst,?_,?_,?_⟩
    · have hp : p ∈ c.source := mem_chart_source _ _
      change c p ∈ U
      refine ⟨?_,c.map_source hp⟩
      change P.f (c.symm (c p)) ∈ d.source
      rw [c.left_inv hp]
      exact mem_chart_source _ _
    · intro y hy
      exact ((inCharts_joint P H p (z := y) hy.2 hy.1 (ContinuousLinearMap.id ℝ B)).prodMk
        (inCharts_joint P H p (z := y) hy.2 hy.1 J)).contDiffWithinAt
    · intro x hx hs b _
      refine ⟨H.lift x b,H.lift x (-(Complex.I • b)),rfl,?_⟩
      change (inCharts P H p (c.symm (c x)) (chartVector ℂ B (P.f p) (P.f x) b),
        inCharts P H p (c.symm (c x)) (J (chartVector ℂ B (P.f p) (P.f x) b))) = _
      have hJ : J (chartVector ℂ B (P.f p) (P.f x) b) =
          chartVector ℂ B (P.f p) (P.f x) (-(Complex.I • b)) := by
        change -Complex.I • (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) d (P.f x) b : B) =
          mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) d (P.f x) (-(Complex.I • b))
        rw [neg_smul,map_neg,map_smul]
      rw [c.left_inv hx,hJ]
      exact congrArg₂ Prod.mk (inCharts_eval P H p x hs b)
        (inCharts_eval P H p x hs (-(Complex.I • (show B from b))))

theorem inducesPartial : InducesPartial P H (quotientPartial P H) := fun _ _ => rfl

end RealConnection
end NonlinearBKNMorphism.Sections
