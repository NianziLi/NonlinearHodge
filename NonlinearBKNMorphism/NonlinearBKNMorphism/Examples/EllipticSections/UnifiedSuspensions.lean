import NonlinearBKNMorphism.Examples.EllipticSections.TranslationMetricForms
import NonlinearBKNMorphism.Examples.EllipticSections.SuspensionFrames

/-!
# Harmonic structures of Examples 4.20 and 4.21

The coupling defined by the unified harmonic presentation coincides with
the area form descended from the second coordinate of the original cover.
This uses the permitted zero Lie algebra and its zero comoment. In the
compact case the separate mean-zero normalization is also available.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame

open NonlinearHodge.PaperGeometry
open Graphs Graphs.Suspension Graphs.FlatCoordinates Graphs.ComplexCoordinates
open Sections Products Filter Set Topology
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "E" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,ℂ × ℂ)
local notation "R" => 𝓘(ℝ,ℂ)
local notation "T" => 𝓘(ℝ,ℂ × ℂ)

open Bochner Graphs.Hamiltonian Coupling Coupling.Global
open Subfibrations.RestrictedMetric Graphs.Hamiltonian.GeometricData


variable {S X Y : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]


namespace Frame

variable (d : Frame S X Y)


variable [IsManifold K 1 X] [IsManifold J 1 S] [IsManifold J 1 Y] [Nonempty Y]
    [IsManifold T ∞ X] [IsManifold R ∞ Y] [IsManifold R ∞ S]
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y]


theorem potential_zero (x : X) (a b : ℂ) :
    realPotential d.unified.presentation x ![a,b] = 0 := by
  let r := d.bundle.f x
  let u := axisCoord r a
  let v := axisCoord r b
  have h := (d.unified.action.represents r u v x (mem_chart_source _ _)).2
  rw [coefficients,Global.eval_comp] at h
  have hu : D ℂ ℂ (chartAt ℂ r).symm (chartAt ℂ r (d.bundle.f x)) u = a :=
    center_axis r a
  have hv : D ℂ ℂ (chartAt ℂ r).symm (chartAt ℂ r (d.bundle.f x)) v = b :=
    center_axis r b
  rw [hu,hv] at h
  refine h.trans ?_
  unfold FiberComoment.value
  split <;> rfl

theorem coupling_apply (x : X) (u v : E) :
    val d.unified.coupling x ![u,v] = Square.area u.2 v.2 := by
  refine (auxiliary_eval d.unified.presentation x u v).trans ?_
  have hpot (a b : ℂ) : bilinear (realPotential d.unified.presentation x) a b = 0 :=
    d.potential_zero x a b
  rw [hpot,sub_zero]
  let u' : E := u - (u.1,0)
  let v' : E := v - (v.1,0)
  have heu : (verticalProjection d.connection x u).val = u' := by
    have h : bundleD (B := ℂ) (V := ℂ) d.bundle.f x u = u.1 := d.projectionD x u
    change u - (bundleD (B := ℂ) (V := ℂ) d.bundle.f x u,0) = u'
    rw [h]
  have hev : (verticalProjection d.connection x v).val = v' := by
    have h : bundleD (B := ℂ) (V := ℂ) d.bundle.f x v = v.1 := d.projectionD x v
    change v - (bundleD (B := ℂ) (V := ℂ) d.bundle.f x v,0) = v'
    rw [h]
  have e := congrArg₂ (fun a b : RealT ℂ ℂ x => Square.totalForm ![a,b]) heu hev
  refine e.trans ?_
  rw [Square.total_eval]
  simp [u',v']

theorem coupling_eq : d.unified.coupling = d.area := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact (d.coupling_apply x _ _).trans (Square.total_eval _ _).symm

end Frame

open Subexamples.Conic.Elliptic
variable (L M : PeriodPair)

local instance realBase (L : PeriodPair) : IsManifold R ∞ (Base L) :=
  Subfibrations.realAtlasOfComplex _ _

local instance realElliptic (a : Base M) : IsManifold T ∞ (Space L M a) :=
  Subfibrations.realAtlasOfComplex _ _

open scoped _root_.NonlinearBKNMorphism.Examples.EllipticSections.Affine in
local instance realAffine (b : ℂ) : IsManifold T ∞ (Affine.Space L b) :=
  Subfibrations.realAtlasOfComplex _ _

def ellipticCharts (a : Base M) : UnifiedCharts.{0,0,0,0,0}
    (ellipticFrame L M a).metric (ellipticFrame L M a).connection
    (FlatHarmonic.zeroHiggs (ellipticFrame L M a).bundle) 0 ℂ :=
  (ellipticFrame L M a).unified

open scoped _root_.NonlinearBKNMorphism.Examples.EllipticSections.Affine in
def affineCharts (b : ℂ) : UnifiedCharts.{0,0,0,0,0}
    (Affine.affineFrame L b).metric (Affine.affineFrame L b).connection
    (FlatHarmonic.zeroHiggs (Affine.affineFrame L b).bundle) 0 ℂ :=
  (Affine.affineFrame L b).unified

theorem elliptic_coupling (a : Base M) :
    (ellipticCharts L M a).coupling = (ellipticFrame L M a).area :=
  (ellipticFrame L M a).coupling_eq

theorem elliptic_leaf (a y : Base M) (s v : ℂ) :
    realD ℂ E (leaf L M a y) s v =
      (ellipticFrame L M a).connection.lift (fiber L M a s y) v := by
  have hd := (leaf_derivative L M a y s).mdifferentiableAt
  have hr : ContMDiff R T ∞ (leaf L M a y) :=
    real_smooth (fun t => (leaf_derivative L M a y t).mdifferentiableAt)
  rw [real_derivative hd ((hr s).mdifferentiableAt (by simp)),(leaf_derivative L M a y s).mfderiv]
  rfl

theorem elliptic_restriction (a y : Base M) (s v w : ℂ) :
    let A := realD ℂ E (fiber L M a s) y
    val (ellipticCharts L M a).coupling (fiber L M a s y) ![A v,A w] =
      Square.areaForm ![v,w] := by
  have hd := (fiber_derivative L M a s y).mdifferentiableAt
  have hr : ContMDiff R T ∞ (fiber L M a s) :=
    real_smooth (fun t => (fiber_derivative L M a s t).mdifferentiableAt)
  have he := real_derivative hd ((hr y).mdifferentiableAt (by simp))
  dsimp only
  rw [elliptic_coupling,he,he]
  exact vertical_area L M a s y v w

open scoped _root_.NonlinearBKNMorphism.Examples.EllipticSections.Affine

theorem affine_coupling (b : ℂ) :
    (affineCharts L b).coupling = (Affine.affineFrame L b).area :=
  (Affine.affineFrame L b).coupling_eq

theorem affine_leaf (b y s v : ℂ) :
    realD ℂ E (Affine.leaf L b y) s v =
      (Affine.affineFrame L b).connection.lift (Affine.fiber L b s y) v := by
  have hd := (Affine.leaf_derivative L b y s).mdifferentiableAt
  have hr : ContMDiff R T ∞ (Affine.leaf L b y) :=
    real_smooth (fun t => (Affine.leaf_derivative L b y t).mdifferentiableAt)
  rw [real_derivative hd ((hr s).mdifferentiableAt (by simp)),
    (Affine.leaf_derivative L b y s).mfderiv]
  rfl

theorem affine_restriction (b y s v w : ℂ) :
    let A := realD ℂ E (Affine.fiber L b s) y
    val (affineCharts L b).coupling (Affine.fiber L b s y) ![A v,A w] =
      Square.areaForm ![v,w] := by
  have hd := (Affine.fiber_derivative L b s y).mdifferentiableAt
  have hr : ContMDiff R T ∞ (Affine.fiber L b s) :=
    real_smooth (fun t => (Affine.fiber_derivative L b s t).mdifferentiableAt)
  have he := real_derivative hd ((hr y).mdifferentiableAt (by simp))
  dsimp only
  rw [affine_coupling,he,he]
  exact Affine.vertical_area L b s y v w

end NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame
