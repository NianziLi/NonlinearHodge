import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelAtlas
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionPolarized

/-!
# The determinant map from a principal frame to the vertical tangent

Use the preferred tangent frame at a model point. We identify the
vertical matrix in this frame and prove its two transition laws.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


namespace LineQuotient
open Graphs.Hamiltonian

def centered (j : X) (p : P.carrier) (y : Y) : E →L[ℂ] E :=
  matrix Q C j p y (chartAt T p p,chartAt E y y)

def multiplier (j : X) (p : P.carrier) (y : Y) : ℂ :=
  LinearMap.det (centered Q C j p y).toLinearMap

include hd in
theorem centered_frame (j : X) (p : P.carrier) (y : Y)
    (hx : Q.q (p,y) ∈ (C.atPoint j).e.source) (v : E) :
    centered Q C j p y v =
      (C.product hC j).frame hx (graph10 F _ (vertical Q base p y v)) := by
  let a := chartAt T p
  let b := chartAt E y
  have hb : y ∈ b.source := mem_chart_source _ _
  have ht : Q.q (p,b.symm (b y)) ∈ (C.atPoint j).e.source := by rw [b.left_inv hb]; exact hx
  have h := matrix_frame Q base C hC j p y (u := (a p,b y))
    (a.left_inv (mem_chart_source _ _)) (b.map_source hb) ht
    ((coordinates Q C hd j p y hx).differentiableAt (by simp)) v
  have hv : D E E b.symm (b y) v = v := by
    simpa only [Line.Atlas.chart_center] using Line.Atlas.chart_inverse y y hb v
  change centered Q C j p y v = (C.product hC j).frame ht
    (graph10 F _ (vertical Q base p (b.symm (b y)) (D E E b.symm (b y) v))) at h
  rw [hv] at h
  have he (z : Y) (hz : Q.q (p,z) ∈ (C.atPoint j).e.source) (hy : z = y) :
      (C.product hC j).frame hz (graph10 F _ (vertical Q base p z v)) =
        (C.product hC j).frame hx (graph10 F _ (vertical Q base p y v)) := by
    subst z
    rfl
  exact h.trans (he _ ht (b.left_inv hb))

include base hC hd in
theorem target_change (j k : X) (p : P.carrier) (y : Y)
    (hj : Q.q (p,y) ∈ (C.atPoint j).e.source)
    (hk : Q.q (p,y) ∈ (C.atPoint k).e.source) :
    jacobian C j k (Q.q (p,y)) * multiplier Q C k p y = multiplier Q C j p y := by
  rw [multiplier,multiplier,jacobian,← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change change C j k _ (centered Q C k p y v) = centered Q C j p y v
  rw [centered_frame Q base C hC hd k p y hk,
    centered_frame Q base C hC hd j p y hj,change_frame C hC j k hj hk]

include base hC hd in
theorem source_change (j : X) (p : P.carrier) (y : Y) (u : T × E)
    (ht : u.2 ∈ (chartAt E y).target)
    (hx : plot Q p y u ∈ (C.atPoint j).e.source)
    (hdiff : DifferentiableAt ℂ ((C.atPoint j).e ∘ plot Q p y) u) :
    multiplier Q C j ((chartAt T p).symm u.1) ((chartAt E y).symm u.2) *
      Model.factor E y ((chartAt E y).symm u.2) = det Q C j p y u := by
  let b := chartAt E y
  have h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) b.symm u.2 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,E)) y).symm.mdifferentiableAt ht
  rw [multiplier,Model.factor,(chartAt E y).right_inv ht,det,← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change centered Q C j _ _ (coordinateD b.symm u.2 v) = matrix Q C j p y u v
  rw [centered_frame Q base C hC hd j _ _ hx, matrix_frame Q base C hC j p y
    (u := u) rfl ht hx hdiff]
  exact congrArg (fun w => (C.product hC j).frame hx
    (graph10 F _ (vertical Q base ((chartAt T p).symm u.1) (b.symm u.2) w)))
    (underlyingDerivative h v).symm

end LineQuotient
end NonlinearBKNMorphism.Polarized.Principal

