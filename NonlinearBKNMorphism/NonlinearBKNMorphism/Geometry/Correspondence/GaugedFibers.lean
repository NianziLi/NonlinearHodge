import NonlinearBKNMorphism.Geometry.Correspondence.GaugedAtlas

/-!
# The vertical differential of a coordinate change

At fixed base coordinate the chart is a fiber chart preceded by the
transition of the two gauges. Differentiating in the fiber variable
does not involve the derivative of that transition in the base.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "D" => atlas K

namespace GaugedAtlas

variable (A : GaugedAtlas L)

local notation "IX" => 𝓘(ℂ,A.total.model)
local notation "IB" => 𝓘(ℂ,B)
local notation "IY" => 𝓘(ℂ,V)

def insert (s : S) (z : B) (y : Y) : A.total.carrier := (A.patch s).place z y

def change (s t : S) (z : B) (y : Y) : Y :=
  (A.patch t).fiber (A.insert s z y)

theorem projection_insert (s : S) (z : B) (hz : z ∈ (A.patch s).domain) (y : Y) :
    A.project (A.insert s z y) = (chartAt B s).symm z :=
  (A.patch s).proj_place hz y

theorem chart_insert (p : A.total.carrier) (z : B)
    (hz : z ∈ (A.patch (A.project p)).domain) (y : Y) :
    chartAt A.total.model p (A.insert (A.project p) z y) =
      (z,chartAt V (A.label p) y) := by
  let a := A.patch (A.project p)
  change (chartAt B (A.project p) ((D).project L (a.place z y)),
    chartAt V (A.label p) (a.fiber (a.place z y))) = _
  rw [a.fiber_place hz,a.base_place hz]

theorem insert_continuous (s : S) (z : B) (hz : z ∈ (A.patch s).domain) (y : Y) :
    ContinuousAt (A.insert s z) y := by
  have h : (z,y) ∈ (A.patch s).product.target := ⟨hz,mem_univ _⟩
  exact ((A.patch s).product.continuousAt_symm h).comp
    (f := fun t => (z,t)) (continuousAt_const.prodMk continuousAt_id)

theorem insert_derivative (s : S) (z : B) (hz : z ∈ (A.patch s).domain) (y : Y)
    (hd : MDifferentiableAt IY IY (A.change s (A.project (A.insert s z y)) z) y) :
    HasMFDerivAt IY IX (A.insert s z) y
      ((0 : V →L[ℂ] B).prod (mfderiv IY IY (A.change s (A.project (A.insert s z y)) z) y)) := by
  let t := A.project (A.insert s z y)
  let k := A.change s t z
  have he : writtenInExtChartAt IY IX y (A.insert s z) =
      fun u => (chartAt B t ((chartAt B s).symm z),writtenInExtChartAt IY IY y k u) := by
    funext u
    exact Prod.ext (congrArg (chartAt B t) (A.projection_insert s z hz _)) rfl
  refine ⟨A.insert_continuous s z hz y,?_⟩
  rw [he]
  have h₁ : HasFDerivAt (writtenInExtChartAt IY IY y k) (mfderiv IY IY k y)
      (chartAt V y y) := hd.hasMFDerivAt.2.hasFDerivAt (by simp)
  exact ((hasFDerivAt_const (𝕜 := ℂ) _ _).prodMk h₁).hasFDerivWithinAt

theorem chart_vertical (p : A.total.carrier) (z : B)
    (hz : z ∈ (A.patch (A.project p)).domain) (y : Y)
    (hy : y ∈ (chartAt V (A.label p)).source)
    (hd : MDifferentiableAt IY IY
      (A.change (A.project p) (A.project (A.insert (A.project p) z y)) z) y) (w : V) :
    mfderiv IX IX (chartAt A.total.model p) (A.insert (A.project p) z y)
      (0,mfderiv IY IY (A.change (A.project p) (A.project (A.insert (A.project p) z y)) z) y w) =
        (0,mfderiv IY IY (chartAt V (A.label p)) y w) := by
  let s := A.project p
  let a := A.patch s
  let F := A.insert s z
  let c := chartAt A.total.model p
  let d := chartAt V (A.label p)
  have hm : F y ∈ c.source := by
    apply (a.source (A.label p) (F y)).mpr
    refine ⟨?_,?_⟩
    · exact a.product.map_target (show (z,y) ∈ a.product.target from ⟨hz,mem_univ _⟩)
    · change a.fiber (a.place z y) ∈ d.source
      rw [a.fiber_place hz]
      exact hy
  have hF := A.insert_derivative s z hz y hd
  have hc := (mdifferentiable_chart (I := IX) p).mdifferentiableAt hm
  have he : c ∘ F = fun r => (z,d r) := funext (A.chart_insert p z hz)
  have h := mfderiv_comp_apply y hc hF.mdifferentiableAt w
  rw [hF.mfderiv,he] at h
  have hd' := (mdifferentiable_chart (I := IY) (A.label p)).mdifferentiableAt hy
  have hp : HasMFDerivAt IY IX (fun r => (show A.total.model from (z,d r))) y
      ((0 : V →L[ℂ] B).prod (mfderiv IY IY d y)) := by
    refine ⟨continuousAt_const.prodMk hd'.continuousAt,?_⟩
    have hr : HasFDerivAt (writtenInExtChartAt IY IY y d) (mfderiv IY IY d y)
        (chartAt V y y) := hd'.hasMFDerivAt.2.hasFDerivAt (by simp)
    exact ((hasFDerivAt_const (𝕜 := ℂ) z (chartAt V y y)).prodMk hr).hasFDerivWithinAt
  rw [hp.mfderiv] at h
  exact h.symm

end GaugedAtlas
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
