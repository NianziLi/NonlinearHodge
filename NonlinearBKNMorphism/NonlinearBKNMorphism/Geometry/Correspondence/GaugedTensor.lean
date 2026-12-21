import NonlinearBKNMorphism.Geometry.Correspondence.GaugedFibers
import NonlinearBKNMorphism.Geometry.Correspondence.CenteredContractions

/-!
# Gluing the Higgs field in holomorphic gauges

The vertical component is prescribed in every product chart. Its base
argument is pulled back by the inverse base chart. This permits testing
both holomorphicity and commutation on the original fiber generators.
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

open VerticalContractions VectorField

/-- The change of base coordinates on the input and the derivative
of the fiber transition on the output are both part of the gluing law. -/
structure Tensor where
  field : S → B → Y → B →L[ℂ] V
  regular : ∀ s z, z ∈ (A.patch s).domain → ∀ y,
    MDifferentiableAt IY IY (A.change s ((chartAt B s).symm z) z) y
  glue : ∀ s z, z ∈ (A.patch s).domain → ∀ y b,
    let t := (chartAt B s).symm z
    let k := A.change s t z
    mfderiv IY IY k y (field s z y b) =
      field t (chartAt B t t) (k y) (mfderiv IB IB (chartAt B s).symm z b)

namespace Tensor
variable {A} (T : A.Tensor)

def theta (x : A.total.carrier) : B →L[ℂ] A.total.model :=
  (0 : B →L[ℂ] B).prod (T.field (A.project x)
    (chartAt B (A.project x) (A.project x)) (A.label x))

theorem vertical (x : A.total.carrier) (b : B) :
    mfderiv IX IB A.projection x (T.theta x b) = 0 := by
  rw [A.d_projection]
  rfl

def component (s : S) (y : Y) (b : B) (z : B × V) : B × V :=
  let d := chartAt V y
  (0,mfderiv IY IY d (d.symm z.2) (T.field s z.1 (d.symm z.2) b))

theorem on_fiber (s : S) (z : B) (hz : z ∈ (A.patch s).domain) (y : Y) (b : B) :
    let x := A.insert s z y
    T.theta x (mfderiv IB IB (chartAt B s).symm (chartAt B s (A.project x)) b) =
      (0,mfderiv IY IY (A.change s (A.project x) z) y (T.field s z y b)) := by
  intro x
  change (0,T.field (A.project x) (chartAt B (A.project x) (A.project x))
    (A.change s (A.project x) z y)
    (mfderiv IB IB (chartAt B s).symm (chartAt B s (A.project x)) b)) = _
  rw [show A.project x = _ from A.projection_insert s z hz y,
    (chartAt B s).right_inv ((A.patch s).target hz)]
  exact Prod.ext rfl (T.glue s z hz y b).symm

theorem coeff_eq (p : A.total.carrier) (z : B × V)
    (hz : z ∈ (chartAt A.total.model p).target) (b : B) :
    coeff A.total K.S A.projection T.theta p (A.project p) z b =
      T.component (A.project p) (A.label p) b z := by
  let s := A.project p
  let y := (chartAt V (A.label p)).symm z.2
  let x := A.insert s z.1 y
  have hr := ((A.patch s).range (A.label p) z).mp hz
  have hd : MDifferentiableAt IY IY (A.change s (A.project x) z.1) y := by
    rw [show A.project x = _ from A.projection_insert s z.1 hr.1 y]
    exact T.regular s z.1 hr.1 y
  change mfderiv IX IX (chartAt A.total.model p) x
    (T.theta x (mfderiv IB IB (chartAt B s).symm (chartAt B s (A.project x)) b)) = _
  rw [T.on_fiber s z.1 hr.1 y b]
  exact A.chart_vertical p z.1 hr.1 y ((chartAt V (A.label p)).map_target hr.2)
    hd (T.field s z.1 y b)

theorem coeff_germ (x : A.total.carrier) (b : B) :
    (fun z => coeff A.total K.S A.projection T.theta x (A.project x) z b) =ᶠ[𝓝 (chartAt A.total.model x x)]
      T.component (A.project x) (A.label x) b := by
  let e := chartAt A.total.model x
  filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source _ x))] with z hz
  exact T.coeff_eq x z hz b

def Holomorphic : Prop :=
  ∀ s y b, DifferentiableAt ℂ (T.component s y b) (chartAt B s s,chartAt V y y)

def Commuting : Prop :=
  ∀ s y b c, lieBracket ℂ (T.component s y b) (T.component s y c)
    (chartAt B s s,chartAt V y y) = 0

theorem centered_holomorphic (h : T.Holomorphic) :
    CenteredHolomorphic A.total K.S A.projection T.theta := by
  intro x b
  exact (h (A.project x) (A.label x) b).congr_of_eventuallyEq (T.coeff_germ x b)

theorem centered_commuting (h : T.Commuting) :
    CenteredCommute A.total K.S A.projection T.theta := by
  intro x b c
  exact ((T.coeff_germ x b).lieBracket_vectorField_eq (T.coeff_germ x c)).trans
    (h (A.project x) (A.label x) b c)

def object [Nonempty L.Y.carrier] (h : T.Holomorphic) (hc : T.Commuting) :
    HiggsMorphisms.Object K.S :=
  centeredObject A.total K.S A.projection T.theta A.onto A.submersion T.vertical
    (T.centered_holomorphic h) (T.centered_commuting hc)

end Tensor
end GaugedAtlas
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
