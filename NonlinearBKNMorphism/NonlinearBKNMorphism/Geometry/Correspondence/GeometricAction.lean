import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Constructing the presentation and the curvature action

The same linear realization gives both the horizontal and vertical
fields and their restrictions to the fiber. We pull the comoment back
from its original domain, and prove the two bracket identities by
naturality in adapted charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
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
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

attribute [local instance 100] LieRing.ofAssociativeRing



variable {m : FiberComoment B V P.f}

namespace GeometricData

variable (d : GeometricData g H θ θbar m x U ι)

def realization : fields U ι →ₗ[ℝ] ((y : X) → TangentSpace 𝓘(ℝ,B × V) y) :=
  d.charts.recover d.i d.mem

def along : (ι → functions U) →ₗ[ℝ] ({y : X // P.f y = P.f x} → B × V) where
  toFun Z := FiberComoment.along P.f (d.realization (includeVertical U ι Z)) (P.f x)
  map_add' Z W := by rw [map_add,map_add]; rfl
  map_smul' r Z := by
    have e : includeVertical U ι (r • Z) = r • includeVertical U ι Z :=
      map_smul ((includeVertical U ι).restrictScalars ℝ) r Z
    rw [e,map_smul]
    rfl

def ham : Submodule ℝ (ι → functions U) := (m.space (P.f x)).comap d.along

def comoment : d.ham →ₗ[ℝ] ℝ :=
  (m.μ x).comp ((d.along.comp d.ham.subtype).codRestrict _ fun z => z.property)

theorem along_eq {R : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} {Z : ι → functions U}
    (h : d.charts.Related R 0 Z) : d.along Z = FiberComoment.along P.f R (P.f x) := by
  funext y
  exact h.recovered (b := 0) d.i d.mem (d.covers y.val y.property)

theorem inclusion : d.charts.image d.k ≤ d.ham := by
  rintro Z ⟨R,hR,h⟩
  change d.along Z ∈ m.space (P.f x)
  rw [d.along_eq h]
  exact d.member R hR

variable [CompleteSpace (B × F)] [CompleteSpace (B × V)]

theorem image_closed (Z : ι → functions U) (hZ : Z ∈ d.charts.image d.k)
    (W : ι → functions U) (hW : W ∈ d.charts.image d.k) : bracket 0 0 Z W ∈ d.ham := by
  obtain ⟨R,hR,hr⟩ := hZ
  obtain ⟨T,hT,hs⟩ := hW
  change d.along _ ∈ m.space (P.f x)
  rw [d.along_eq (hr.lie hs)]
  exact d.closed R hR T hT

theorem curvature_mem (a b : B) : bracket a b (d.Γ a) (d.Γ b) ∈ d.ham := by
  change d.along _ ∈ m.space (P.f x)
  rw [d.along_eq ((d.horizontal a).lie (d.horizontal b))]
  exact d.curvature _ _

omit [CompleteSpace (B × F)] [CompleteSpace (B × V)] [Nontrivial F] in
theorem read_vertical {R : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} (hR : R ∈ d.k)
    {Z : ι → functions U} (h : d.charts.Related R 0 Z) :
    realVertical P x (d.frame.symm ((Z d.i).val d.t)) = fiberValue m R x (d.member R hR) := by
  apply Subtype.ext
  apply d.differential.injective
  change D (B × V) (B × F) (d.charts.p d.i).symm x _ = d.differential (R x)
  rw [d.vertical,d.read h,d.frame.apply_symm_apply]

theorem eval_bracket (Z : ι → functions U) (hZ : Z ∈ d.charts.image d.k)
    (W : ι → functions U) (hW : W ∈ d.charts.image d.k) :
    d.comoment ⟨_,d.image_closed Z hZ W hW⟩ =
      g.omegaRel.form x (realVertical P x (d.frame.symm ((Z d.i).val d.t)))
        (realVertical P x (d.frame.symm ((W d.i).val d.t))) := by
  obtain ⟨R,hR,hr⟩ := hZ
  obtain ⟨T,hT,hs⟩ := hW
  rw [d.read_vertical hR hr,d.read_vertical hT hs,← d.equivariant R hR T hT]
  exact congrArg (m.μ x) (Subtype.ext (d.along_eq (hr.lie hs)))

def data : CoefficientData g H θ θbar x U ι where
  i := d.i
  t := d.t
  mem := d.mem
  frame := d.frame
  differential := d.differential
  vertical := d.vertical
  Γ := d.Γ
  horizontal b := by
    have h := d.read (d.horizontal b)
    unfold horizontalAxis at h
    rw [center_axis] at h
    exact h
  k := d.charts.image d.k
  totallyReal := d.total
  parallel b _ h := (d.horizontal b).preserves (d.parallel _) h
  R := d.R.codRestrict _ (fun b => ⟨_,d.belongs b,d.generator b⟩)
  theta b := by
    rw [(intrinsic_parts (θbar := θbar) x b).1,map_sub,map_smul,d.read_generator,d.read_generator]
    rfl
  bar b := by
    rw [(intrinsic_parts (θ := θ) x b).2,map_sub,map_neg,map_smul,d.read_generator,d.read_generator]
    rfl
  ham := d.ham
  inclusion := d.inclusion
  closed := d.image_closed
  curvature := d.curvature_mem
  μ := d.comoment
  equivariant := d.eval_bracket

theorem lift_eq (b : B) :
    real d.data.presentation.A d.data.presentation.D b = projectable b 0 (d.Γ b) :=
  d.data.real_lift b

omit [CompleteSpace (B × F)] [CompleteSpace (B × V)] in
private theorem along_parts (z : fields U ι) (hz : z ∈ embed d.ham) :
    d.along (parts z) = FiberComoment.along P.f (d.realization z) (P.f x) := by
  obtain ⟨Z,_,rfl⟩ := hz
  change d.along (parts (projectable 0 0 Z)) =
    FiberComoment.along P.f (d.realization (projectable 0 0 Z)) (P.f x)
  rw [parts_projectable]
  rfl

theorem domain (z : fields U ι) (hz : z ∈ d.data.presentation.ham) :
    FiberComoment.along P.f (d.realization z) (P.f x) ∈ m.space (P.f x) := by
  rw [← d.along_parts z hz]
  exact (retract d.ham ⟨_,hz⟩).property

theorem mu_eq (z : fields U ι) (hz : z ∈ d.data.presentation.ham) :
    d.data.presentation.comoment ⟨z,hz⟩ = m.μ x ⟨_,d.domain z hz⟩ :=
  congrArg (m.μ x) (Subtype.ext (d.along_parts z hz))

theorem gen (b : B) :
    d.data.presentation.ev (d.data.presentation.U b).val = intrinsic θ θbar x b := by
  apply d.frame.injective
  change d.frame (d.frame.symm (((atlas d.i d.mem).patch d.i).coeff
    (projectable 0 0 (d.R b)) d.t)) = _
  rw [d.frame.apply_symm_apply,atlas_coeff,d.read_generator]

local instance scalarModule : Module ℝ (fields U ι) := inferInstance
local instance scalarTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

variable {W : X → Opens (B × F)} {J : X → Type j}
    (q : (x : X) → GeometricData g H θ θbar m x (W x) (J x))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
/-- The real action is constructed on the same fields that determine
the presentation. The three required bracket identifications follow
from chart transport. -/
def action : CurvatureAction (fun x => (q x).data.presentation) m where
  field x := (q x).realization
  horizontal x b y hy := by
    rw [(q x).lift_eq]
    exact ((q x).horizontal b).germ (q x).i (q x).mem ((q x).covers y hy)
  higgs x b y hy := by
    have hg := ((q x).generator b).germ (b := 0) (q x).i (q x).mem ((q x).covers y hy)
    refine hg.trans ?_
    filter_upwards with z
    unfold Hamiltonian.generator realGenerator
    rw [(q z).gen]
  bracket x b z hz y hy := by
    obtain ⟨Z,hZ,rfl⟩ := hz
    obtain ⟨R,hR,h⟩ := hZ
    rw [(q x).lift_eq]
    exact ((q x).horizontal b).bracket_recovered h (q x).i (q x).mem ((q x).covers y hy)
  member x z hz := (q x).domain _ ((q x).data.presentation.inclusion hz)
  comoment x z hz := (q x).mu_eq _ ((q x).data.presentation.inclusion hz)
  horizontal_bracket x a b y hy := by
    unfold horizontalElement
    rw [(q x).lift_eq,(q x).lift_eq]
    exact ((q x).horizontal a).bracket_recovered ((q x).horizontal b)
      (q x).i (q x).mem ((q x).covers y hy)
  curvature_member x a b := (q x).domain _ ((q x).data.presentation.curvature a b)
  curvature_value x a b := (q x).mu_eq _ ((q x).data.presentation.curvature a b)


end GeometricData

end NonlinearBKNMorphism.Graphs.Hamiltonian
