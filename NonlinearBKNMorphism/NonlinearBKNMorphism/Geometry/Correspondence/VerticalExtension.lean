import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# The anomaly identity without a curvature potential

Only Hamiltonian generators and their horizontal brackets enter this
identity. For the auxiliary Lie algebra presentation we extend the
linear functional to vertical fields pointwise. Its restriction back
to the original Hamiltonian space gives the required action. No
differentiability or Hamiltonian property of the extension is used.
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

local instance basicActionBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance basicActionBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance basicActionBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance basicActionMeasV : MeasurableSpace V := borel V
local instance basicActionMeasY : MeasurableSpace Y := borel Y
local instance basicActionBorelV : BorelSpace V := ⟨rfl⟩
local instance basicActionBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

open SmoothMorphism Transgression

namespace VerticalExtension

def verticalFields (P : ComplexFiberBundleOver B V X S Y) (s : S) :
    Submodule ℝ ({x : X // P.f x = s} → B × V) where
  carrier := {Z | ∀ y : {x : X // P.f x = s}, D (B × V) B P.f y.val (Z y) = 0}
  zero_mem' y := map_zero _
  add_mem' h k y := by rw [Pi.add_apply,map_add,h y,k y,add_zero]
  smul_mem' a _ h y := by rw [Pi.smul_apply,map_smul,h y,smul_zero]

def enlarge (P : ComplexFiberBundleOver B V X S Y) (m : FiberComoment B V P.f) :
    FiberComoment B V P.f where
  space := verticalFields P
  vertical _ _ h := h
  μ x := (extend_on_subspace (m.μ x)).choose.comp (verticalFields P (P.f x)).subtype

theorem member (s : S) : m.space s ≤ (enlarge P m).space s :=
  fun Z hZ => m.vertical s Z hZ

theorem restrict (x : X) (Z : {y : X // P.f y = P.f x} → B × V)
    (h : Z ∈ m.space (P.f x)) (h' : Z ∈ (enlarge P m).space (P.f x)) :
    (enlarge P m).μ x ⟨Z,h'⟩ = m.μ x ⟨Z,h⟩ :=
  (extend_on_subspace (m.μ x)).choose_spec ⟨Z,h⟩

variable {U : Opens (B × V)} {ι : Type v} {x : X}
    (a : HolomorphicAxes H θ θbar m x U ι) (hp : m.Parallel H) (he : Equivariant g m)

variable [Nontrivial V]

def geometry : GeometricData g H θ θbar (enlarge P m) x U ι where
  charts := a.coordinates.charts
  covers := a.coordinates.covers
  i := a.coordinates.index
  t := a.coordinates.point
  mem := a.coordinates.mem
  point := a.coordinates.at_center
  frame := a.coordinates.frame
  vertical := a.coordinates.vertical
  hol := a.coordinates.hol
  Γ := a.pair.Γ
  horizontal := a.lift
  R := a.pair.R
  generator := a.gen
  k := a.coordinates.admissibleHol m
  totallyReal := a.coordinates.total he
  belongs b := ⟨a.adapted _,_,a.gen b⟩
  parallel := a.stable (stable_of_parallel hp)
  member Z hz := member (P := P) (m := m) _ (local_member _ _ hz.1)
  closed Z hZ W hW := member (P := P) (m := m) _ (he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)).choose
  curvature b c y := curvature_vertical_at P H (x := y.val) (by rw [y.property]; exact mem_chart_source _ _) b c
  equivariant Z hZ W hW :=
    let hh := he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)
    (restrict (m := m) x _ hh.choose _).trans hh.choose_spec

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

theorem original_domain (z : fields U ι) (hz : z ∈ (geometry a hp he).data.presentation.k) :
    FiberComoment.along P.f ((geometry a hp he).realization z) (P.f x) ∈ m.space (P.f x) := by
  obtain ⟨Z,hZ,rfl⟩ := hz
  obtain ⟨R,hR,h⟩ := hZ
  change (geometry a hp he).along Z ∈ _
  rw [(geometry a hp he).along_eq h]
  exact local_member _ _ hR.1

variable {W : X → Opens (B × V)} {J : X → Type v}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))

/-- The induced action only tests the original comoment on its actual
domain, including after horizontal differentiation. -/
def action : FiberAction (fun x => (geometry (q x) hp he).data.presentation) m := by
  let d := fun x => geometry (q x) hp he
  let u := GeometricData.action d
  exact {
    field := u.field
    horizontal := u.horizontal
    higgs := u.higgs
    bracket := u.bracket
    member := fun x => original_domain (q x) hp he
    comoment := fun x z hz => (u.comoment x z hz).trans
      (restrict (m := m) x _ (original_domain (q x) hp he z hz) _) }

end VerticalExtension
end NonlinearBKNMorphism.Graphs.Hamiltonian
