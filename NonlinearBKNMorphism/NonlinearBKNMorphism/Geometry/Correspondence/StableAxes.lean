import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts

/-!
# Preservation of the comoment domain

For the first energy identity only the domain must be stable under
bracketing with horizontal lifts. Parallelism of the values of the
comoment is used in the second identity.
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
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner GeometricData


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable {m : FiberComoment B V P.f}

/-- Preservation of the real Lie algebra of vertical fields on any
base chart, with no equation on derivatives of their Hamiltonians. -/
def StableDomain (H : RealConnection B V P.f) (m : FiberComoment B V P.f) :=
  ∀ (r : S) (b : B) Z, m.Admissible Z r →
    ∀ y, P.f y ∈ (chartAt B r).source →
      FiberComoment.along P.f (mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r b) Z) (P.f y)
        ∈ m.space (P.f y)

theorem stable_of_parallel (hp : m.Parallel H) : StableDomain (P := P) H m :=
  fun r b Z h y hy => (hp r b Z h y hy).1

namespace HolomorphicAxes
local instance stableBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
variable {D : Opens (B × F)} {J : Type j} (a : HolomorphicAxes H θ θbar m x D J)

theorem stable (hd : StableDomain (P := P) H m) (b : B) (Z : (y : X) → RealT B V y)
    (hZ : Z ∈ a.coordinates.admissibleHol m) :
    mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H (P.f x) b) Z ∈ a.coordinates.admissibleHol m := by
  obtain ⟨hz,R,hR⟩ := hZ
  constructor
  · intro y hy
    refine ⟨?_,hd _ _ _ hz y hy⟩
    let _ : IsManifold 𝓘(ℝ,B × V) (minSmoothness ℝ 2) X := by
      simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
      infer_instance
    let _ : IsManifold 𝓘(ℝ,B × V) ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
    exact (horizontal_smooth (K := H) hy b).mlieBracket_vectorField (hz y hy).1
      (m := ⊤) (n := ⊤) (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])
  · let u := baseAxis (P.f x) b (P.f x)
    have h : axisCoord (P.f x) u = b := axis_derivative _ _ (mem_chart_source _ _) b
    have k := (a.lift u).lie hR
    rw [h] at k
    exact ⟨_,k⟩

/-- The curvature membership required in Assumption 4.2(iv). -/
def CurvatureDomain (H : RealConnection B V P.f) (m : FiberComoment B V P.f) :=
  ∀ x : X, ∀ b c, FiberComoment.along P.f (curvatureAxis H (P.f x) b c) (P.f x) ∈
    m.space (P.f x)

variable [Nontrivial F]

def geometry (hd : StableDomain (P := P) H m) (he : Equivariant g m)
    (hc : CurvatureDomain (P := P) H m) : GeometricData g H θ θbar m x D J where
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
  parallel := a.stable hd
  member _ hz := local_member _ _ hz.1
  closed Z hZ W hW := (he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)).choose
  curvature := hc x
  equivariant Z hZ W hW := (he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)).choose_spec

end HolomorphicAxes

/-- Data for the degree calculation. Parallelism of the comoment
is unnecessary here. -/
structure DegreeCharts (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  moment : FiberComoment B V P.f
  L : X → Type (max u j)
  E : X → Type u
  index : X → Type j
  [ring : ∀ x, LieRing (L x)]
  [algebra : ∀ x, LieAlgebra ℂ (L x)]
  [realModule : ∀ x, Module ℝ (L x)]
  [tower : ∀ x, IsScalarTower ℝ ℂ (L x)]
  [group : ∀ x, AddCommGroup (E x)]
  [complexModule : ∀ x, Module ℂ (E x)]
  presentation : (x : X) → Presentation g H θ θbar x F (L x) (E x) (index x)
  flat : ∀ x, (presentation x).Flat
  higgs : ∀ x, (presentation x).Higgs
  action : CurvatureAction presentation moment
  conjugate : SmoothConjugateField P θbar
  vertical : RelativeLaw g moment


namespace DegreeCharts
attribute [instance] DegreeCharts.ring DegreeCharts.algebra DegreeCharts.realModule
  DegreeCharts.tower DegreeCharts.group DegreeCharts.complexModule

def of_unified (c : UnifiedCharts.{u,v,w,z,j} g H θ θbar F) :
    DegreeCharts.{u,v,w,z,j} g H θ θbar F where
  moment := c.moment
  L := c.L
  E := c.E
  index := c.index
  presentation := c.presentation
  flat := c.flat
  higgs := c.higgs
  action := c.action
  conjugate := c.conjugate
  vertical := c.vertical

def of_operators (a : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hd : StableDomain (P := P) H m) (he : Equivariant g m)
    (hc : HolomorphicAxes.CurvatureDomain (P := P) H m) (hl : RelativeLaw g m)
    (ha : ∀ x, (a x).coordinates.Harmonic θ θbar) : DegreeCharts.{u,v,w,z,j} g H θ θbar F := by
  classical
  by_cases hf : Nontrivial F
  · let q := fun x => (a x).geometry hd he hc
    have hq (x : X) (i : ι x) (t : B × F) (ht : t ∈ U x) (b c : B) :
        ((q x).data.coefficients i).tensors t.1 t.2 b c = 0 :=
      (a x).harmonic_iff.mpr (ha x) i t ht b c
    exact {
      moment := m
      L := fun x => fields (U x) (ι x)
      E := fun x => functions (U x)
      index := ι
      presentation := fun x => (q x).data.presentation
      flat := fun x => ((q x).data.of_tensors (hq x)).1
      higgs := fun x => ((q x).data.of_tensors (hq x)).2
      action := GeometricData.action q
      conjugate := GeometricData.smooth_conjugate q
      vertical := hl }
  · let _ := not_nontrivial_iff_subsingleton.mp hf
    exact of_unified (UnifiedCharts.discrete g θ θbar (fun x => (a x).coordinates) m)

end DegreeCharts

end NonlinearBKNMorphism.Graphs.Hamiltonian
