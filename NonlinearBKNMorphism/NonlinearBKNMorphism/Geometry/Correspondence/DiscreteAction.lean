import NonlinearBKNMorphism.Geometry.Correspondence.DiscreteSymbols

/-!
# The discrete-fiber action on actual fields

Horizontal lifts of constant-coordinate axes commute since their
product-chart coefficients have zero vertical component. The unique
zero vertical generator lies in any comoment domain.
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
  [NormedAddCommGroup F] [NormedSpace ℂ F]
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

namespace DiscreteFiber

open GeometricData Filter

variable [Subsingleton F]

theorem related (c : AdaptedCoordinates (P := P) H x U ι) (θ : AlmostHiggsField P)
    (a : B) : c.charts.Related (lifts (P := P) H (P.f x) a) a 0 := by
  have e := (projects (θ := θ) (θbar := 0) (H := H) (P.f x) c.charts c.region c.adapt).1
  intro i t ht
  let Q := lifts (P := P) H (P.f x)
  have he : (a,(0 : F)) = c.charts.push Q a i t :=
    Prod.ext (e a i t ht).symm (Subsingleton.elim _ _)
  change D (B × F) (B × V) (c.charts.p i) t (a,0) = _
  rw [he]
  exact c.charts.dp_dq ht i _

theorem commute (c : AdaptedCoordinates (P := P) H x U ι)
    (θ : AlmostHiggsField P) (a b : B) (y : X) (hy : P.f y = P.f x) :
    mlieBracket 𝓘(ℝ,B × V) (lifts (P := P) H (P.f x) a) (lifts (P := P) H (P.f x) b) y = 0 := by
  have h := (related c θ a).lie (related c θ b)
  obtain ⟨i,t,ht,rfl⟩ := c.covers y hy
  have e := h i t ht
  have hz : (bracket a b (0 : ι → functions U) 0 i).val t = 0 := Subsingleton.elim _ _
  rw [hz] at e
  exact e.symm.trans (map_zero (D (B × F) (B × V) (c.charts.p i) t))

def field (H : RealConnection B V P.f) (x : X) :
    Symbols.{u,j} B →ₗ[ℝ] ((y : X) → TangentSpace 𝓘(ℝ,B × V) y) :=
  (lifts (P := P) H (P.f x)).comp Symbols.first

theorem field_real (H : RealConnection B V P.f) (x : X) (b : B) :
    field.{u,v,w,z,j} (P := P) H x (real Symbols.A Symbols.D b) = lifts (P := P) H (P.f x) b := by
  rw [field,LinearMap.comp_apply,Symbols.first_real]

variable {W : X → Opens (B × F)} {J : X → Type j}
    (q : (x : X) → AdaptedCoordinates (P := P) H x (W x) (J x))

include q in
theorem smooth (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : SmoothConjugateField P θbar := by
  intro a x _
  have h (y : X) : θbar y (a y) = 0 := (q y).frame.injective (Subsingleton.elim _ _)
  unfold SmoothComplexAt SmoothTangentAt
  simp_rw [h]
  constructor <;>
    change ContMDiffAt _ _ _ (fun y => chartD B V x y 0) _ <;>
    simp only [map_zero] <;> exact contMDiffAt_const

variable (g θ θbar)

def family (x : X) : Presentation g H θ θbar x F (Symbols.{u,j} B) F PUnit.{j+1} :=
  presentation g θ θbar (q x)

theorem generator_zero (r : S) (b : B) : generator (family g θ θbar q) r b = 0 := by
  funext y
  change (realVertical P y ((family g θ θbar q y).ev 0)).val = 0
  rw [map_zero]
  rfl

def action (m : FiberComoment B V P.f) : CurvatureAction (family g θ θbar q) m where
  field x := field.{u,v,w,z,j} (P := P) H x
  horizontal x b _ _ := Filter.EventuallyEq.of_eq (field_real.{u,v,w,z,j} (P := P) H x b)
  higgs x b _ _ := Filter.EventuallyEq.of_eq
    ((map_zero (field.{u,v,w,z,j} (P := P) H x)).trans
      (generator_zero g θ θbar q (P.f x) (axisCoord (P.f x) b)).symm)
  bracket x b z hz y _ := by
    have he : z = 0 := hz
    rw [he,map_zero,mlieBracket_zero_right]
    exact congrFun (map_zero (field.{u,v,w,z,j} (P := P) H x)) y
  member x z hz := by
    have he : z = 0 := hz
    rw [he,map_zero]
    exact (m.space _).zero_mem
  comoment x z hz := by
    have he : z = 0 := hz
    subst z
    have e : field.{u,v,w,z,j} (P := P) H x 0 = 0 := map_zero _
    change 0 = m.μ x _
    symm
    exact (congrArg (m.μ x) (Subtype.ext (congrArg
      (fun Z => FiberComoment.along P.f Z (P.f x)) e))).trans (map_zero _)
  horizontal_bracket x a b y hy := by
    change field.{u,v,w,z,j} (P := P) H x 0 y = mlieBracket _
      (field.{u,v,w,z,j} (P := P) H x (real Symbols.A Symbols.D a))
      (field.{u,v,w,z,j} (P := P) H x (real Symbols.A Symbols.D b)) y
    rw [map_zero,field_real,field_real,commute (q x) θ _ _ _ hy]
    rfl
  curvature_member x a b := by
    change FiberComoment.along P.f (field.{u,v,w,z,j} (P := P) H x 0) _ ∈ _
    rw [map_zero]
    exact (m.space _).zero_mem
  curvature_value x a b := by
    have e : field.{u,v,w,z,j} (P := P) H x 0 = 0 := map_zero _
    change 0 = m.μ x _
    symm
    exact (congrArg (m.μ x) (Subtype.ext (congrArg
      (fun Z => FiberComoment.along P.f Z (P.f x)) e))).trans (map_zero _)

end DiscreteFiber

end NonlinearBKNMorphism.Graphs.Hamiltonian
