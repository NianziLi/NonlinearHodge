import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates

/-!
# Total reality from the equivariant comoment

Take the admissible Hamiltonian fields admitting regular vertical
coefficients. The horizontal bracket preserves this subspace. If
two of these fields are related by the complex structure, they
commute on the adapted chart family. Equivariance on each whole
fiber gives zero squared norm, even when the comoment is defined
on a larger space than the holomorphic Hamiltonian fields.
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

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AdaptedCoordinates

open GeometricData

local notation "TM" => (fun y : X => TangentSpace 𝓘(ℝ,B × V) y)
local notation "IX" => 𝓘(ℝ,B × V)

variable (c : AdaptedCoordinates (P := P) H x U ι) {m : FiberComoment B V P.f}

/-- Smooth comoment-domain fields that have a fiber-holomorphic
coordinate expression in the chosen chart family. -/
def admissibleHol (m : FiberComoment B V P.f) :
    Submodule ℝ ((y : X) → TM y) where
  carrier := {Z | Z ∈ localFields m (P.f x) ∧ ∃ R, c.charts.Related Z 0 R}
  zero_mem' := ⟨(localFields m (P.f x)).zero_mem,0,fun i t _ =>
    map_zero (D (B × F) (B × V) (c.charts.p i) t)⟩
  add_mem' := by
    rintro _ _ ⟨hZ,R,hR⟩ ⟨hW,T,hT⟩
    exact ⟨(localFields m _).add_mem hZ hW,R+T,by simpa using hR.add hT⟩
  smul_mem' := by
    rintro a _ ⟨hZ,R,hR⟩
    exact ⟨(localFields m _).smul_mem a hZ,a • R,by simpa using hR.smul a⟩

omit [FiniteDimensional ℂ B] in
theorem bracket_rotation (R : ι → functions U) :
    bracket 0 0 R (Complex.I • R) = 0 := by
  apply injective_vertical
  rw [map_zero,← bracket_lie]
  change ⁅includeVertical U ι R,includeVertical U ι (Complex.I • R)⁆ = _
  rw [map_smul,lie_smul,lie_self,smul_zero]

variable [CompleteSpace (B × F)] [CompleteSpace (B × V)]

theorem preserves (hp : m.Parallel H) (Γ : B →ₗ[ℝ] ι → functions U)
    (hΓ : ∀ b, c.charts.Related (horizontalAxis H (P.f x) (axisCoord (P.f x) b)) b (Γ b))
    (b : B) (Z : (y : X) → TM y) (hZ : Z ∈ c.admissibleHol m) :
    mlieBracket IX (horizontalAxis H (P.f x) b) Z ∈ c.admissibleHol m := by
  obtain ⟨hz,R,hR⟩ := hZ
  refine ⟨local_parallel hp _ _ _ hz,?_⟩
  let a := baseAxis (P.f x) b (P.f x)
  have h : axisCoord (P.f x) a = b := axis_derivative _ _ (mem_chart_source _ _) b
  have k := (hΓ a).lie hR
  rw [h] at k
  exact ⟨_,k⟩

theorem commute (Z W : (y : X) → TM y)
    (hZ : Z ∈ c.admissibleHol m)
    (rot : ∀ y, c.charts.Covers y → W y = (inducedJ P H).J y (Z y)) :
    ∀ y, c.charts.Covers y → mlieBracket IX Z W y = 0 := by
  obtain ⟨R,hR⟩ := hZ.2
  have hT : c.charts.Related W 0 (Complex.I • R) := by
    intro i t ht
    rw [rot _ (c.charts.covers i ht),← hR i t ht]
    exact c.hol i t ht _
  have h := hR.lie hT
  rw [bracket_rotation] at h
  rintro _ ⟨i,t,ht,rfl⟩
  exact (h i t ht).symm.trans (map_zero (D (B × F) (B × V) (c.charts.p i) t))

/-- Equivariance suffices for total reality on this subspace. -/
theorem total (he : Equivariant g m) (Z : (y : X) → TM y) (hZ : Z ∈ c.admissibleHol m)
    (W : (y : X) → TM y) (hW : W ∈ c.admissibleHol m)
    (rot : ∀ y, c.charts.Covers y → W y = (inducedJ P H).J y (Z y)) :
    ∀ y, c.charts.Covers y → Z y = 0 := by
  intro y hy
  have h := c.region y hy
  obtain ⟨hz,e⟩ := he (P.f x) _ hZ.1 _ hW.1 y h
  have k : (⟨_,hz⟩ : m.space (P.f y)) = 0 := by
    apply Subtype.ext
    funext z
    exact c.commute Z W hZ rot z.val (c.saturated y hy z.val z.property)
  let a := fiberValue m Z y (hZ.1 y h).2
  let b := fiberValue m W y (hW.1 y h).2
  have eq : b = P.J y a := Subtype.ext ((rot y hy).trans ((inducedJ P H).vertical y a))
  change m.μ y ⟨_,hz⟩ = g.omegaRel.form y a b at e
  rw [k,map_zero,eq] at e
  have ha : a = 0 := by
    by_contra hne
    exact (ne_of_gt ((g.kahler (P.f y) ⟨y,rfl⟩).1 a hne)) e.symm
  exact congrArg Subtype.val ha

/-- Construct a presentation input from the given fields and comoment.
The domain may consist of all Hamiltonian fields, or any preserved
domain containing the generators and curvature. -/
def from_comoment (hp : m.Parallel H) (he : Equivariant g m)
    (hH : c.charts.RelativeHol (lifts (P := P) H (P.f x)))
    (hR : c.charts.RelativeHol (generators θ θbar (P.f x)))
    (adapted : ∀ b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x))
    (curv : ∀ a b, FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) ∈
      m.space (P.f x)) :
    GeometricData g H θ θbar m x U ι := by
  have e := unique_coefficients (m := m) (P.f x) c.charts c.region adapted hH hR c.adapt
  let Γ := e.1.exists.choose
  let R := e.2.exists.choose
  have hΓ := e.1.exists.choose_spec
  have hR' := e.2.exists.choose_spec
  exact {
    charts := c.charts
    covers := c.covers
    i := c.index
    t := c.point
    mem := c.mem
    point := c.at_center
    frame := c.frame
    vertical := c.vertical
    hol := c.hol
    Γ := Γ
    horizontal := hΓ
    R := R
    generator := hR'
    k := c.admissibleHol m
    totallyReal := c.total he
    belongs := fun b => ⟨adapted _,R b,hR' b⟩
    parallel := c.preserves hp Γ hΓ
    member := fun Z hZ => local_member _ _ hZ.1
    closed := fun Z hZ W hW =>
      (he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)).choose
    curvature := curv
    equivariant := fun Z hZ W hW =>
      (he (P.f x) Z hZ.1 W hW.1 x (mem_chart_source _ _)).choose_spec }

end AdaptedCoordinates

end NonlinearBKNMorphism.Graphs.Hamiltonian
