import NonlinearBKNMorphism.Geometry.Coupling.CompactProjection
import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts
import NonlinearBKNMorphism.Geometry.Coupling.ProperCoupling

/-!
# Hamiltonian axes on proper bundles

The Hamiltonian test here is exactness on each fiber. There is no
choice of a potential, of its normalization or of a parallel comoment.
The closed inducing form supplies the symplectic connection law.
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

open Bochner GeometricData MeasureTheory

local instance properAxesRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properAxesReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance axesV : MeasurableSpace V := borel V
local instance axesY : MeasurableSpace Y := borel Y
local instance axesVB : BorelSpace V := ⟨rfl⟩
local instance axesYB : BorelSpace Y := ⟨rfl⟩

variable {m : FiberComoment B V P.f}

theorem equivariant_iff_fiber :
    Equivariant g m ↔ FiberEquivariant P g H m := by
  constructor
  · intro h r A Z ha hz y hy
    obtain ⟨hv,he⟩ := h r A ha Z hz y hy
    refine ⟨hv,?_⟩
    rw [FiberComoment.value_eq _ _ hv]
    exact he.trans ((connectionTwo_induces g H).restricts y
      (fiberValue m A y (ha y hy).2) (fiberValue m Z y (hz y hy).2)).symm
  · intro h r A ha Z hz y hy
    obtain ⟨hv,he⟩ := h r A Z ha hz y hy
    refine ⟨hv,?_⟩
    rw [FiberComoment.value_eq _ _ hv] at he
    exact he.trans ((connectionTwo_induces g H).restricts y
      (fiberValue m A y (ha y hy).2) (fiberValue m Z y (hz y hy).2))

namespace ProperAxes

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

include hp in
/-- Uniqueness uses only the individual equations and zero means.
Smoothness as a family and parallelism are not required. -/
theorem unique {M N : FiberComoment B V P.f}
    (hM : FiberNormalized P g H M) (hN : FiberNormalized P g H N) : M = N := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    exact FiberComoment.ext_value M N (funext fun s => isEmptyElim s) (fun s => isEmptyElim s)
  | inr h =>
    have : CompactSpace Y := RealFiber.compact P hp (Classical.choice h)
    exact (SymplecticSlice.Normalized.unique _ hM).trans
      (SymplecticSlice.Normalized.unique _ hN).symm

include hp in
theorem laws_of_normalized (pres : PreservesFiberForm g H) (hm : FiberNormalized P g H m) :
    RelativeLaw g m ∧ m.Parallel H ∧ Equivariant g m := by
  obtain ⟨M,⟨hn,hl,ha,he⟩,_⟩ := existsUnique_proper_comoment P g H hp pres
  rw [unique hp hm hn]
  exact ⟨hl,ha,equivariant_iff_fiber.mpr he⟩

include hp ind ho hc in
theorem normalized :
    ∃! M : FiberComoment B V P.f, FiberNormalized P g H M := by
  have hs := Subfibrations.RestrictedMetric.preserves_of_closed P Ω ho hc ind
  obtain ⟨M,hM,_⟩ := existsUnique_proper_comoment P g H hp hs
  exact ⟨M,hM.1,fun _ hn => unique hp hn hM.1⟩

def moment : FiberComoment B V P.f :=
  (normalized hp ind ho hc).exists.choose

theorem moment_normalized : FiberNormalized P g H (moment hp ind ho hc) :=
  (normalized hp ind ho hc).exists.choose_spec

theorem laws :
    let M := moment hp ind ho hc
    RelativeLaw g M ∧ M.Parallel H ∧ Equivariant g M ∧ CurvatureInDomain H M := by
  have hn := moment_normalized hp ind ho hc
  have hs := Subfibrations.RestrictedMetric.preserves_of_closed P Ω ho hc ind
  obtain ⟨hl,ha,he⟩ := laws_of_normalized hp hs hn
  exact ⟨hl,ha,he,closed_curvature_in_domain P g H hp ind ho hc hn⟩

end ProperAxes

/-- The horizontal and vertical holomorphicity conditions are tested
on the original lifts and on the two given Higgs coefficients. -/
structure ProperAxes (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)) : Prop where
  horizontal : ∀ x, (q x).charts.RelativeHol (lifts (P := P) H (P.f x))
  vertical : ∀ x, (q x).charts.RelativeHol (generators θ θbar (P.f x))
  conjugate : SmoothConjugateField P θbar
  hamiltonian : ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈
    (RealFiber.slice P g H s).hamiltonians

namespace ProperAxes

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    {q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)}
    (d : ProperAxes g H θ θbar q)
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

omit [FiniteDimensional ℂ F] in
include d in
theorem fiberDomain : FiberDomain θ θbar (moment hp ind ho hc) := by
  intro s b
  rw [(moment_normalized hp ind ho hc).1]
  exact d.hamiltonian s b

def axes (x : X) : HolomorphicAxes H θ θbar (moment hp ind ho hc) x (U x) (ι x) :=
  ⟨q x,d.horizontal x,d.vertical x,(d.fiberDomain hp ind ho hc).admissible H d.conjugate _⟩

def geometric [Nontrivial F] (x : X) :
    GeometricData g H θ θbar (moment hp ind ho hc) x (U x) (ι x) :=
  let h := laws hp ind ho hc
  (q x).from_comoment h.2.1 h.2.2.1 (d.horizontal x) (d.vertical x)
    ((d.axes hp ind ho hc x).adapted) (h.2.2.2 (P.f x))

/-- The harmonic specialization, including discrete fibers. -/
def unified (h : ∀ x, (q x).Harmonic θ θbar) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F :=
  let l := laws hp ind ho hc
  UnifiedCharts.of_operators (d.axes hp ind ho hc) l.2.1 l.2.2.1 l.1
    (Subfibrations.RestrictedMetric.preserves_of_closed P Ω ho hc ind) h

/-- Compactness of the typical fiber suffices for the construction. -/
def compact [CompactSpace Y] (h : ∀ x, (q x).Harmonic θ θbar) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F :=
  d.unified (proper_of_compact P) ind ho hc h

end ProperAxes
end NonlinearBKNMorphism.Graphs.Hamiltonian
