import NonlinearBKNMorphism.Geometry.Correspondence.VerticalExtension

/-!
# The conjugate energy identity on a relative Kähler bundle

The two pseudocurvatures occur only through their real difference.
Its comoment is evaluated in the starting domain. The curvature of
the connection need not be Hamiltonian for this identity.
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

local instance conjIdBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance conjIdBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance conjIdBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance conjIdMeasV : MeasurableSpace V := borel V
local instance conjIdMeasY : MeasurableSpace Y := borel Y
local instance conjIdBorelV : BorelSpace V := ⟨rfl⟩
local instance conjIdBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open SmoothMorphism Transgression

structure GeneratorAction (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) where
  L : X → Type (max u v)
  E : X → Type u
  index : X → Type v
  [ring : ∀ x, LieRing (L x)]
  [algebra : ∀ x, LieAlgebra ℂ (L x)]
  [realModule : ∀ x, Module ℝ (L x)]
  [tower : ∀ x, IsScalarTower ℝ ℂ (L x)]
  [group : ∀ x, AddCommGroup (E x)]
  [complexModule : ∀ x, Module ℂ (E x)]
  presentation : (x : X) → Presentation g H θ θbar x V (L x) (E x) (index x)
  action : FiberAction presentation m
  conjugate : SmoothConjugateField P θbar

namespace GeneratorAction

attribute [instance] GeneratorAction.ring GeneratorAction.algebra GeneratorAction.realModule
  GeneratorAction.tower GeneratorAction.group GeneratorAction.complexModule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower


def of_relative [PreconnectedSpace Y] (r : RelativePair H θ θbar)
    (hm : FiberDomain θ θbar m) (hp : m.Parallel H) (he : Equivariant g m) :
    GeneratorAction g H θ θbar m := by
  classical
  let q := r.axes hm
  by_cases hv : Nontrivial V
  · exact {
      L := fun x => fields (q.1 x) (q.2.1 x)
      E := fun x => functions (q.1 x)
      index := q.2.1
      presentation := fun x => (VerticalExtension.geometry (q.2.2 x) hp he).data.presentation
      action := VerticalExtension.action hp he q.2.2
      conjugate := r.conjugate }
  let _ := not_nontrivial_iff_subsingleton.mp hv
  exact {
    L := fun _ => DiscreteFiber.Symbols.{u,v} B
    E := fun _ => V
    index := fun _ => PUnit.{v+1}
    presentation := DiscreteFiber.family g θ θbar (fun x => (q.2.2 x).coordinates)
    action := (DiscreteFiber.action g θ θbar (fun x => (q.2.2 x).coordinates) m).toFiberAction
    conjugate := r.conjugate }

variable (a : GeneratorAction g H θ θbar m)

local notation "c₀" => a.presentation
local notation "A₀" => RealConnection.quotientPartial P H
local notation "D₀" => RealConnection.quotientDbar P H
local notation "δ₀" => (fun x b => BundleDirection.inModel (Presentation.direction (c₀ x) b) (verticalModel g x))

theorem difference_mem (x : X) (r : B) :
    let d := δ₀ x r
    diag (d.pseudoPrime - d.pseudoDouble) ∈ (c₀ x).k := by
  let c := c₀ x
  let d := δ₀ x r
  have hr : Complex.I • (d.A - d.B) = real c.A c.D (Complex.I • r) :=
    (real_rotated _ _ _).symm
  have hx : d.X ∈ c.k := d.x_mem
  have hy : d.Y ∈ c.k := d.y_mem
  change diag (d.pseudoPrime - d.pseudoDouble) ∈ c.k
  rw [← d.dhK_eq,Direction.dhK,hr]
  exact c.k.sub_mem (c.parallel r _ (c.k.add_mem hy hy))
    (c.parallel _ _ (c.k.neg_mem (c.k.add_mem hx hx)))

def difference (x : X) (b : B) : ℝ :=
  let d := δ₀ x b
  m.μ x ⟨FiberComoment.along P.f (a.action.field x
    (diag (d.pseudoPrime - d.pseudoDouble))) (P.f x), a.action.member x _ (a.difference_mem x b)⟩

theorem difference_eq (x : X) (b : B) :
    let d := δ₀ x b
    a.difference x b = d.μ (diag (d.pseudoPrime - d.pseudoDouble)) :=
  ((c₀ x).mu_on _ ((c₀ x).inclusion (a.difference_mem x b)) |>.trans
    (a.action.comoment x _ (a.difference_mem x b))).symm

def Identity : Prop :=
  (∀ (x : X) (b : B), FiberComoment.along P.f (kField θ θbar b) (P.f x) ∈ m.space (P.f x)) ∧
  (∀ x v, totalAlpha c₀ x v = m.value (kField θ θbar (Global.D (B × V) B P.f x v)) x) ∧
  PrimitiveOf (totalAlpha c₀) (derivativeOne (totalAlpha c₀)) ∧
  ∀ u : SmoothSection B V P.f,
    (fun s => (totalAlpha c₀ (u.map s)).comp (Global.D B (B × V) u.map s)) = sectionAlpha c₀ u ∧
    derivativeOne (sectionAlpha c₀ u) = pullTwo B u.map (derivativeOne (totalAlpha c₀)) ∧
    PrimitiveOf (sectionAlpha c₀ u) (derivativeOne (sectionAlpha c₀ u)) ∧
    ∀ {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S),
      let k := sectionComponents P u A₀ D₀ θ θbar fr (fun s => fiberEquiv (verticalModel g (u.map s)))
      Frame.conjugate k s - Frame.energy k s =
        -2 * contraction (fr s) (fun v w =>
          Global.val (derivativeOne (sectionAlpha c₀ u)) s ![v,w]) +
        2 * (∑ i, a.difference (u.map s) (fr s i))

theorem identity (hl : RelativeLaw g m) (hp : m.Parallel H) :
    a.Identity := by
  have h := hl.canonical H
  refine ⟨fun x r => (kField_moment c₀ a.action x r).1,
    totalAlpha_moment c₀ a.action, totalAlpha_primitive c₀ a.action a.conjugate h,?_⟩
  intro u
  refine ⟨sectionAlpha_pull c₀ u, sectionAlpha_derivative_pull c₀ u a.action a.conjugate h,
    sectionAlpha_primitive c₀ u a.action a.conjugate h,?_⟩
  intro n fr s
  simp_rw [a.difference_eq]
  exact conjugate_curvature c₀ u a.action a.conjugate h hp (connectionTwo_induces g H) A₀ D₀
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H) fr s

end GeneratorAction

/-- Theorem 4.17, without harmonicity or a global inducing form. -/
theorem AdaptedCoordinates.RealFormData.conjugate_identity [PreconnectedSpace Y]
    (r : AdaptedCoordinates.RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hm : r.InDomain m) (hl : RelativeLaw g m) (hp : m.Parallel H) (he : Equivariant g m) :
    (GeneratorAction.of_relative (r.relative ha hd) (r.domain hm) hp he).Identity :=
  GeneratorAction.identity _ hl hp

local instance conjIdB : MeasurableSpace B := borel B
local instance conjIdS : MeasurableSpace S := borel S
local instance conjIdBB : BorelSpace B := ⟨rfl⟩
local instance conjIdBS : BorelSpace S := ⟨rfl⟩

/-- The flat-section implication of Theorem 4.17 over a compact
semi-Kähler base, also for a zero-dimensional base. -/
theorem ParallelOperators.section [ConnectedSpace Y] [CompactSpace S]
    (d : ParallelOperators g H θ θbar m)
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (u : SmoothSection B V P.f)
    (hf : Sections.IsFlat u (totalConnection P H θ θbar d.conjugate)) :
    IsHiggsSection P u (RealConnection.quotientDbar P H) θ := by
  let q := d.unified
  obtain ⟨_,⟨_,_,_,_,_,_,sec⟩,_⟩ :=
    (UnifiedCharts.criteria.{u,v,w,z,v,0,0,0} q q.induces q.smooth q.closed ωS hS hd).2
  exact ((sec u).mp hf).1

end NonlinearBKNMorphism.Graphs.Hamiltonian
