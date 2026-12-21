import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexSubmersionChart
import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSubmanifold
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitMetric

/-!
# The actual complex fibers of an immersed family

Use the inverse image of a base point, with the complex coordinates of
the submersion. The immersion is required to be holomorphic only on the
vertical tangent spaces. The ambient inducing form supplies the metric.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type d} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    {I : TotalJ P}

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42


variable (F : ImmersedFamily I (B × W) T)

local notation "E" => B × W

/-- The level set with its own complex charted-space instance. -/
def Fiber (s : S) : Type t := {x : T // (P.f ∘ F.u) x = s}

local notation "Level" s => {x : T // (P.f ∘ F.u) x = s}

instance (s : S) : TopologicalSpace (F.Fiber s) := inferInstanceAs (TopologicalSpace (Level s))
instance [T2Space T] (s : S) : T2Space (F.Fiber s) := inferInstanceAs (T2Space (Level s))
instance [SecondCountableTopology T] (s : S) : SecondCountableTopology (F.Fiber s) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => (P.f ∘ F.u) x = s)).secondCountableTopology
instance [MeasurableSpace T] (s : S) : MeasurableSpace (F.Fiber s) :=
  inferInstanceAs (MeasurableSpace (Level s))
instance [MeasurableSpace T] [BorelSpace T] (s : S) : BorelSpace (F.Fiber s) :=
  inferInstanceAs (BorelSpace (Level s))

instance (s : S) : Nonempty (F.Fiber s) := by
  obtain ⟨x,hx⟩ := F.surj s
  exact ⟨(⟨x,hx⟩ : Level s)⟩

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ, B × W) 1 T] in
theorem compactFiber (hp : IsProperMap (P.f ∘ F.u)) (s : S) :
    CompactSpace (F.Fiber s) :=
  isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := s)))

instance [CompactSpace T] (s : S) : CompactSpace (F.Fiber s) :=
  F.compactFiber (P.smooth.comp F.smooth).continuous.isProperMap s

def fiberCoordinates (s : S) : FiberCoordinates B W (P.f ∘ F.u) s := by
  classical
  have lin (x : T) (v : E) : D E B (P.f ∘ F.u) x (Complex.I • v) =
      Complex.I • D E B (P.f ∘ F.u) x v :=
    (F.projection x _).symm.trans
      ((map_smul (F.π x) Complex.I v).trans
        (congrArg (fun b : B => Complex.I • b) (F.projection x v)))
  have onto (x : T) : Function.Surjective (D E B (P.f ∘ F.u) x) := by
    intro b
    obtain ⟨v,hv⟩ := F.onto x b
    exact ⟨v,(F.projection x _).symm.trans hv⟩
  have H (x : Level s) := complex_submersion_chart (P.smooth.comp F.smooth) lin onto x.val
  choose c hm hf hi hd hq hl using H
  refine ⟨c,hm,hf,hi,?_,?_,hl⟩
  · intro x t ht
    rw [← x.property]
    exact hd x t ht
  · intro x t ht
    rw [← x.property]
    exact hq x t ht

instance (s : S) : ChartedSpace W (F.Fiber s) := (F.fiberCoordinates s).charts

instance (s : S) : IsManifold 𝓘(ℂ,W) 1 (F.Fiber s) := (F.fiberCoordinates s).manifold

/-- Inclusion of the level set in the source. -/
def fiberInclusion (s : S) : F.Fiber s → T := (Subtype.val : (Level s) → T)

theorem fiber_smooth (s : S) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (F.fiberInclusion s) := (F.fiberCoordinates s).smooth

theorem fiber_vertical (s : S) (y : F.Fiber s) (v : W) :
    F.π (F.fiberInclusion s y) (D W E (F.fiberInclusion s) y v) = 0 := by
  have he : (P.f ∘ F.u) ∘ F.fiberInclusion s = fun _ => s :=
    funext fun y => (show Level s from y).property
  have d := mfderiv_comp y (((P.smooth.comp F.smooth) _).mdifferentiableAt (by simp))
    (((F.fiber_smooth s) y).mdifferentiableAt (by simp))
  rw [he, mfderiv_const] at d
  exact (F.projection _ _).trans (DFunLike.congr_fun d v).symm

theorem fiber_hol (s : S) (y : F.Fiber s) (v : W) :
    D W E (F.fiberInclusion s) y (Complex.I • v) =
      Complex.I • D W E (F.fiberInclusion s) y v :=
  (F.fiberCoordinates s).hol y v

theorem fiber_injective (s : S) (y : F.Fiber s) :
    Function.Injective (D W E (F.fiberInclusion s) y) := (F.fiberCoordinates s).injective y

variable {Ω : Subfibrations.TwoForm (B × V) X}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (res : ∀ (x : X) (v w : verticalSpace B V P.f x),
      bilinear (Global.val Ω x) v.val w.val = ((m x).form v w).im)


variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    (ind : Induces g R (fun x => bilinear (val Ω x))) (hΩ : SmoothTwo Ω)

include res hΩ in
theorem fiber_hermitian (s : S) :
    Subfibrations.Hermitian (baseComplex W (F.Fiber s))
      (pullTwo W (F.fiberInclusion s) (pullTwo E F.u Ω)) := by
  refine ⟨SmoothTwo.pull (F.fiber_smooth s) (SmoothTwo.pull F.smooth hΩ),?_,?_⟩
  · intro y
    let x := F.fiberInclusion s y
    let A := D W E (F.fiberInclusion s) y
    change ∀ v w : W, val (pullTwo W (F.fiberInclusion s) (pullTwo E F.u Ω)) y
      ![Complex.I • v,Complex.I • w] =
        val (pullTwo W (F.fiberInclusion s) (pullTwo E F.u Ω)) y ![v,w]
    intro v w
    let Z (v : W) : verticalSpace B V P.f (F.u x) :=
      ⟨F.du x (A v), (F.project _ _).trans (F.fiber_vertical s y v)⟩
    have ei (v : W) : F.du x (Complex.I • A v) = (P.J (F.u x) (Z v)).val :=
      (F.hol x _ (F.fiber_vertical s y v)).trans (I.vertical _ (Z v))
    rw [val_pull, val_pull (F.fiberInclusion s), F.fiber_hol,F.fiber_hol,val_pull,val_pull]
    let M := bilinear (val Ω (F.u x))
    change M (F.du x (Complex.I • A v)) (F.du x (Complex.I • A w)) =
      M (Z v).val (Z w).val
    rw [ei,ei]
    unfold M
    rw [res,res,(m _).linear_I,(m _).symm (P.J _ _) _,(m _).linear_I,
      star_mul,← (m _).symm,← mul_assoc]
    simp
  · rintro ⟨y,v⟩ hv
    let a : W := v
    change 0 < val (pullTwo W (F.fiberInclusion s) (pullTwo E F.u Ω)) y ![a,Complex.I • a]
    rw [val_pull,F.fiber_hol]
    exact F.pull_positive res _ _ (F.fiber_vertical s y a)
      (fun h => hv (F.fiber_injective s y (h.trans (map_zero _).symm)))

/-- The complex fiber with its actual restricted form and no chosen
parametrization. -/
def slice (s : S) : FiberSlice W (F.Fiber s) (P.f ∘ F.u) s (pullTwo E F.u Ω) where
  e := Equiv.refl _
  smooth := F.fiber_smooth s
  positive := F.fiber_hermitian res hΩ s

theorem slice_hol (s : S) (y : F.Fiber s) (v : W) :
    D W E (F.slice res hΩ s).incl y (Complex.I • v) =
      Complex.I • D W E (F.slice res hΩ s).incl y v := F.fiber_hol s y v

def slice_of_induces (s : S) : FiberSlice W (F.Fiber s) (P.f ∘ F.u) s (pullTwo E F.u Ω) :=
  F.slice (m := fiberHermitian P g)
    (fun x a b => (ind.restricts x a b).trans (fiberHermitian_im P g x a b).symm) hΩ s

theorem slice_of_induces_hol (s : S) (y : F.Fiber s) (v : W) :
    D W E (F.slice_of_induces ind hΩ s).incl y (Complex.I • v) =
      Complex.I • D W E (F.slice_of_induces ind hΩ s).incl y v := F.fiber_hol s y v

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
