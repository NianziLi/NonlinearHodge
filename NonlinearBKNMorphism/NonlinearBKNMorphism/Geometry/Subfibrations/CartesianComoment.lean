import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentGeometry

/-!
# The comoment of a Cartesian bundle

The comoment is evaluated on the pushforward of a field along the
whole fiber, retaining its normalization as well as its differential.
The curvature domain and the base correction pull back even at
critical points of the base map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance cmomModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cmomModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cmomSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cmomSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


variable (m : FiberComoment B V P.f)

/-- Inclusion of an old fiber into the cartesian square. -/
def onFiber (y : M) {s : S} (hy : p y = s) (x : {x : X // P.f x = s}) :
    {t : C // π₁ t = y} :=
  ⟨⟨(y,x.val),hy.trans x.property.symm⟩,rfl⟩

/-- Transport a whole vector field, using the actual differential of the
second projection at every point. -/
def pushField (hp : ContMDiff IM IS ∞ p) (y : M) {s : S} (hy : p y = s) :
    ({t : C // π₁ t = y} → E) →ₗ[ℝ] ({x : X // P.f x = s} → B × V) := by
  let _ := atlas P p hp
  refine { toFun := fun W x => realD E (B × V) π₂ (onFiber P p y hy x).val
             (W (onFiber P p y hy x))
           map_add' := ?_
           map_smul' := ?_ }
  · intro U V
    funext x
    exact map_add _ _ _
  · intro c U
    funext x
    exact map_smul (realD E (B × V) π₂ (onFiber P p y hy x).val) c (U _)

def comomentSpace (hp : ContMDiff IM IS ∞ p) (y : M) :
    Submodule ℝ ({t : C // π₁ t = y} → E) := by
  let _ := atlas P p hp
  refine
    { carrier := {W | (∀ t, realD E D π₁ t.val (W t) = 0) ∧
        ∀ s (hy : p y = s), pushField P p hp y hy W ∈ m.space s}
      zero_mem' := ?_
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro U V h k
    exact ⟨fun t => by rw [Pi.add_apply,map_add,h.1,k.1,zero_add],
      fun s hy => by rw [map_add]; exact (m.space s).add_mem (h.2 s hy) (k.2 s hy)⟩
  · exact ⟨fun t => map_zero _, fun s hy => by rw [map_zero]; exact (m.space s).zero_mem⟩
  · intro c U h
    exact ⟨fun t => by rw [Pi.smul_apply,map_smul,h.1,smul_zero],
      fun s hy => by rw [map_smul]; exact (m.space s).smul_mem c (h.2 s hy)⟩

def comoment (hp : ContMDiff IM IS ∞ p) :
    letI := atlas P p hp
    FiberComoment D V π₁ := by
  let _ := atlas P p hp
  refine ⟨comomentSpace P p m hp,fun _ _ h => h.1,fun t => ?_⟩
  exact (m.μ t.val.2).comp
    ((pushField P p hp t.val.1 t.property).restrict (fun _ h => h.2 _ t.property))

local notation "μ" => comoment P p m hp

omit [T2Space M] [SecondCountableTopology M] in
theorem comoment_at (t : C) :
    letI := atlas P p hp
    ∀ W : (μ).space t.val.1,
    (μ).μ t W = m.μ t.val.2 ⟨pushField P p hp t.val.1 t.property W.val,
      W.property.2 _ t.property⟩ := by
  let _ := atlas P p hp
  intro W
  rfl

variable (H : RealConnection B V P.f)
local notation "L" => connection P p hp H

theorem curvature_at (y : M) {s : S} (hy : p y = s) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    pushField P p hp y hy (FiberComoment.along π₁ (curvatureAxis L y a b) y) =
      FiberComoment.along P.f (curvatureAxis H s (realD D B p y a) (realD D B p y b)) s := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  subst s
  have e (a : D) : movedAxis (B := B) p y (p y) a y = realD D B p y a := by
    rw [movedAxis_eq p hp (mem_chart_source _ _)]
    have hk : baseAxis y a y = a := by
      have k := GeometricData.center_axis y a
      rw [show axisCoord y a = a from Associated.chart_self _ _] at k
      exact k
    rw [hk]
    exact Associated.chart_self _ _
  funext x
  have k := curvature_forget P p hp H (t := (onFiber P p y rfl x).val)
    (r := y) (s := p y) (mem_chart_source D y) (mem_chart_source B (p y)) a b
  change realD E (B × V) π₂ _ _ =
    curvatureAxis H (p y) (movedAxis (B := B) p y (p y) a y)
      (movedAxis (B := B) p y (p y) b y) x.val at k
  rw [e,e] at k
  exact k

theorem comoment_curvature (h : CurvatureInDomain H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    CurvatureInDomain (P := Q) L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y a b
  constructor
  · intro t
    exact curvature_vertical_at Q L (s := y) (x := t.val)
      (by change π₁ t.val ∈ _; rw [t.property]; exact mem_chart_source _ _) a b
  · intro s hy
    erw [curvature_at P p hp H y hy]
    exact h s _ _

theorem comoment_value (h : CurvatureInDomain H m) (t : C) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).value (curvatureAxis L t.val.1 a b) t =
      m.value (curvatureAxis H (P.f t.val.2) (realD D B p t.val.1 a)
        (realD D B p t.val.1 b)) t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  erw [FiberComoment.value_eq _ _ (comoment_curvature P p hp m H h t.val.1 a b),
    FiberComoment.value_eq _ _ (h _ _ _)]
  exact congrArg (m.μ t.val.2) (Subtype.ext (curvature_at P p hp H t.val.1 t.property a b))

theorem correction_pull (h : CurvatureInDomain H m)
    {Ω : TwoForm (B × V) X} {ζ : TwoForm B S} (hz : BaseCorrection (P := P) H m Ω ζ) :
    letI := atlas P p hp
    letI := manifold P p hp
    BaseCorrection (P := Q) L μ (pullTwo E π₂ Ω) (pullTwo D p ζ) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro t a b
  change pullTwo E π₂ Ω t ![(L).lift t a,(L).lift t b] +
    (μ).value (curvatureAxis L t.val.1 a b) t = pullTwo D p ζ t.val.1 ![a,b]
  erw [pullTwo_apply,pullTwo_apply,comoment_value P p hp m H h]
  change Ω t.val.2 ![realD E (B × V) π₂ t ((L).lift t a),
    realD E (B × V) π₂ t ((L).lift t b)] + _ =
    ζ (p t.val.1) ![realD D B p t.val.1 a,realD D B p t.val.1 b]
  rw [connection_forget,connection_forget,t.property]
  exact hz _ _ _

end NonlinearBKNMorphism.Subfibrations.Cartesian
