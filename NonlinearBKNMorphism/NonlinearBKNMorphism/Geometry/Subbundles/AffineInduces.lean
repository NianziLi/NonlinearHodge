import NonlinearBKNMorphism.Geometry.Subbundles.AffineLines
import NonlinearBKNMorphism.Examples.ProjectiveTangent

/-!
# Fubini–Study metrics and the connection of the projective bundle

The ordinary formula for the Fubini–Study tensor and the projective
velocity of parallel transport suffice to recover the induced connection.
No mixed curvature identity is assumed.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology


namespace AffineLines

open Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {K : S → Gauge B E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {m : ℕ} (C : AffineLines P m E)

local notation "W₀" => Affine.Model m
local notation "X₀" => B × V

def coord (s : S) (x : X) : X → W₀ := affineChart (C.frame s x) ∘ C.point s

def FubiniStudy (g : FiberwiseKahlerMetric P) : Prop :=
  ∀ x (u v : verticalSpace B V P.f x),
    let q := C.coord (P.f x) x
    g.omegaRel.form x u v =
      (⟪Affine.tangent (q x) (D X₀ W₀ q x u.val),
        Affine.tangent (q x) (D X₀ W₀ q x v.val)⟫_ℂ).im / (Real.pi * scale (q x))

def Parallel (K : S → Gauge B E) (R : RealConnection B V P.f) : Prop :=
  ∀ x a, LineVelocity (C.point (P.f x)) x (-(K (P.f x) 0 a)) (R.lift x a)

variable (hd : ∀ s, DifferentiableAt ℝ (K s) 0) (hu : ∀ s, unitaryAt (K s) 0)

private theorem radial (x : X) (v : verticalSpace B V P.f x) :
    let e := C.frame (P.f x) x
    let q := C.coord (P.f x) x
    let l := C.lift (P.f x) x
    ∃ b : ℂ, ((0 : B),D X₀ E l x v.val) - (0,b • l x) =
      (0,e (Affine.tangent (q x) (D X₀ W₀ q x v.val))) := by
  let e := C.frame (P.f x) x
  let q := C.coord (P.f x) x
  let u := D X₀ W₀ q x v.val
  let A : Gauge B E := fun _ => 0
  refine ⟨lineComponent e A 0 (q x) 0 u,?_⟩
  erw [C.lift_deriv rfl]
  exact corrected_vertical e A (x := 0) (q x) u

include hd hu in
theorem induces (hg : C.FubiniStudy g) (hr : C.Parallel K R) :
    Induces g R (fun x => bilinear (val (C.dual K) x)) where
  alternating x a := (val (C.dual K) x).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1)
    rfl (by decide)
  restricts x u v := by
    let s := P.f x
    let e := C.frame s x
    let q := C.coord s x
    let z := q x
    let l := C.lift s x
    let w (a : verticalSpace B V P.f x) := Affine.tangent z (D X₀ W₀ q x a.val)
    have hw (a : verticalSpace B V P.f x) : ⟪l x,e (w a)⟫_ℂ = 0 :=
      (e.inner_map_map (Affine.representative z) (w a)).trans (tangent_orthogonal z _)
    obtain ⟨a,ha⟩ := C.radial x u
    obtain ⟨b,hb⟩ := C.radial x v
    have hn : l x ≠ 0 := frame_ne_zero e z
    have he := chern_radial (K s) (hd s) hn (0,D X₀ E l x u.val) (0,D X₀ E l x v.val) a b
    erw [ha,hb] at he
    refine (C.dual_eval K (x := x) rfl u.val v.val).trans ?_
    erw [show D X₀ B P.f x u.val = 0 from u.property,
      show D X₀ B P.f x v.val = 0 from v.property]
    refine he.symm.trans ((vertical_fs (K s) (hd s) hn _ _ (hw u) (hw v)).trans ?_)
    have hw' : ‖l x‖ ^ 2 = scale z := by
      change ‖e (Affine.representative z)‖ ^ 2 = _
      rw [e.norm_map,norm_representative]
    rw [hw',e.inner_map_map]
    exact (hg x u v).symm
  orthogonal x a v := by
    let s := P.f x
    let e := C.frame s x
    let q := C.coord s x
    let z := q x
    let l := C.lift s x
    let w := Affine.tangent z (D X₀ W₀ q x v.val)
    have hw : ⟪l x,e w⟫_ℂ = 0 :=
      (e.inner_map_map (Affine.representative z) w).trans (tangent_orthogonal z _)
    have hn : l x ≠ 0 := frame_ne_zero e z
    obtain ⟨b,hb⟩ := C.radial x v
    obtain ⟨c,hc⟩ := (C.ambient K hd hu).tangent (s := s) (x := x) rfl
      (M := -(K s 0 a)) (hr x a)
    have ha : D X₀ B P.f x (R.lift x a) = a := R.right x a
    have ht : (a,D X₀ E l x (R.lift x a)) =
        Subbundles.Projective537.lift (K s) 0 (l x) a - (0,c • l x) :=
      Prod.ext (sub_zero a).symm hc
    have he := chern_radial (K s) (hd s) hn (Subbundles.Projective537.lift (K s) 0 (l x) a)
      (0,D X₀ E l x v.val) c 0
    rw [zero_smul,show ((0 : B),(0 : E)) = (0 : B × E) from rfl,sub_zero] at he
    refine (C.dual_eval K (x := x) rfl (R.lift x a) v.val).trans ?_
    erw [ha,show D X₀ B P.f x v.val = 0 from v.property,ht]
    have he' := chern_radial (K s) (hd s) hn (Subbundles.Projective537.lift (K s) 0 (l x) a)
      (0,D X₀ E l x v.val) 0 b
    erw [hb,zero_smul,show ((0 : B),(0 : E)) = (0 : B × E) from rfl,sub_zero] at he'
    exact he.trans (he'.symm.trans (mixed_zero (K s) (hd s) hn (hu s) a _ hw))

end AffineLines
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
