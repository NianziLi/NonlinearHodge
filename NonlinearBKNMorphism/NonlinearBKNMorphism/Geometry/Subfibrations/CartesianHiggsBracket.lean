import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHolomorphicAxes
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFields

/-!
# Higgs brackets under a holomorphic base change

The varying coefficients of a pulled-back Higgs field have no
vertical differential. In a mixed bracket there is one additional
term, which cancels in the antiholomorphic projection.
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
local instance ghModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance ghModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance ghSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance ghSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  {s : S} {x : X}

local notation "TX" => TangentBundle IX X
local notation "TC" => TangentBundle IE C

include H in
theorem higgs_axis_smooth (hx : P.f x ∈ (chartAt B s).source) (b : B) :
    ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun y => (⟨y,higgsAxis θ s b y⟩ : TX)) x := by
  have h : SmoothConjugateField P 0 := by
    intro a t _
    constructor <;> change SmoothTangentAt B V (fun y => (0 : RealT B V y)) t <;>
      unfold SmoothTangentAt <;> simp only [map_zero] <;> exact contMDiffAt_const
  let K := totalConnection P H θ 0 h
  have hd := (horizontal_smooth (P := P) (K := K) hx b).sub_section
    (horizontal_smooth (P := P) (K := H) hx b)
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  let v := baseAxis s b (P.f y)
  let w := ((realHiggs P θ).theta y v).val
  change (⟨y,w⟩ : TX) = ⟨y,H.lift y v + (w + 0) - H.lift y v⟩
  rw [add_zero,add_sub_cancel_left]

theorem higgs_axis_vertical (s : S) (b : B) (x : X) :
    realD (B × V) B P.f x (higgsAxis θ s b x) = 0 :=
  ((realHiggs P θ).theta x (baseAxis s b (P.f x))).property

theorem higgs_axis_rotate (hx : P.f x ∈ (chartAt B s).source) (a : B) :
    higgsAxis θ s (Complex.I • a) x = (inducedJ P H).J x (higgsAxis θ s a x) := by
  let v := (realHiggs P θ).theta x (baseAxis s a (P.f x))
  change ((realHiggs P θ).theta x (baseAxis s (Complex.I • a) (P.f x))).val =
    (inducedJ P H).J x v.val
  rw [baseAxis_rotate hx,(realHiggs P θ).linear_I]
  exact ((inducedJ P H).vertical x v).symm

def higgsFamily (s : S) (x : X) : B →ₗ[ℝ] TangentSpace IX x :=
  ((verticalSpace B V P.f x).subtype.comp ((realHiggs P θ).theta x)).comp
    (realD B B (chartAt B s).symm (chartAt B s (P.f x))).toLinearMap

variable (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hb : SmoothConjugateField P θbar) (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
  {r : M}
local notation "L" => connection P p hp H
local notation "φ" => pullHiggs P p hp H θ θbar hb
local notation "u" => movedAxis (B := B) p r s

include hol

theorem higgs_forget {t : Cartesian p P.f} (hs : p t.val.1 ∈ (chartAt B s).source) (a : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (higgsAxis φ r a t) =
      higgsFamily P θ s t.val.2 (u a t.val.1) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine (congrArg Subtype.val
    (pullHiggs_val P p hp H θ θbar hb hol t (baseAxis r a t.val.1))).trans ?_
  change ((realHiggs P θ).theta t.val.2 _).val =
    ((realHiggs P θ).theta t.val.2 (baseAxis s _ (P.f t.val.2))).val
  rw [← t.property,unmove p hp hs]

theorem higgs_brackets {t : Cartesian p P.f} (hr : t.val.1 ∈ (chartAt D r).source)
    (hs : p t.val.1 ∈ (chartAt B s).source) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (mlieBracket IE (higgsAxis φ r a) (higgsAxis φ r b) t) =
      mlieBracket IX (higgsAxis θ s (u a t.val.1)) (higgsAxis θ s (u b t.val.1)) t.val.2 ∧
    realD E (B × V) π₂ t (mlieBracket IE (horizontalAxis L r a) (higgsAxis φ r b) t) =
      higgsAxis θ s (realD D B (u b) t.val.1 (baseAxis r a t.val.1)) t.val.2 +
      mlieBracket IX (horizontalAxis H s (u a t.val.1)) (higgsAxis θ s (u b t.val.1)) t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let h := smooth P p hp
  let A := axisFamily P H s
  let T := higgsFamily P θ s
  let v (c : D) := u c ∘ π₁
  have h₀ : P.f (π₂ t) ∈ (chartAt B s).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact hs
  have k (c : D) : ContMDiffAt IE IS ∞ (v c) t :=
    (movedAxis_smooth p hp hr hs c).comp t (h.left t)
  have e : ∀ᶠ y in 𝓝 t, Global.D E (B × V) π₂ y (horizontalAxis L r a y) =
      A (π₂ y) (v a y) := by
    filter_upwards [((hp.comp h.left) t).continuousAt.eventually
      ((chartAt B s).open_source.eventually_mem hs)] with z hz
    exact axis_forget P p hp H hz a
  have f (c : D) : ∀ᶠ y in 𝓝 t, Global.D E (B × V) π₂ y (higgsAxis φ r c y) =
      T (π₂ y) (v c y) := by
    filter_upwards [((hp.comp h.left) t).continuousAt.eventually
      ((chartAt B s).open_source.eventually_mem hs)] with z hz
    exact higgs_forget P p hp H θ θbar hb hol hz c
  have hq (c : D) := higgs_axis_smooth Q L φ (s := r) (x := t) hr c
  have ht (c : B) := higgs_axis_smooth P H θ h₀ c
  have eq (c : D) (w : E) : Global.D E B (v c) t w =
      realD D B (u c) t.val.1 (realD E D π₁ t w) :=
    DFunLike.congr_fun (mfderiv_comp t
      ((movedAxis_smooth p hp hr hs c).mdifferentiableAt (by simp))
      ((h.left t).mdifferentiableAt (by simp))) w
  have z (c d : D) : Global.D E B (v c) t (higgsAxis φ r d t) = 0 := by
    erw [eq,higgs_axis_vertical Q φ r d t,map_zero]
  constructor
  · have d := pushed_bracket T T (U := higgsAxis φ r a) (V := higgsAxis φ r b)
      h.right (hq a) (hq b) ht ht (k a) (k b) (f a) (f b)
    erw [z,z,map_zero,sub_zero,zero_add] at d
    exact d
  · have m := horizontal_smooth (P := Q) (K := L) (r := r) (x := t) hr a
    have n (c : B) := horizontal_smooth (P := P) (K := H) h₀ c
    have d := pushed_bracket A T (U := horizontalAxis L r a) (V := higgsAxis φ r b)
      h.right m (hq b) n ht (k a) (k b) e (f b)
    have j : realD E D π₁ t (horizontalAxis L r a t) = baseAxis r a t.val.1 :=
      (L).right _ _
    erw [z,map_zero,sub_zero,eq,j] at d
    exact d

theorem mixed_forget {t : Cartesian p P.f} (hr : t.val.1 ∈ (chartAt D r).source)
    (hs : p t.val.1 ∈ (chartAt B s).source) (a b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t
      (mlieBracket IE (horizontalAxis L r a) (higgsAxis φ r b) t +
        (inducedJ Q L).J t (mlieBracket IE (horizontalAxis L r (Complex.I • a)) (higgsAxis φ r b) t)) =
    mlieBracket IX (horizontalAxis H s (u a t.val.1)) (higgsAxis θ s (u b t.val.1)) t.val.2 +
      (inducedJ P H).J t.val.2
        (mlieBracket IX (horizontalAxis H s (Complex.I • u a t.val.1))
          (higgsAxis θ s (u b t.val.1)) t.val.2) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hx : P.f t.val.2 ∈ (chartAt B s).source := by rw [← t.property]; exact hs
  have f (c : D) := (higgs_brackets P p hp H θ θbar hb hol (t := t) hr hs c b).2
  erw [map_add,inducedJ_forget P p hp hol H,f a,f (Complex.I • a),
    movedAxis_deriv_rotate p hp hol hr hs,movedAxis_rotate p hp hol hr hs,
    higgs_axis_rotate P H θ hx,map_add,(inducedJ P H).square]
  abel

end NonlinearBKNMorphism.Subfibrations.Cartesian
