import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-!
# Pullback of the Higgs field, its conjugate and the total connection

The difference of two smooth real connections on the Cartesian bundle
has smooth type components. Along a holomorphic base change the two
components are the individual pullbacks. The argument works at critical
points of the base change as well.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) (hs : SmoothConjugateField P θbar)

local instance pullRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pullBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp
local notation "U" => connection P p hp H
local notation "W" => connection P p hp (totalConnection P H θ θbar hs)

set_option maxHeartbeats 1300000


/-- The holomorphic type component of the pulled displacement. -/
def pullHiggs :
    letI := atlas P p hp
    letI := manifold P p hp
    AlmostHiggsField Q := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ConnectionFields.theta Q U W

/-- The antiholomorphic type component of the pulled displacement. -/
def pullConjugate :
    letI := atlas P p hp
    letI := manifold P p hp
    (t : C) → antiSpace D →ₗ[ℂ] (Q).T10 t := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ConnectionFields.thetaBar Q U W

theorem pullConjugate_smooth :
    letI := atlas P p hp
    letI := manifold P p hp
    SmoothConjugateField Q (pullConjugate P p hp H θ θbar hs) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ConnectionFields.smooth_bar Q U W

/-- The pullback of the sum agrees with the total connection, even before
assuming holomorphicity of the map on the base. -/
theorem pull_totalConnection :
    letI := atlas P p hp
    letI := manifold P p hp
    totalConnection Q U (pullHiggs P p hp H θ θbar hs) (pullConjugate P p hp H θ θbar hs)
      (pullConjugate_smooth P p hp H θ θbar hs) = W := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ConnectionFields.total Q U W


private theorem conjugate_I (x : X) (v : B) :
    realVertical P x (θbar x (baseBar (Complex.I • v))) =
      - P.J x (realVertical P x (θbar x (baseBar v))) := by
  rw [map_smulₛₗ,Complex.conj_I,neg_smul,map_neg,map_smul,← realVertical_I]
  apply Subtype.ext
  exact vr_neg _

private theorem sum_parts (t : C) (v : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    fiberEquiv P p hp t ((realHiggs Q (pullHiggs P p hp H θ θbar hs)).theta t v) +
      fiberEquiv P p hp t (realVertical Q t (pullConjugate P p hp H θ θbar hs t (baseBar v))) =
    (realHiggs P θ).theta t.val.2 (realD D B p t.val.1 v) +
      realVertical P t.val.2 (θbar t.val.2 (baseBar (realD D B p t.val.1 v))) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let φ := pullHiggs P p hp H θ θbar hs
  let ψ := pullConjugate P p hp H θ θbar hs
  have h : (U).lift t v + realShift Q φ ψ t v = (W).lift t v :=
    ConnectionFields.recover Q U W t v
  let L := realD (D × V) (B × V) (forget p P.f) t
  have he : L ((U).lift t v) + L (realShift Q φ ψ t v) = L ((W).lift t v) :=
    (map_add L _ _).symm.trans (congrArg L h)
  have ha := connection_forget P p hp H t v
  have hb := connection_forget P p hp (totalConnection P H θ θbar hs) t v
  unfold L at he
  rw [ha,hb] at he
  let b := realD D B p t.val.1 v
  change (show B × V from H.lift t.val.2 b) + L (realShift Q φ ψ t v) =
    H.lift t.val.2 b + realShift P θ θbar t.val.2 b at he
  apply Subtype.ext
  exact (map_add L (vr (φ.field t v).val) (vr (ψ t (baseBar v)).val)).symm.trans
    (add_left_cancel he)


private theorem separate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c d : E} (hsum : a + b = c + d) (hdiff : a + -b = c + -d) :
    a = c ∧ b = d := by
  have ha : a = c := by
    calc
      a = (1/2 : ℝ) • (a+b + (a + -b)) := by module
      _ = (1/2 : ℝ) • (c+d + (c + -d)) := by rw [hsum,hdiff]
      _ = c := by module
  exact ⟨ha,add_left_cancel ((congrArg (· + b) ha).symm.trans hsum)⟩

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

include hol in
private theorem both_parts (t : C) (v : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    fiberEquiv P p hp t ((realHiggs Q (pullHiggs P p hp H θ θbar hs)).theta t v) =
      (realHiggs P θ).theta t.val.2 (realD D B p t.val.1 v) ∧
    fiberEquiv P p hp t (realVertical Q t (pullConjugate P p hp H θ θbar hs t (baseBar v))) =
      realVertical P t.val.2 (θbar t.val.2 (baseBar (realD D B p t.val.1 v))) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply separate (sum_parts P p hp H θ θbar hs t v)
  have h := sum_parts P p hp H θ θbar hs t (Complex.I • v)
  have hc : realD D B p t.val.1 (Complex.I • v) =
      Complex.I • realD D B p t.val.1 v :=
    complexJ_mfderiv (hol _) ((hp _).mdifferentiableAt (by simp)) v
  have he (w : verticalSpace D V (Q).f t) :
      fiberEquiv P p hp t ((Q).J t w) = P.J t.val.2 (fiberEquiv P p hp t w) :=
    fiberEquiv_complex P p hp t w
  erw [hc,(realHiggs P θ).linear_I,(realHiggs Q _).linear_I,conjugate_I,conjugate_I,
    map_neg (fiberEquiv P p hp t),he,he] at h
  have hi (x : X) : Function.Injective (P.J x) := by
    intro a b e
    have et := congrArg (P.J x) e
    rwa [P.square,P.square,neg_inj] at et
  apply hi t.val.2
  rw [map_add,map_neg,map_add,map_neg]
  exact h


include hol in
theorem pullHiggs_val (t : C) (v : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    fiberEquiv P p hp t ((realHiggs Q (pullHiggs P p hp H θ θbar hs)).theta t v) =
      (realHiggs P θ).theta t.val.2 (realD D B p t.val.1 v) :=
  (both_parts P p hp H θ θbar hs hol t v).1

include hol in
theorem pullConjugate_val (t : C) (v : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    fiberEquiv P p hp t (realVertical Q t (pullConjugate P p hp H θ θbar hs t (baseBar v))) =
      realVertical P t.val.2 (θbar t.val.2 (baseBar (realD D B p t.val.1 v))) :=
  (both_parts P p hp H θ θbar hs hol t v).2


include hol in
/-- For a holomorphic base change the first component depends only on θ. -/
theorem pullHiggs_independent (H' : RealConnection B V P.f)
    (ψ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) (hψ : SmoothConjugateField P ψ) :
    letI := atlas P p hp
    letI := manifold P p hp
    pullHiggs P p hp H θ θbar hs = pullHiggs P p hp H' θ ψ hψ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply realHiggs_injective Q
  have he : (realHiggs Q (pullHiggs P p hp H θ θbar hs)).theta =
      (realHiggs Q (pullHiggs P p hp H' θ ψ hψ)).theta := by
    funext t
    apply LinearMap.ext
    intro v
    apply (fiberEquiv P p hp t).injective
    exact (pullHiggs_val P p hp H θ θbar hs hol t v).trans
      (pullHiggs_val P p hp H' θ ψ hψ hol t v).symm
  generalize realHiggs Q (pullHiggs P p hp H θ θbar hs) = A at he ⊢
  generalize realHiggs Q (pullHiggs P p hp H' θ ψ hψ) = B' at he ⊢
  cases A
  cases B'
  cases he
  rfl

include hol in
/-- Likewise the second component depends only on the original conjugate. -/
theorem pullConjugate_independent (H' : RealConnection B V P.f) (φ : AlmostHiggsField P) :
    letI := atlas P p hp
    letI := manifold P p hp
    pullConjugate P p hp H θ θbar hs = pullConjugate P p hp H' φ θbar hs := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  funext t
  apply LinearMap.ext
  intro a
  obtain ⟨v,rfl⟩ := baseBar_surjective a
  apply realVertical_injective Q t
  apply (fiberEquiv P p hp t).injective
  exact (pullConjugate_val P p hp H θ θbar hs hol t v).trans
    (pullConjugate_val P p hp H' φ θbar hs hol t v).symm


end NonlinearBKNMorphism.Subfibrations.Cartesian

