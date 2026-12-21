import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianMap
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCoefficients
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFields

/-!
# Curvature and the two mixed pseudo-curvatures under change of base

We first obtain the transformation laws for the actual horizontal and
Higgs coefficients in the lifted adapted charts. The local product
chain rule then gives the tensors, including at branch points.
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
  (H : RealConnection B V P.f)

local instance tensorRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance tensorBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "Q" => bundle P p hp

open Set Filter TopologicalSpace Graphs.Hamiltonian Coupling.LocalField
open Graphs.Hamiltonian.GeometricData (lifts)
open Coupling.Global (baseAxis)

local notation "F" => D × V
local notation "E" => B × V
local notation "IM" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,B)
local notation "IX" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,F)

set_option maxHeartbeats 1500000

namespace PullFamily

universe j

variable {H} (t : Cartesian p P.f) {O : Opens (B × V)} {ι : Type j}
  (q : AdaptedCoordinates (P := P) H t.val.2 O ι)



open Linearization Products NzLean.DifferentialGeometry.Lemma232
open private HolomorphicAxes.curvature_germ HolomorphicAxes.partial_derivatives
  from NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

variable (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hs : SmoothConjugateField P θbar)
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "c₁" => adapted P p hp t q
local notation "φ₁" => pullHiggs P p hp H θ θbar hs
local notation "ψ₁" => pullConjugate P p hp H θ θbar hs
local notation "K₁" => totalConnection P H θ θbar hs
local notation "π₀" => baseMap (D := D) P p t

include hol in
theorem horizontal_change (K : RealConnection B V P.f) (i : ι)
    {r : F} (hr : r ∈ region (D := D) P p t O) (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    (c₁).fiberComponent (lifts (P := Q) (connection P p hp K) ((Q).f t)) i r b =
      q.fiberComponent (lifts (P := P) K (P.f t.val.2)) i (param P p t r)
        (fderiv ℂ π₀ r.1 b) := by
  rw [← transported_eq P p hp t hol hr b]
  exact push_lifts P p hp t q K i hr b

include hol in
theorem generator_change (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    (c₁).generatorPart φ₁ ψ₁ i r b =
      q.generatorPart θ θbar i (param P p t r) (fderiv ℂ π₀ r.1 b) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have h := (c₁).relative_generator_formula (K := connection P p hp K₁)
    (θ := φ₁) (θbar := ψ₁) (ConnectionFields.recover Q (connection P p hp H)
      (connection P p hp K₁)) i r hr b
  have h' := q.relative_generator_formula (K := K₁) (θ := θ) (θbar := θbar)
    (fun _ _ => rfl) i (param P p t r) hr.2.2 (fderiv ℂ π₀ r.1 b)
  rw [h,h']
  unfold AdaptedCoordinates.horizontalPart
  rw [horizontal_change P p hp t q hol H i hr, horizontal_change P p hp t q hol K₁ i hr,
    map_smul]


include hol in
/-- Each type coefficient transforms by the complex differential of π. -/
theorem coefficients_change (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O)
    (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    let A := (c₁).coefficients φ₁ ψ₁ i
    let L := (q.coefficients θ θbar i).pullback π₀
    (∀ a, A.total a r b = L.total a r b) ∧
    A.dbar r b = L.dbar r b ∧ A.theta r b = L.theta r b ∧
    (c₁).partialPart i r b = pull π₀ (q.partialPart i) r b ∧
    (c₁).thetaBarPart φ₁ ψ₁ i r b = pull π₀ (q.thetaBarPart θ θbar i) r b := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let J := fderiv ℂ π₀ r.1
  let h := (2 : ℝ)⁻¹
  let d := (c₁).horizontalPart i r
  let g := (c₁).generatorPart φ₁ ψ₁ i r
  let a := q.horizontalPart i (param P p t r)
  let e := q.generatorPart θ θbar i (param P p t r)
  have hd (v : D) : d v = a (J v) := horizontal_change P p hp t q hol H i hr v
  have hg (v : D) : g v = e (J v) := generator_change P p hp t q θ θbar hs hol i hr v
  have he₁ : plusPart d b = plusPart a (J b) := by
    change h • (d b - Complex.I • d (Complex.I • b)) = _
    rw [hd,hd,map_smul]
    rfl
  have he₂ : minusPart d b = minusPart a (J b) := by
    change h • (d b + Complex.I • d (Complex.I • b)) = _
    rw [hd,hd,map_smul]
    rfl
  have he₃ : linearPart g b = linearPart e (J b) := by
    change g b - Complex.I • g (Complex.I • b) = _
    rw [hg,hg,map_smul]
    rfl
  have he₄ : antiPart g b = antiPart e (J b) := by
    change g b + Complex.I • g (Complex.I • b) = _
    rw [hg,hg,map_smul]
    rfl
  refine ⟨?_,he₂,he₃,he₁,congrArg Neg.neg he₄⟩
  intro p'
  cases p'
  · exact congrArg₂ (· + ·) he₂ (congrArg Neg.neg he₄)
  · exact congrArg₂ (· + ·) he₁ he₃


include hol in
/-- In these transported charts the full curvature F and the three type
components of G for the double-prime operator are literal tensor pullbacks. -/
theorem pull_tensors (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) (v w : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    ((c₁).coefficients φ₁ ψ₁ i).tensors r.1 r.2 v w =
      (q.coefficients θ θbar i).tensors (π₀ r.1) r.2
        (fderiv ℂ π₀ r.1 v) (fderiv ℂ π₀ r.1 w) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let A := (c₁).coefficients φ₁ ψ₁ i
  let B₁ := q.coefficients θ θbar i
  let L := B₁.pullback π₀
  have hπ := baseMap_regular P p t hol hr
  have hreg : B₁.Regular (π₀ r.1) r.2 :=
    q.coefficients_regular θ θbar hs i (t := param P p t r) hr.2.2
  refine Eq.trans (b := L.tensors r.1 r.2 v w) ?_ (B₁.pull_tensors hπ hreg v w)
  have hn : ∀ᶠ y in 𝓝 r, y ∈ region (D := D) P p t O :=
    (regionOpens P p t hp O).isOpen.eventually_mem hr
  have hT (b : Bool) (d : D) : (fun y => A.total b y d) =ᶠ[𝓝 r] (fun y => L.total b y d) :=
    hn.mono fun _ h => (coefficients_change P p hp t q θ θbar hs hol i h d).1 b
  have hD (d : D) : (fun y => A.dbar y d) =ᶠ[𝓝 r] (fun y => L.dbar y d) :=
    hn.mono fun _ h => (coefficients_change P p hp t q θ θbar hs hol i h d).2.1
  have hθ (d : D) : (fun y => A.theta y d) =ᶠ[𝓝 r] (fun y => L.theta y d) :=
    hn.mono fun _ h => (coefficients_change P p hp t q θ θbar hs hol i h d).2.2.1
  exact Prod.ext (funext fun b => funext fun c => (HolomorphicAxes.curvature_germ v w b c (hT b v) (hT c w)).1)
    (Prod.ext (HolomorphicAxes.curvature_germ v w false false (hD v) (hD w)).1
      (Prod.ext (HolomorphicAxes.curvature_germ v w true false (hθ v) (hD w)).2.1
        (HolomorphicAxes.curvature_germ v w true true (hθ v) (hθ w)).2.2))

/-- The mixed coefficient for the prime operator in holomorphic-first order. -/
def mixedPrime {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (Γ η : A × V → A →L[ℝ] V) (y : A × V) (v w : A) : V :=
  delta true (fun x => η (x,y.2) w) y.1 v +
    fieldBracket (fun z => Γ (y.1,z) v) (fun z => η (y.1,z) w) y.2

include hol in
/-- The same pullback law for G of the prime operator. -/
theorem pull_mixedPrime (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) (v w : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    mixedPrime ((c₁).partialPart i) ((c₁).thetaBarPart φ₁ ψ₁ i) r v w =
      mixedPrime (q.partialPart i) (q.thetaBarPart θ θbar i) (param P p t r)
        (fderiv ℂ π₀ r.1 v) (fderiv ℂ π₀ r.1 w) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let Γ := q.partialPart i
  let η := q.thetaBarPart θ θbar i
  have hπ := baseMap_regular P p t hol hr
  obtain ⟨hpure,hd⟩ := q.thetaBar_regular θ θbar hs i (t := param P p t r) hr.2.2
  have hu := Products.pull_mixedPrime (π := π₀) (A := Γ) (C := η) (z := r.2) hπ hd hpure v w
  have hn : ∀ᶠ y in 𝓝 r, y ∈ region (D := D) P p t O :=
    (regionOpens P p t hp O).isOpen.eventually_mem hr
  have ha : (fun y => (c₁).partialPart i y v) =ᶠ[𝓝 r] (fun y => pull π₀ Γ y v) :=
    hn.mono fun _ h => (coefficients_change P p hp t q θ θbar hs hol i h v).2.2.2.1
  have he : (fun y => (c₁).thetaBarPart φ₁ ψ₁ i y w) =ᶠ[𝓝 r] (fun y => pull π₀ η y w) :=
    hn.mono fun _ h => (coefficients_change P p hp t q θ θbar hs hol i h w).2.2.2.2
  refine Eq.trans ?_ hu
  exact congrArg₂ (· + ·)
    (by unfold delta; rw [(HolomorphicAxes.partial_derivatives he).1])
    (HolomorphicAxes.curvature_germ v w true false ha he).2.2

include hol in
theorem pull_harmonic (h : q.Harmonic θ θbar) :
    letI := atlas P p hp
    letI := manifold P p hp
    (c₁).Harmonic φ₁ ψ₁ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro i r hr v w
  have hy : r ∈ region (D := D) P p t O := hr
  exact (pull_tensors P p hp t q θ θbar hs hol i hy v w).trans
    (h i (param P p t r) hy.2.2 _ _)


end PullFamily

end NonlinearBKNMorphism.Subfibrations.Cartesian

