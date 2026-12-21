import NonlinearBKNMorphism.Geometry.Linearization.MixedTorsion

/-!
# Frame formula for the pullback derivative with torsion

Compute the mixed derivative directly from the original fiber
connection on the coordinate frame.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

namespace FiberConnectionWithTorsion
variable (N : FiberConnectionWithTorsion P)

local instance torsionRank : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V

/-- Read the derivative in the moving frame using the original two
covariant operators. The arbitrary vertical (0,1) component disappears. -/
theorem derivative_read (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (C : ProductChart P V) (hs : s ∈ C.domain u) (a b : B)
    (Z : P.T01 (u.map s)) :
    let E := C.baseFrame (C.in_base hs)
    let f := C.localGraph u
    let t := C.d s
    let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm (E b)
    let σ := fun y => C.higgsLocal θ (E a) (y,f y)
    let η := Sections.dbar P u D s (baseBar b)
    let R := C.frame (x := u.map s) hs
    R (N.derivative D θ C hs a b) =
      -(delta false σ t (E b) - verticalD Γ (C.point u s) (σ t) +
        R (N.cov (u.map s) (C.constant (σ t)) η + N.covBar (u.map s) (C.constant (σ t)) Z)) := by
  let E := C.baseFrame (C.in_base hs)
  let f := C.localGraph u
  let t := C.d s
  let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm (E b)
  let σ := fun y => C.higgsLocal θ (E a) (y,f y)
  let η := Sections.dbar P u D s (baseBar b)
  let R := C.frame (x := u.map s) hs
  have e (v : B) : C.argument (E v) s = v := C.argument_center _ _
  have h₁ : C.constant (σ t) (u.map s) = θ.field (u.map s) a := by
    apply R.injective
    have h := C.restriction θ hs (E a)
    rw [e] at h
    exact (C.frame_constant hs (σ t)).trans h
  have h₂ : C.constant (defect false Γ f (E b) t) (u.map s) = η := by
    apply R.injective
    have h := C.dbar_read D hs (E b)
    rw [e] at h
    exact (C.frame_constant hs _).trans h.symm
  have h₃ := N.symmetric.pullback_formula C hs Γ false (E b) σ Z
  dsimp only at h₃
  rw [h₂] at h₃
  change delta false σ t (E b) - verticalD Γ (C.point u s) (σ t) +
    R (N.cov (u.map s) (C.constant (σ t)) η -
      N.correction (u.map s) η (C.constant (σ t) (u.map s)) +
      N.covBar (u.map s) (C.constant (σ t)) Z) =
        pullbackD false (N.symmetric.symbol C) Γ f (E b) σ t at h₃
  rw [h₁,map_add,map_sub] at h₃
  dsimp only
  rw [derivative,map_sub,ProductChart.derivativeAt]
  rw [LinearEquiv.apply_symm_apply,← h₃,map_add]
  abel

theorem derivative_agrees (A : AlmostConnection P) (hD : Lifting D)
    (θ : AlmostHiggsField P) (C C' : ProductChart P V) (hs : s ∈ C.domain u)
    (hs' : s ∈ C'.domain u) (a b : B) :
    N.derivative D θ C hs a b = N.derivative D θ C' hs' a b := by
  rw [derivative,derivative,C.derivative_agrees C' A hD N.symmetric θ hs hs']

end FiberConnectionWithTorsion
end NonlinearBKNMorphism.Linearization.Curved
