import NonlinearBKNMorphism.Geometry.Linearization.MixedTensor

/-!
# The mixed identity from a fiber connection with torsion

The torsion tensor of the (1,0) component can be nonzero. Subtracting
half the torsion gives the auxiliary symmetric derivative. This changes
the pullback derivative and the linearized Higgs field by exactly the
same term when evaluated on the antiholomorphic section differential.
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

/-- A fiber connection with its (1,0) torsion tensor. The skew identity
and the scalar-function formula specify ordinary tensorial torsion. -/
structure FiberConnectionWithTorsion (P : ComplexFiberBundleOver B V X S Y) where
  cov : ∀ x, ((y : X) → P.T10 y) → P.T10 x →ₗ[ℂ] P.T10 x
  torsion : FiberConnection.ChangeTensor P
  skew : ∀ x v w, torsion x v w = -torsion x w v
  bracket : ∀ x (Z U : (y : X) → P.T10 y),
    SmoothComplexAt B V (fun y => (Z y).val) x →
    SmoothComplexAt B V (fun y => (U y).val) x →
    ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
      tangentAction B V x
        (cov x U (Z x) - cov x Z (U x) - torsion x (Z x) (U x)).val g =
        tangentAction B V x (Z x).val (fieldAction B V (fun y => (U y).val) g) -
        tangentAction B V x (U x).val (fieldAction B V (fun y => (Z y).val) g)
  covBar : ∀ x, ((y : X) → P.T10 y) → P.T01 x →ₗ[ℂ] P.T10 x
  dolbeault : ∀ x (Z : (y : X) → P.T01 y) (U : (y : X) → P.T10 y),
    SmoothComplexAt B V (fun y => (Z y).val) x →
    SmoothComplexAt B V (fun y => (U y).val) x →
    ∃ R : P.T01 x, ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
      tangentAction B V x (covBar x U (Z x)).val g + tangentAction B V x R.val g =
        tangentAction B V x (Z x).val (fieldAction B V (fun y => (U y).val) g) -
        tangentAction B V x (U x).val (fieldAction B V (fun y => (Z y).val) g)

namespace FiberConnectionWithTorsion
variable (N : FiberConnectionWithTorsion P)

def correction : FiberConnection.ChangeTensor P := fun x => (2 : ℂ)⁻¹ • N.torsion x

def symmetric : FiberConnection P where
  cov x U := N.cov x U - (N.correction x).flip (U x)
  torsion x Z U hZ hU g hg := by
    have h : (N.cov x U - (N.correction x).flip (U x)) (Z x) -
        (N.cov x Z - (N.correction x).flip (Z x)) (U x) =
        N.cov x U (Z x) - N.cov x Z (U x) - N.torsion x (Z x) (U x) := by
      change N.cov x U (Z x) - (2 : ℂ)⁻¹ • N.torsion x (Z x) (U x) -
        (N.cov x Z (U x) - (2 : ℂ)⁻¹ • N.torsion x (U x) (Z x)) = _
      rw [N.skew x (U x) (Z x)]
      module
    rw [h]
    exact N.bracket x Z U hZ hU g hg
  covBar := N.covBar
  dolbeault := N.dolbeault

/-- The linearization uses the given covariant derivative. -/
def jet (θ : AlmostHiggsField P) (x : X) (a : B) : Module.End ℂ (P.T10 x) :=
  let C := (product_at P x).choose
  let h := (product_at P x).choose_spec
  N.cov x (C.contracted θ (C.baseFrame (C.over _ h).1 a))

theorem jet_eq (θ : AlmostHiggsField P) (x : X) (a : B) :
    N.jet θ x a = N.symmetric.higgsJet θ x a + (N.correction x).flip (θ.field x a) := by
  let C := (product_at P x).choose
  have h : x ∈ C.c.source := (product_at P x).choose_spec
  let Z := C.contracted θ (C.baseFrame (C.over _ h).1 a)
  have he : Z x = θ.field x a := congrArg (θ.field x) (C.argument_center _ a)
  change N.cov x Z = (N.cov x Z - (N.correction x).flip (Z x)) +
    (N.correction x).flip (θ.field x a)
  rw [he,sub_add_cancel]

def linearized (hθ : RelativeField θ) (x : X) : B →ₗ[ℂ] Module.End ℂ (P.T10 x) :=
  N.symmetric.linearized hθ x + (N.correction x).flip.comp (θ.field x)

theorem linearized_apply (hθ : RelativeField θ) (x : X) (a : B) :
    N.linearized hθ x a = N.jet θ x a := (N.jet_eq θ x a).symm

/-- The difference of the two pullback derivatives is the correction
tensor evaluated on the vertical component of the differential of u.
The type order contributes the minus sign. -/
def derivative (D : QuotientDbar P) (θ : AlmostHiggsField P) (C : ProductChart P V)
    (hs : s ∈ C.domain u) (a b : B) : P.T10 (u.map s) :=
  C.derivativeAt D N.symmetric θ hs a b -
    N.correction (u.map s) (Sections.dbar P u D s (baseBar b)) (θ.field (u.map s) a)

theorem mixed (A : AlmostConnection P) (hD : Lifting D) (hθ : RelativeField θ)
    (C : ProductChart P V) (hs : s ∈ C.domain u) (a b : B) :
    N.derivative D θ C hs a b +
      N.linearized hθ (u.map s) a (Sections.dbar P u D s (baseBar b)) =
    PseudoCurvature.mixed u A hD hθ s a b := by
  rw [← PseudoCurvature.mixed_section u A hD hθ N.symmetric C hs]
  unfold derivative linearized
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.flip_apply]
  abel

end FiberConnectionWithTorsion
end NonlinearBKNMorphism.Linearization.Curved
