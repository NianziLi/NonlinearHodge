import NonlinearBKNMorphism.Geometry.Linearization.HiggsWedge

/-!
# The first vertical jet and its short exact sequence

A reference covariant derivative encodes a first jet by a pair. In a
holomorphic frame one must subtract the Christoffel term to get the
ordinary derivative. Arbitrary linear splittings are compared on the
underlying intrinsic vertical tangent spaces.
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

namespace NonlinearBKNMorphism.Linearization.Curved.VerticalJet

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

local notation "J" => V × (V →L[ℂ] V)
local notation "End" => Module.End ℂ

local instance jetDimension : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

/-- In a connection splitting the two entries of a jet are the value
and the covariant derivative. -/
abbrev Fiber (P : ComplexFiberBundleOver B V X S Y) (x : X) :=
  P.T10 x × End (P.T10 x)

def includeEnd (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    End (P.T10 x) →ₗ[ℂ] Fiber P x := LinearMap.inr ℂ _ _

def project (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    Fiber P x →ₗ[ℂ] P.T10 x := LinearMap.fst ℂ _ _

def split (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    Fiber P x →ₗ[ℂ] End (P.T10 x) := LinearMap.snd ℂ _ _

theorem exact_sequence (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    Function.Injective (includeEnd P x) ∧
    LinearMap.range (includeEnd P x) = LinearMap.ker (project P x) ∧
    Function.Surjective (project P x) ∧ Function.LeftInverse (split P x) (includeEnd P x) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h,?_,fun a => ⟨(a,0),rfl⟩,fun _ => rfl⟩
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · rintro ⟨A,rfl⟩
    rfl
  · exact fun h => ⟨z.2,Prod.ext h.symm rfl⟩

/-- At a zero of the underlying field the jet lies canonically in
the injected endomorphism space, independently of the splitting. -/
theorem splitting_at_zero {z : Fiber P x} (hz : project P x z = 0)
    {r : Fiber P x →ₗ[ℂ] End (P.T10 x)} (hr : Function.LeftInverse r (includeEnd P x)) :
    r z = split P x z := by
  have e : includeEnd P x z.2 = z := Prod.ext hz.symm rfl
  exact (congrArg r e.symm).trans (hr z.2)

theorem splitting_change (z : Fiber P x)
    {r : Fiber P x →ₗ[ℂ] End (P.T10 x)} (hr : Function.LeftInverse r (includeEnd P x)) :
    r z - split P x z = r (project P x z,0) := by
  have h : (project P x z,0) + includeEnd P x z.2 = z := Prod.ext (add_zero _) (zero_add _)
  exact sub_eq_iff_eq_add.mpr ((congrArg r h.symm).trans
    ((map_add r _ _).trans (congrArg (r (project P x z,0) + ·) (hr z.2))))

variable (N : FiberConnection P)

/-- First jet of the given fiber vector field. -/
def ofHiggs (θ : AlmostHiggsField P) (x : X) (a : B) : Fiber P x :=
  (θ.field x a,N.higgsJet θ x a)

theorem section_value (θ : AlmostHiggsField P) (u : SmoothSection B V P.f) (s : S) (a : B) :
    project P (u.map s) (ofHiggs N θ (u.map s) a) = higgsRestriction P u θ s a := rfl

theorem section_split (hθ : RelativeField θ) (u : SmoothSection B V P.f) (s : S) (a : B) :
    split P (u.map s) (ofHiggs N θ (u.map s) a) = N.linearized hθ (u.map s) a := rfl

theorem section_independent (hθ : RelativeField θ) (u : SmoothSection B V P.f)
    (s : S) (a : B) (hz : higgsRestriction P u θ s a = 0)
    {r : Fiber P (u.map s) →ₗ[ℂ] End (P.T10 (u.map s))}
    (hr : Function.LeftInverse r (includeEnd P (u.map s))) :
    r (ofHiggs N θ (u.map s) a) = N.linearized hθ (u.map s) a :=
  splitting_at_zero (z := ofHiggs N θ (u.map s) a) hz hr

variable (C : ProductChart P V)

/-- Jet frame. The second component is the ordinary derivative of
the field's coefficient, without any connection term. -/
def frame (hx : x ∈ C.c.source) : Fiber P x ≃ₗ[ℂ] J :=
  let e := C.frame hx
  let M := N.symbol C (C.c x)
  { toFun := fun z => (e z.1,
      (e.toLinearMap.comp (z.2.comp e.symm.toLinearMap)).toContinuousLinearMap - M.flip (e z.1))
    invFun := fun w => (e.symm w.1,e.symm.toLinearMap.comp
      ((w.2 + M.flip w.1).toLinearMap.comp e.toLinearMap))
    map_add' := by
      intro z w
      apply Prod.ext
      · exact map_add e _ _
      · apply ContinuousLinearMap.ext
        intro a
        change e ((z.2 + w.2) (e.symm a)) - M a (e (z.1 + w.1)) =
          e (z.2 (e.symm a)) - M a (e z.1) + (e (w.2 (e.symm a)) - M a (e w.1))
        rw [LinearMap.add_apply,map_add,map_add,map_add]
        abel
    map_smul' := by
      intro r z
      apply Prod.ext
      · exact map_smul e _ _
      · apply ContinuousLinearMap.ext
        intro a
        change e ((r • z.2) (e.symm a)) - M a (e (r • z.1)) =
          r • (e (z.2 (e.symm a)) - M a (e z.1))
        rw [LinearMap.smul_apply,map_smul,map_smul,map_smul,smul_sub]
    left_inv := by
      intro z
      apply Prod.ext
      · exact e.symm_apply_apply _
      · apply LinearMap.ext
        intro v
        change e.symm ((e (z.2 (e.symm (e v))) - M (e v) (e z.1)) + M (e v) (e z.1)) = _
        rw [sub_add_cancel,e.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      intro w
      apply Prod.ext
      · exact e.apply_symm_apply _
      · apply ContinuousLinearMap.ext
        intro a
        change e (e.symm ((w.2 + M.flip w.1) (e (e.symm a)))) - M a (e (e.symm w.1)) = _
        rw [e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,add_apply]
        exact add_sub_cancel_right _ _ }

theorem frame_value (hx : x ∈ C.c.source) (z : Fiber P x) :
    (frame N C hx z).1 = C.frame hx (project P x z) := rfl

theorem frame_derivative (hx : x ∈ C.c.source) (z : Fiber P x) (a : P.T10 x) :
    (frame N C hx z).2 (C.frame hx a) =
      C.frame hx (z.2 a) - N.symbol C (C.c x) (C.frame hx a) (C.frame hx z.1) := by
  let e := C.frame hx
  change e (z.2 (e.symm (e a))) - _ = _
  rw [e.symm_apply_apply]
  rfl

theorem frame_ofHiggs (hθ : RelativeField θ) (hx : x ∈ C.c.source) (a : B) :
    frame N C hx (ofHiggs N θ x (C.argument a (P.f x))) =
      (C.higgsLocal θ a (C.c x),verticalD (C.higgsLocal θ a) (C.c x)) := by
  have e : C.frame hx (θ.field x (C.argument a (P.f x))) = C.higgsLocal θ a (C.c x) :=
    (C.components_frame (C.contracted θ a) hx).symm
  apply Prod.ext
  · exact e
  · apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (C.frame hx).surjective v
    rw [frame_derivative]
    change C.frame hx (N.higgsJet θ x (C.argument a (P.f x)) u) -
      N.symbol C (C.c x) (C.frame hx u) (C.frame hx (θ.field x (C.argument a (P.f x)))) = _
    rw [N.jet_frame hθ C hx,e,add_sub_cancel_right]

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
