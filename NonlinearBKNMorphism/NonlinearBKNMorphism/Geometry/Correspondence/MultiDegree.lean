import NonlinearBKNMorphism.Geometry.Correspondence.MultiGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedExterior

/-!
# Exterior degree for a lift through a holomorphic map

The corrected two-form is precisely the difference of the two pullbacks,
even at branch points. In degree zero along the fibers there is no
tangential correction to the exterior integral.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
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
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace HolomorphicLift

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : HolomorphicLift I D T) (d : FactorData I θ H m e Ω ζ L)
    {n : ℕ}

local notation "J" => F.jet θ H e


def pair (x : T) (v : D) : LiftPair (F.Space x) (RealT B V (F.u x)) where
  V := (H.unshift I θ).lift (F.u x) (F.π x v)
  W := (H.unshift I θ).lift (F.u x) (Complex.I • F.π x v)
  ι := F.inclusion e x
  «ω» := Ω (F.u x)
  alt := d.alt _
  res y z := by
    obtain ⟨b,rfl⟩ := (e (F.u x)).toEuclidean.surjective y
    obtain ⟨c,rfl⟩ := (e (F.u x)).toEuclidean.surjective z
    rw [F.iota_coord, F.iota_coord, Graphs.Hermitian.Model.isometric, d.res]
  left y := d.orth _ _ ((e (F.u x)).toEuclidean.symm y)
  right y := d.orth _ _ ((e (F.u x)).toEuclidean.symm y)

theorem pull (x : T) (v : D) :
    (F.pair d x v).pull (((J) x).op.p v) (((J) x).op.q v) =
      Ω (F.u x) (F.du x v) (F.du x (Complex.I • v)) := by
  unfold LiftPair.pull
  rw [RelativeJet.real_part,
    show Complex.I • (((J) x).op.p v - ((J) x).op.q v) = ((J) x).A (Complex.I • v) from
      TypeParts.rotate _ _]
  simp only [pair, F.iota_A, map_smul (F.π x), add_sub_cancel]

variable (f : T → Module.Basis (Fin n) ℂ D)

local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)


theorem projection_zero (x : T) (v : F.Space x) : ((J) x).tangent.starProjection v = 0 := by
  have h := ((J) x).tangent.starProjection_apply_mem v
  have h₀ : ((J) x).tangent.starProjection v ∈ (⊥ : Submodule ℂ (F.Space x)) :=
    (le_of_eq (F.tangent_bot θ H e x)) h
  exact h₀

theorem anomaly_zero : Frame.anomaly (C) (F₀) = 0 := by
  funext x
  simp only [Frame.anomaly, Components.proj, Components.pairing, F.projection_zero]
  simp

include d in
theorem compatible : Frame.Compatible (C)
    (fun x j => d.dir (F.u x) (F.π x (f x j))) where
  theta x j := (F.shift_parts θ H e x (f x j)).1.trans (d.theta _ _)
  thetaBar x j := (F.shift_parts θ H e x (f x j)).2.trans (d.bar _ _)
  preserves _ _ := d.preserves _ _
  pseudo _ _ := d.pseudo _ _

open Coupling.Global Graphs.Hamiltonian

variable (Ωₓ : Subfibrations.TwoForm (B × V) X) (η : Subfibrations.TwoForm B S)

/-- The original and the base correction forms are pulled back through
the differential of the lift and the actual projection, respectively. -/
def degreeForm (x : T) : LinearMap.BilinForm ℝ D :=
  (bilinear (Global.val Ωₓ (F.u x))).compl₁₂ (F.du x) (F.du x) -
    (bilinear (Global.val η (P.f (F.u x)))).compl₁₂
      ((F.π x).restrictScalars ℝ) ((F.π x).restrictScalars ℝ)

theorem degreeForm_alt (x : T) : (F.degreeForm Ωₓ η x).IsAlt := by
  intro v
  simp only [degreeForm, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
    bilinear_isAlt _ _, sub_zero]
  exact bilinear_isAlt (Global.val Ωₓ (F.u x)) (F.du x v)

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]
    (ωT : Subfibrations.TwoForm D T) (h : Subfibrations.Hermitian (baseComplex D T) ωT)

def exteriorDegree : ℝ :=
  Bochner.wedgeDegree ωT h (fun x v w => F.degreeForm Ωₓ η x v w)

local notation "ζ₀" => (fun s => bilinear (Global.val η s))
local notation "N₀" => (Module.finrank ℂ D)
variable (a : FactorData I θ H m e (fun y => bilinear (Global.val Ωₓ y))
    (fun s => bilinear (Global.val η s)) L)
    (b : T → Module.Basis (Fin (Module.finrank ℂ D)) ℂ D)
    (hb : Unitary ωT b)

local notation "C₀" => Frame.sampled (fun x => RelativeJet.op ((J) x)) b
local notation "T₀" => Frame.normal (C₀) (F₀)
local notation "Z" => (fun x j =>
  (ζ₀) (P.f (F.u x)) (F.π x (b x j)) (Complex.I • F.π x (b x j)))
local notation "U" => (fun x j => F.pair a x (b x j))

include hb in
theorem exteriorDegree_eq (hn : 0 < N₀) :
    F.exteriorDegree Ωₓ η ωT h = Frame.combinedDegree (C₀) (F₀) (U) (Z) (wedgeVolume ωT h) := by
  unfold exteriorDegree
  rw [wedgeDegree_in_unitary_frame h hn b hb (F.degreeForm Ωₓ η) (F.degreeForm_alt Ωₓ η)]
  unfold Bochner.degree Frame.combinedDegree
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  apply congrArg (fun v : ℝ => v / N₀)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [degreeForm, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.restrictScalars_apply,
    map_smul (F.π x), Frame.sampled, Frame.Operators.atVector, F.pull a,
    Components.correction, F.projection_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, sub_zero, add_zero]
  rfl

variable [CompactSpace T]

include a hb in
theorem degree_criterion (hn : 0 < N₀) (hp : Continuous (Frame.prime (T₀)))
    (hq : Continuous (Frame.doublePrime (T₀))) :
    ((∫ x, Frame.prime (T₀) x ∂wedgeVolume ωT h) -
      (∫ x, Frame.doublePrime (T₀) x ∂wedgeVolume ωT h) =
      (N₀ : ℝ) * F.exteriorDegree Ωₓ η ωT h) ∧
    (F.IsFlat H → F.exteriorDegree Ωₓ η ωT h = 0) ∧
    (F.IsHiggs θ → 0 ≤ F.exteriorDegree Ωₓ η ωT h ∧
      (F.IsFlat H ↔ F.exteriorDegree Ωₓ η ωT h = 0)) := by
  let _ := realBaseSmooth D T
  let _ : FiniteDimensional ℝ D := Module.Finite.trans ℂ D
  let b₀ := Module.finBasis ℝ D
  let _ := (baseMetric ωT h).locallyFinite b₀ N₀
  let _ := (baseMetric ωT h).openPos b₀ N₀
  rw [F.exteriorDegree_eq Ωₓ η ωT h a b hb hn, F.flat_frame θ H e b, F.higgs_frame θ H e b,
    wedgeVolume_eq_metric h]
  exact Frame.compact_degree (C₀) (F₀) (fun x j => a.dir (F.u x) (F.π x (b x j))) (U) (Z)
    _ hn (F.compatible a b) (fun x j => a.coupling _ _) (fun x j => a.curvature _ _) hp hq

end HolomorphicLift
end NonlinearBKNMorphism.Subfibrations
