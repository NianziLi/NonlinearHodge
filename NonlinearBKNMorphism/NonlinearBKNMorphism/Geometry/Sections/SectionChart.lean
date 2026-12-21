import NonlinearBKNMorphism.Geometry.Sections.FirstOrderReal
import NonlinearBKNMorphism.Geometry.Correspondence.Integral

/-!
# The four section components in a moving frame

For a section of a complex fiber bundle the vanishing tests in §4 are
independent of the frame and of the coordinates on the relative tangent.
No orthogonality assumption is needed for these tests. The energy identities
use a unitary frame and isometric coordinates when norms enter.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators

/-- Conjugation of a base vector, with values in the actual antiholomorphic
base graph in the complexification. -/
def baseBar : B →ₛₗ[starRingEnd ℂ] antiSpace B where
  toFun b := ⟨incl01 b, b, rfl⟩
  map_add' a b := by
    apply Subtype.ext
    apply vec_ext
    · rfl
    · exact smul_add Complex.I a b
  map_smul' c b := by
    apply Subtype.ext
    have h (a : B) : incl01 a = barV (holomorphicInclusion a) := by
      apply vec_ext
      · rfl
      · exact (neg_neg (Complex.I • a)).symm
    change incl01 (c • b) = (starRingEnd ℂ c) • incl01 b
    rw [h, h, map_smul, barV_smul]

omit [FiniteDimensional ℂ B] in
theorem baseBar_surjective : Function.Surjective (baseBar (B := B)) := by
  intro a
  obtain ⟨b, hb⟩ := a.property
  exact ⟨b, Subtype.ext hb⟩

omit [FiniteDimensional ℂ B] in
theorem anti_ext {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (β : Module.Basis (Fin n) ℂ B) {L M : antiSpace B →ₗ[ℂ] E}
    (h : ∀ i, L (baseBar (β i)) = M (baseBar (β i))) : L = M := by
  have he : L.comp baseBar = M.comp baseBar := β.ext h
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := baseBar_surjective a
  exact LinearMap.congr_fun he b

variable (A : AlmostConnection P) (D : QuotientDbar P)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

/-- The connection D in §4 has quotient splittings ∂ + θ and dbar + θbar.
These equations only refer to the horizontal lifts, independently of u.
The comparison of vanishing tests works for every field θbar. -/
def IsTotalConnection (K : RealConnection B V P.f) : Prop :=
  (∀ x b, (P.T01 x).mkQ (cMap (K.lift x) (incl10 b)) =
    A.sectionMap x b + includeVertical P x (θ.field x b)) ∧
  (∀ x (a : antiSpace B), (P.T01 x).mkQ (cMap (K.lift x) a.val) =
    dbarLift P D x a + includeVertical P x (θbar x a))

variable {K : RealConnection B V P.f}

/-- Evaluation of the two summands of the total covariant derivative.
The two minus signs follow from the quotient formula for the derivative. -/
theorem total_derivative (hK : IsTotalConnection P A D θ θbar K) (s : S) (b : B) :
    partialOp P u A s b - higgsRestriction P u θ s b =
      graph10 P (u.map s) (partialReal P u K s b) ∧
    dbar P u D s (baseBar b) - θbar (u.map s) (baseBar b) =
      graph10 P (u.map s) (dbarReal P u K s b) := by
  constructor
  · apply includeVertical_injective P (u.map s)
    rw [map_sub, partialOp_class, sub_sub, higgsRestriction, ← hK.1]
    change (P.T01 (u.map s)).mkQ (cMap (du u s) (incl10 b)) -
      (P.T01 (u.map s)).mkQ (cMap (K.lift (u.map s)) (incl10 b)) = _
    rw [← map_sub, derivative_pair, graph10_project]
    unfold partialReal incl10
    rw [vr_vec, vi_vec, map_neg, map_neg, sub_eq_add_neg]
  · apply includeVertical_injective P (u.map s)
    rw [map_sub, dbar_class, sub_sub, ← hK.2]
    change (P.T01 (u.map s)).mkQ (cMap (du u s) (incl01 b)) -
      (P.T01 (u.map s)).mkQ (cMap (K.lift (u.map s)) (incl01 b)) = _
    rw [← map_sub, derivative_pair, graph10_project]
    rfl

theorem flat_iff_components (hK : IsTotalConnection P A D θ θbar K) :
    IsFlat u K ↔ (∀ s, partialOp P u A s = higgsRestriction P u θ s) ∧
      (∀ s, dbar P u D s = θbar (u.map s)) := by
  constructor
  · intro hf
    constructor
    · intro s
      apply LinearMap.ext
      intro b
      apply sub_eq_zero.mp
      rw [(total_derivative P u A D θ θbar hK s b).1]
      unfold partialReal
      rw [hf s, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, smul_zero,
        graph10_zero]
    · intro s
      apply LinearMap.ext
      intro a
      obtain ⟨b, rfl⟩ := baseBar_surjective a
      apply sub_eq_zero.mp
      rw [(total_derivative P u A D θ θbar hK s b).2]
      unfold dbarReal
      rw [hf s, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, smul_zero,
        graph10_zero]
  · rintro ⟨ha, hd⟩ s
    apply LinearMap.ext
    intro b
    obtain ⟨ea, ed⟩ := total_derivative P u A D θ θbar hK s b
    rw [ha s, sub_self, ← graph10_zero P (u.map s)] at ea
    rw [hd s, sub_self, ← graph10_zero P (u.map s)] at ed
    rw [← derivative_decomposition P u K s b, ← graph10_injective P (u.map s) ea,
      ← graph10_injective P (u.map s) ed, add_zero, LinearMap.zero_apply]

variable {n : ℕ} {E : S → Type*} [∀ s, NormedAddCommGroup (E s)]
  [∀ s, NormedSpace ℂ (E s)]
  (basis : S → Module.Basis (Fin n) ℂ B)
  (e : (s : S) → P.T10 (u.map s) ≃ₗ[ℂ] E s)

/-- Coefficients of the four genuine forms along u in a pointwise frame.
The map e permits the use of Hilbert space coordinates on each fiber. -/
def sectionComponents (s : S) (i : Fin n) : Components (E s) where
  p := e s (partialOp P u A s (basis s i))
  q := e s (dbar P u D s (baseBar (basis s i)))
  t := e s (higgsRestriction P u θ s (basis s i))
  b := e s (θbar (u.map s) (baseBar (basis s i)))

/-- The frame test detects exactly Higgs sections. -/
theorem higgs_iff_frame :
    IsHiggsSection P u D θ ↔ Frame.Higgs (sectionComponents P u A D θ θbar basis e) := by
  rw [isHiggsSection_iff]
  constructor
  · rintro ⟨hD, hθ⟩ s i
    simp [sectionComponents, Components.IsHiggs, hD s, hθ s]
  · intro h
    constructor
    · intro s
      apply anti_ext (basis s)
      intro i
      apply (e s).injective
      rw [LinearMap.zero_apply, map_zero]
      exact (h s i).1
    · intro s
      apply (basis s).ext
      intro i
      apply (e s).injective
      rw [LinearMap.zero_apply, map_zero]
      exact (h s i).2

/-- The frame test detects exactly sections horizontal for the total connection. -/
theorem flat_iff_frame (hK : IsTotalConnection P A D θ θbar K) :
    IsFlat u K ↔ Frame.Flat (sectionComponents P u A D θ θbar basis e) := by
  rw [flat_iff_components P u A D θ θbar hK]
  constructor
  · rintro ⟨ha, hd⟩ s i
    simp [sectionComponents, Components.IsFlat, ha s, hd s]
  · intro h
    constructor
    · intro s
      apply (basis s).ext
      exact fun i => (e s).injective (h s i).1
    · intro s
      apply anti_ext (basis s)
      exact fun i => (e s).injective (h s i).2

end NonlinearBKNMorphism.Sections
