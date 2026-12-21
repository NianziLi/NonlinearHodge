import NonlinearBKNMorphism.Geometry.Sections.FirstOrderHiggs

/-!
# Comparison with real covariant derivatives

These lemmas identify the two real formulas used in the nonlinear BKN
identity with the quotient-defined operators in §2.2. In particular,
the factor 1/2 follows from the decomposition of the two vertical
graphs, without a choice of coordinates.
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

/-- The real vertical vector represented by its positive imaginary eigenvector. -/
def graph10 (x : X) (r : verticalSpace B V P.f x) : P.T10 x :=
  ⟨vec r.val (-(P.J x r)).val, r, rfl⟩

theorem graph10_injective (x : X) : Function.Injective (graph10 P x) := by
  intro a b h
  exact Subtype.ext (congrArg (fun v : P.T10 x => vr v.val) h)

theorem graph10_zero (x : X) : graph10 P x 0 = 0 := by
  apply Subtype.ext
  change vec (0 : RealT B V x) (-(P.J x 0)).val = 0
  rw [map_zero, neg_zero]
  rfl

/-- Projection of the vertical pair (r,t), representing (r + it)/2. -/
theorem graph10_project (x : X) (r t : verticalSpace B V P.f x) :
    (P.T01 x).mkQ (vec r.val t.val) =
      includeVertical P x (graph10 P x ((2 : ℝ)⁻¹ • (r + P.J x t))) := by
  apply (quotient_eq_iff (P.T01 x) _ _).mpr
  let a := (2 : ℝ)⁻¹ • (r + P.J x t)
  refine ⟨r - a, ?_⟩
  have ht : t - -(P.J x a) = P.J x (r - a) := by
    have hd : P.J x a + P.J x a = P.J x r - t := by
      unfold a
      rw [← map_add, ← smul_add, half_real, map_add, P.square, sub_eq_add_neg]
    have hj : P.J x r = P.J x a + P.J x a + t := (eq_sub_iff_add_eq.mp hd).symm
    rw [map_sub, hj]
    abel
  apply vec_ext
  · rfl
  · exact congrArg Subtype.val ht

variable (K : RealConnection B V P.f)

/-- The antiholomorphic piece of K induces the specified dbar splitting. -/
def InducesDbar (D : QuotientDbar P) : Prop :=
  ∀ x (a : antiSpace B), (P.T01 x).mkQ (cMap (K.lift x) a.val) = dbarLift P D x a

/-- The holomorphic piece of K induces the specified almost connection. -/
def InducesPartial (A : AlmostConnection P) : Prop :=
  ∀ x b, (P.T01 x).mkQ (cMap (K.lift x) (incl10 b)) = A.sectionMap x b

theorem derivative_pair (s : S) (a : CVec B) :
    cMap (du u s) a - cMap (K.lift (u.map s)) a =
      vec (realDerivative u K s (vr a)).val (realDerivative u K s (vi a)).val := by
  rw [realDerivative_apply, realDerivative_apply]
  rfl

theorem dbar_real (D : QuotientDbar P) (h : InducesDbar P K D) (s : S) (b : B) :
    dbar P u D s ⟨incl01 b, b, rfl⟩ =
      graph10 P (u.map s) (dbarReal P u K s b) := by
  apply includeVertical_injective P (u.map s)
  rw [dbar_class, ← h]
  change (P.T01 (u.map s)).mkQ (cMap (du u s) (incl01 b)) -
    (P.T01 (u.map s)).mkQ (cMap (K.lift (u.map s)) (incl01 b)) = _
  rw [← map_sub, derivative_pair, graph10_project]
  rfl

theorem partialOp_real (A : AlmostConnection P) (h : InducesPartial P K A) (s : S) (b : B) :
    partialOp P u A s b = graph10 P (u.map s) (partialReal P u K s b) := by
  apply includeVertical_injective P (u.map s)
  rw [partialOp_class, ← h]
  change (P.T01 (u.map s)).mkQ (cMap (du u s) (incl10 b)) -
    (P.T01 (u.map s)).mkQ (cMap (K.lift (u.map s)) (incl10 b)) = _
  rw [← map_sub, derivative_pair, graph10_project]
  unfold partialReal incl10
  rw [vr_vec, vi_vec, map_neg, map_neg, sub_eq_add_neg]

/-- A section is horizontal precisely when both induced derivatives vanish. -/
theorem flat_iff_partial_dbar (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P K A) (hD : InducesDbar P K D) :
    IsFlat u K ↔ (∀ s : S, partialOp P u A s = 0) ∧ (∀ s : S, dbar P u D s = 0) := by
  constructor
  · intro h
    constructor
    · intro s
      apply LinearMap.ext
      intro b
      rw [partialOp_real P u K A hA]
      unfold partialReal
      rw [h s, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, smul_zero,
        graph10_zero, LinearMap.zero_apply]
    · intro s
      apply LinearMap.ext
      intro a
      obtain ⟨b, hb⟩ := a.property
      have ha : a = ⟨incl01 b, b, rfl⟩ := Subtype.ext hb.symm
      rw [ha, dbar_real P u K D hD]
      unfold dbarReal
      rw [h s, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, smul_zero,
        graph10_zero, LinearMap.zero_apply]
  · rintro ⟨ha, hd⟩ s
    apply LinearMap.ext
    intro b
    have ea := partialOp_real P u K A hA s b
    have ed := dbar_real P u K D hD s b
    rw [ha s, LinearMap.zero_apply, ← graph10_zero P (u.map s)] at ea
    rw [hd s, LinearMap.zero_apply, ← graph10_zero P (u.map s)] at ed
    rw [← derivative_decomposition P u K s b, ← graph10_injective P (u.map s) ea,
      ← graph10_injective P (u.map s) ed, add_zero, LinearMap.zero_apply]

end NonlinearBKNMorphism.Sections
