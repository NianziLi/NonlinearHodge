import NonlinearBKNMorphism.Geometry.Vertical.HorizontalBracket

/-!
# Direct-sum description of the horizontal bracket

For each complexified tangent vector there is a unique (1,0) vertical
projection modulo the horizontal and vertical (0,1) summands. The result
uses the genuine vertical tangent submodules and the quotient splittings.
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

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open Complex

variable (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P) {x : X}

private theorem residual_sub (h : x ∈ C.c.source) (v w : RealT B V x) :
    residual C A D x (v-w) = residual C A D x v - residual C A D x w := by
  rw [residual_eq C A D h,residual_eq C A D h,residual_eq C A D h,map_sub]
  exact map_sub (verticalSlot (horizontalSymbol C A D (C.c x))) _ _

private theorem residual_vertical (h : x ∈ C.c.source) (a : P.T10 x) :
    residual C A D x (vr a.val) = C.frame h a ∧
      residual C A D x (vi a.val) = -(I • C.frame h a) := by
  obtain ⟨hr,hi⟩ := vertical_push C h a
  rw [residual_eq C A D h,residual_eq C A D h,hr,hi]
  have hv (w : W) : verticalSlot (horizontalSymbol C A D (C.c x)) (0,w) = w := by
    change w - horizontalSymbol C A D (C.c x) 0 = w
    rw [map_zero,sub_zero]
  exact ⟨hv _,hv _⟩

private theorem residual_anti (h : x ∈ C.c.source) (a : P.T01 x) :
    residual C A D x (vi a.val) = I • residual C A D x (vr a.val) := by
  let v : P.T10 x := ⟨barV a.val,(P.conjugate_mem x _).mpr (by
    simp)⟩
  have hr : vr v.val = vr a.val := rfl
  have hi : vi v.val = -(vi a.val) := rfl
  have he := (residual_vertical C A D h v).2
  rw [← (residual_vertical C A D h v).1,hr,hi] at he
  rw [residual_eq C A D h,map_neg] at he
  rw [residual_eq C A D h]
  apply neg_injective
  exact (map_neg (verticalSlot (horizontalSymbol C A D (C.c x))) _).symm.trans he

private theorem residual_antiConstant (h : x ∈ C.c.source) (w : W) :
    residual C A D x (vr (C.antiConstant w x).val) = w :=
  (residual_vertical C A D h (C.constant w x)).1.trans (C.frame_constant h w)

theorem projectedIn_iff (h : x ∈ C.c.source) (b : ComplexTangent B V x) (a : P.T10 x) :
    projectedIn C A D h b = a ↔
      ∃ q : P.T01 x, HorizontalAt (W := W) A D x (b - a.val - q.val) := by
  let r := residual C A D x (vr b)
  let s := residual C A D x (vi b)
  have e (q : P.T01 x) : HorizontalAt (W := W) A D x (b - a.val - q.val) ↔
      (r - C.frame h a = residual C A D x (vr q.val) ∧
       s - -(I • C.frame h a) = I • residual C A D x (vr q.val)) := by
    rw [horizontalAt_iff C A D h,vr_sub,vi_sub,vr_sub,vi_sub,
      residual_sub C A D h,residual_sub C A D h,residual_sub C A D h,residual_sub C A D h,
      (residual_vertical C A D h a).1,(residual_vertical C A D h a).2,
      residual_anti C A D h q,sub_eq_zero,sub_eq_zero]
  have he : projectedIn C A D h b = a ↔ splitC false r s = C.frame h a :=
    (C.frame h).symm_apply_eq
  rw [he]
  constructor
  · intro ha
    refine ⟨C.antiConstant (r-C.frame h a) x,(e _).mpr ?_⟩
    rw [residual_antiConstant C A D h]
    refine ⟨rfl,?_⟩
    have hm : r + I • s = (2:ℂ) • C.frame h a := by
      rw [← ha]
      exact (smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0) _).symm
    have h' := congrArg (I • ·) hm
    rw [smul_add,smul_smul,I_mul_I,neg_one_smul,two_smul,smul_add] at h'
    rw [smul_sub]
    rw [← sub_eq_add_neg] at h'
    rw [sub_eq_iff_eq_add.mp h']
    abel
  · rintro ⟨q,hq⟩
    obtain ⟨hr,hi⟩ := (e q).mp hq
    rw [← hr] at hi
    have hs : s = I • (r-C.frame h a) + (-I) • C.frame h a := by
      rw [neg_smul]
      exact sub_eq_iff_eq_add.mp hi
    have h' := anti_project (r-C.frame h a) (C.frame h a)
    rw [sub_add_cancel,← hs] at h'
    exact h'

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Definition 2.14(ii) in the original scalar-commutator formulation. -/
theorem horizontal_decomposition (L : Native.FiberConnection P W)
    (U : ∀ y, P.T10 y) (Z : ∀ y : X, ComplexTangent B V y)
    (hZ : SmoothComplexAt B V Z x)
    (hH : ∀ᶠ y in 𝓝 x, HorizontalAt (W := W) A D y (Z y))
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : P.T10 x) :
    (∃ b : ComplexTangent B V x, IsCommutator Z (fun y => (U y).val) x b ∧
      ∃ q : P.T01 x, HorizontalAt (W := W) A D x (b - a.val - q.val)) ↔
      L.complexCovariant (E := B × V) A D id U x (Z x) = a := by
  obtain ⟨b,hb,he⟩ := horizontal_bracket A D U Z L hZ hH hU
  let C := L.chart x
  have h := L.mem x
  rw [← he C h,projectedIn_iff C A D h]
  constructor
  · rintro ⟨d,hd,hr⟩
    have eq := commutator_unique C _ _ h hd hb
    subst d
    exact hr
  · exact fun e => ⟨b,hb,e⟩

end NonlinearBKNMorphism.Vertical.Native
