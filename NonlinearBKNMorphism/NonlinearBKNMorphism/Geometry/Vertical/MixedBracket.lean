import NonlinearBKNMorphism.Geometry.Linearization.FiberConnection
import NonlinearBKNMorphism.Geometry.Vertical.AntiSymbol
import NonlinearBKNMorphism.Geometry.Vertical.BracketGerms


/-!
# The intrinsic canonical vertical Dolbeault operator

For the almost complex structure supplied by the quotient operator,
the mixed bracket has a unique decomposition into a vertical vector
of type (1,0) and a vector of type (0,1). In an arbitrary adapted
product chart the first summand is the canonical covariant derivative.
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
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex Graphs Subfibrations

variable (C : ProductChart P W) (D : QuotientDbar P) {x : X}

theorem anti_iff_chart (h : x ∈ C.c.source) (a : ComplexTangent B V x) :
    a ∈ antiPlane P D x ↔
      (mfderiv IX IW C.c x (vi a)).1 = I • (mfderiv IX IW C.c x (vr a)).1 ∧
      splitC false (mfderiv IX IW C.c x (vr a)).2 (mfderiv IX IW C.c x (vi a)).2 =
        antiSymbol C D (C.c x) (mfderiv IX IW C.c x (vr a)).1 := by
  let J := (dolbeaultJ P D).J x
  let L := mfderiv IX IW C.c x
  have ej : (L (J (vr a))).1 = I • (L (vr a)).1 ∧
      splitC false (L (vr a)).2 (L (J (vr a))).2 = antiSymbol C D (C.c x) (L (vr a)).1 := by
    apply symbol_direction C D (E := B × V) id (s := x) h mdifferentiableAt_id
      (b := vr a) (q := J (vr a))
    rw [mfderiv_id]
    rfl
  have ha : a ∈ antiPlane P D x ↔ vi a = J (vr a) := by
    have eq : vec (vr a) (vi a) = a := vec_ext rfl rfl
    exact (congrArg (· ∈ antiPlane P D x) eq.symm).to_iff.trans
      (mem_antiPlane_iff P D x (vr a) (vi a))
  rw [ha]
  constructor
  · intro e
    rw [e]
    exact ej
  · rintro ⟨he,hd⟩
    apply (chart_inverse C h).1
    refine Prod.ext (he.trans ej.1.symm) ?_
    have ee := hd.trans ej.2.symm
    change (2:ℂ)⁻¹ • ((L (vr a)).2 + I • (L (vi a)).2) =
      (2:ℂ)⁻¹ • ((L (vr a)).2 + I • (L (J (vr a))).2) at ee
    exact smul_right_injective _ Complex.I_ne_zero
      (add_left_cancel (smul_right_injective _ (by norm_num : (2:ℂ)⁻¹ ≠ 0) ee))

theorem vertical_push (h : x ∈ C.c.source) (a : P.T10 x) :
    mfderiv IX IW C.c x (vr a.val) = (0,C.frame h a) ∧
      mfderiv IX IW C.c x (vi a.val) = (0,-(I • C.frame h a)) := by
  have e := C.push_constant h (C.frame h a)
  rwa [C.constant_eq h,LinearEquiv.symm_apply_apply] at e

theorem projection_iff (h : x ∈ C.c.source) (b : ComplexTangent B V x) (a : P.T10 x) :
    b - a.val ∈ antiPlane P D x ↔
      (mfderiv IX IW C.c x (vi b)).1 = I • (mfderiv IX IW C.c x (vr b)).1 ∧
      splitC false (mfderiv IX IW C.c x (vr b)).2 (mfderiv IX IW C.c x (vi b)).2 -
        antiSymbol C D (C.c x) (mfderiv IX IW C.c x (vr b)).1 = C.frame h a := by
  obtain ⟨er,ei⟩ := vertical_push C h a
  rw [anti_iff_chart C D h,vi_sub,vr_sub,map_sub,map_sub,er,ei]
  let r : B × W := mfderiv IX IW C.c x (vr b)
  let i : B × W := mfderiv IX IW C.c x (vi b)
  change ((i.1 - 0 = I • (r.1 - 0)) ∧
    splitC false (r.2-C.frame h a) (i.2- -(I • C.frame h a)) =
      antiSymbol C D (C.c x) (r.1-0)) ↔
    (i.1 = I • r.1 ∧ splitC false r.2 i.2 - antiSymbol C D (C.c x) r.1 = C.frame h a)
  rw [sub_zero,sub_zero,anti_sub]
  have hh (w : W) : splitC false w (-(I • w)) = w := by
    simpa using anti_project (0:W) w
  rw [hh,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm _ (C.frame h a)]

variable [IsManifold 𝓘(ℝ,B) ∞ S]
    (A : (q : X) → antiPlane P D q) (U : (q : X) → P.T10 q)


/-- Express the projection computed on a smooth chart as a derivative
of the original vertical field on X. -/
theorem canonical_formula (h : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    canonical (E := B × V) C D id U x (vr (A x).val) (vi (A x).val) =
      splitC false (fderiv ℝ (C.components U) (C.c x) ((pushT C (fun y => vr (A y).val)) (C.c x)))
        (fderiv ℝ (C.components U) (C.c x) ((pushT C (fun y => vi (A y).val)) (C.c x))) -
      verticalPrime (fun y => antiSymbol C D y ((pushT C (fun y => vr (A y).val)) (C.c x)).1) (C.c x)
        (C.components U (C.c x)) := by
  have he : components C id U =ᶠ[𝓝 x] C.components U ∘ C.c := by
    filter_upwards [C.c.open_source.eventually_mem h] with y hy
    exact (C.components_frame U hy).symm
  have dc := (C.chartAt h).mdifferentiableAt (by simp)
  have du := ((C.components_smooth U h hU).differentiableAt (by simp)).mdifferentiableAt
  have e := he.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp x du dc,mfderiv_eq_fderiv] at e
  have da := (antiSymbol_smooth C D h).differentiableAt (by simp)
  have dz := da.clm_apply (differentiableAt_const (((pushT C (fun y => vr (A y).val)) (C.c x)).1))
  unfold canonical
  rw [e, verticalPrime_delta dz, C.components_frame U h,
      pushT_chart C h,pushT_chart C h]
  have dh := symbol_fixedLift C D (E := B × V) id (s := x) h mdifferentiableAt_id
    (vr (A x).val)
  rw [← delta_congr dh]
  rfl

theorem bracket_value (h : x ∈ C.c.source)
    (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    ∃ b : ComplexTangent B V x,
      IsCommutator (fun y => (A y).val) (fun y => (U y).val) x b ∧
      b - ((C.frame h).symm (canonical (E := B × V) C D id U x
        (vr (A x).val) (vi (A x).val))).val ∈ antiPlane P D x := by
  have hn := C.c.open_target.eventually_mem (C.c.map_source h)
  have hq : ∀ᶠ y in 𝓝 (C.c x),
      ((pushT C (fun y => vi (A y).val)) y).1 = I • ((pushT C (fun y => vr (A y).val)) y).1 ∧
      splitC false ((pushT C (fun y => vr (A y).val)) y).2 ((pushT C (fun y => vi (A y).val)) y).2 = antiSymbol C D y ((pushT C (fun y => vr (A y).val)) y).1 := by
    filter_upwards [hn] with y hy
    have e := (anti_iff_chart C D (C.c.map_target hy) _).mp (A (C.c.symm y)).property
    rw [C.c.right_inv hy] at e
    exact e
  have hv : ∀ᶠ y in 𝓝 (C.c x),
      (pushT C (fun y => vr (U y).val)) y = (0,C.components U y) ∧ (pushT C (fun y => vi (U y).val)) y = (0,-(I • C.components U y)) := by
    filter_upwards [hn] with y hy
    have e := C.components_frame U (C.c.map_target hy)
    rw [C.c.right_inv hy] at e
    rw [e]
    exact vertical_push C (C.c.map_target hy) (U (C.c.symm y))
  obtain ⟨b,hb,hr,hi⟩ := commutator_chart C _ _ h hA hU
  refine ⟨b,hb,?_⟩
  rw [projection_iff C D h,LinearEquiv.apply_symm_apply,canonical_formula C D A U h hU,hr,hi]
  exact model_bracket (pushT_diff C h hA.1) (pushT_diff C h hA.2)
    ((antiSymbol_smooth C D h).differentiableAt (by simp))
    ((C.components_smooth U h hU).differentiableAt (by simp))
    (antiSymbol_I C D (C.c.map_source h)) (hq.mono fun _ u => u.1) (hq.mono fun _ u => u.2)
    (hv.mono fun _ u => u.1) (hv.mono fun _ u => u.2)

end NonlinearBKNMorphism.Vertical.Native
