import NonlinearBKNMorphism.Geometry.Vertical.AntiGerm

/-!
# Vector-bundle Dolbeault laws

The quotient symbol represents a complex-linear functional on the
antiholomorphic tangent plane. Differentiating this identity in a
vertical direction gives linearity of the correction term. The scalar
Leibniz term is the original complexified tangent action.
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
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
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

local instance smoothBaseLaws : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (D : QuotientDbar P) {x : X} (U : (q : X) → P.T10 q)


variable (C : ProductChart P W)

def baseSlot (x : X) : RealT B V x →ₗ[ℝ] B :=
  (ContinuousLinearMap.fst ℝ B W).toLinearMap.comp (mfderiv IX IW C.c x).toLinearMap

def correction (a : antiPlane P D x) (w : W) :=
  verticalPrime (fun y => antiSymbol C D y (baseSlot C x (vr a.val))) (C.c x) w

theorem correction_linear (h : x ∈ C.c.source) (a b : antiPlane P D x) (r : ℂ) (w : W) :
    correction D C (a+b) w = correction D C a w + correction D C b w ∧
    correction D C (r • a) w = r • correction D C a w := by
  let F (q : antiPlane P D x) (z : B × W) := antiSymbol C D z (baseSlot C x (vr q.val))
  let K (z : B × W) := reader ((antiSymbol C D z).toLinearMap.comp (baseSlot C x))
  have e (z : B × W) (hz : z ∈ C.c.target) (q : antiPlane P D x) :
      F q z = K z q.val := by
    have he : baseSlot C x (vi q.val) = I • baseSlot C x (vr q.val) :=
      ((anti_iff_chart C D h _).mp q.property).1
    change F q z = splitC false (F q z) (antiSymbol C D z (baseSlot C x (vi q.val)))
    rw [he,antiSymbol_I C D hz]
    simpa [F] using (anti_project (0:W) (F q z)).symm
  have d (q) : DifferentiableAt ℝ (F q) (C.c x) :=
    ((antiSymbol_smooth C D h).differentiableAt (by simp)).clm_apply (differentiableAt_const _)
  have hn := C.c.open_target.eventually_mem (C.c.map_source h)
  have e₁ : F (a+b) =ᶠ[𝓝 (C.c x)] fun z => F a z + F b z := by
    filter_upwards [hn] with z hz
    rw [e z hz,e z hz,e z hz]
    exact map_add (K z) _ _
  have e₂ : F (r • a) =ᶠ[𝓝 (C.c x)] fun z => r • F a z := by
    filter_upwards [hn] with z hz
    rw [e z hz,e z hz]
    exact map_smul (K z) _ _
  change verticalPrime (F (a+b)) _ _ = verticalPrime (F a) _ _ + verticalPrime (F b) _ _ ∧
    verticalPrime (F (r • a)) _ _ = r • verticalPrime (F a) _ _
  constructor
  · unfold verticalPrime
    rw [e₁.fderiv_eq,fderiv_fun_add (d _) (d _)]
    exact splitC_add true _ _ _ _
  · unfold verticalPrime
    rw [e₂.fderiv_eq,show fderiv ℝ (fun z => r • F a z) (C.c x) = _ from
      ((d a).hasFDerivAt.const_smul r).fderiv]
    exact splitC_map (r • (LinearMap.id : W →ₗ[ℂ] W)) true _ _

theorem canonical_reader (h : x ∈ C.c.source) (a : antiPlane P D x) :
    canonical (E := B × V) C D id U x (vr a.val) (vi a.val) =
      reader (W := W) (mfderiv IX 𝓘(ℝ,W) (components C id U) x).toLinearMap a.val -
        correction D C a (components C id U x) := by
  have da := (antiSymbol_smooth C D h).differentiableAt (by simp)
  have dz := da.clm_apply (differentiableAt_const (baseSlot C x (vr a.val)))
  unfold canonical correction
  rw [verticalPrime_delta dz,← delta_congr
    (symbol_fixedLift C D (E := B × V) id (s := x) h mdifferentiableAt_id (vr a.val))]
  rfl

theorem verticalDbar_linear (x : X) (a b : antiPlane P D x) (r : ℂ) :
    verticalDbar D U x (a+b) = verticalDbar D U x a + verticalDbar D U x b ∧
    verticalDbar D U x (r • a) = r • verticalDbar D U x a := by
  let C := (product_at P x).choose
  have h : x ∈ C.c.source := (product_at P x).choose_spec
  have e (a : antiPlane P D x) : C.frame h (verticalDbar D U x a) =
      reader (W := V) (mfderiv IX 𝓘(ℝ,V) (components C id U) x).toLinearMap a.val -
        correction D C a (components C id U x) :=
    (LinearEquiv.apply_symm_apply (C.frame h) _).trans (canonical_reader D U C h a)
  obtain ⟨ha,hr⟩ := correction_linear D C h a b r (components C id U x)
  constructor
  · apply (C.frame h).injective
    rw [map_add,e,e,e,ha,Submodule.coe_add,map_add]
    abel
  · apply (C.frame h).injective
    rw [map_smul,e,e,hr,Submodule.coe_smul_of_tower,map_smul,smul_sub]

def verticalDbarMap (x : X) : antiPlane P D x →ₗ[ℂ] P.T10 x where
  toFun := verticalDbar D U x
  map_add' a b := (verticalDbar_linear D U x a b 1).1
  map_smul' r a := (verticalDbar_linear D U x a a r).2


private theorem point_formula (x : X) (a : antiPlane P D x) :
    let C := (product_at P x).choose
    let w := components C id U
    C.frame (product_at P x).choose_spec (verticalDbar D U x a) =
      splitC false (mder (T := B × V) w x (vr a.val)) (mder (T := B × V) w x (vi a.val)) - correction D C a (w x) := by
  let C := (product_at P x).choose
  have h : x ∈ C.c.source := (product_at P x).choose_spec
  exact (LinearEquiv.apply_symm_apply (C.frame h) _).trans (canonical_reader D U C h a)

private theorem correction_map (a : antiPlane P D x) :
    ∃ L : W →ₗ[ℂ] W, ∀ w, correction D C a w = L w :=
  verticalPrime_linear (fun y => antiSymbol C D y (baseSlot C x (vr a.val))) (C.c x)

theorem verticalDbar_add (Z : ∀ y, P.T10 y)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x)
    (hZ : SmoothComplexAt B V (fun y => (Z y).val) x) (a : antiPlane P D x) :
    verticalDbar D (fun y => U y + Z y) x a =
      verticalDbar D U x a + verticalDbar D Z x a := by
  let C := (product_at P x).choose
  have h : x ∈ C.c.source := (product_at P x).choose_spec
  let w := components C id U
  let z := components C id Z
  have dw := (smooth_components C h U hU).mdifferentiableAt (by simp)
  have dz := (smooth_components C h Z hZ).mdifferentiableAt (by simp)
  have eq : components C id (fun t => U t + Z t) = w + z := by
    funext t
    exact map_add (reader (fiberComponentD B V C.g t)) _ _
  have dp (b : B × V) : mder (w+z) x b = mder w x b + mder z x b :=
    DFunLike.congr_fun (mfderiv_add dw dz) b
  obtain ⟨L,hL⟩ := correction_map D C a
  apply (C.frame h).injective
  rw [map_add,point_formula D _ x a,point_formula D U x a,point_formula D Z x a,eq,
    dp,dp,splitC_add,hL,hL,hL,Pi.add_apply,map_add]
  abel

theorem verticalDbar_leibniz (g : X → ℂ)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x)
    (hg : MDifferentiableAt IX 𝓘(ℝ,ℂ) g x) (a : antiPlane P D x) :
    verticalDbar D (fun y => g y • U y) x a =
      g x • verticalDbar D U x a + tangentAction B V x a.val g • U x := by
  let C := (product_at P x).choose
  have h : x ∈ C.c.source := (product_at P x).choose_spec
  let w := components C id U
  have dw := (smooth_components C h U hU).mdifferentiableAt (by simp)
  have eq : components C id (fun t => g t • U t) = fun t => g t • w t := by
    funext t
    exact map_smul (reader (fiberComponentD B V C.g t)) _ _
  have hw : C.frame h (U x) = w x := rfl
  have ev : splitC false (mder (T := B × V) g x (vr a.val) • w x) (mder (T := B × V) g x (vi a.val) • w x) =
      tangentAction B V x a.val g • w x := by
    unfold tangentAction
    rw [div_eq_inv_mul,mul_smul,add_smul,mul_smul]
    rfl
  have hm (b c : V) : splitC false (g x • b) (g x • c) = g x • splitC false b c :=
    splitC_map (g x • (LinearMap.id : V →ₗ[ℂ] V)) false b c
  obtain ⟨L,hL⟩ := correction_map D C a
  apply (C.frame h).injective
  rw [map_add,map_smul,map_smul,point_formula D _ x a,point_formula D U x a,eq,hw,
    mder_smul hg dw,mder_smul hg dw,splitC_add,hm,ev,hL,hL,map_smul,smul_sub]
  abel

end NonlinearBKNMorphism.Vertical.Native
