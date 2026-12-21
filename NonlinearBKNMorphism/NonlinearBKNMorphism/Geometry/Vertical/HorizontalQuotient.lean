import NonlinearBKNMorphism.Geometry.Vertical.HorizontalDecomposition

/-!
# The horizontal bracket in the original quotient splitting

The horizontal subspace can be tested in the differential quotient
alone. The real vector v is represented by (2v,0) in the complexified
tangent convention. Its class must be the sum of the two prescribed
lifts of its projection to the base.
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

def LiftedReal (x : X) (v : RealT B V x) : Prop :=
  let b := bundleD (B := B) (V := V) P.f x v
  (P.T01 x).mkQ (vec (v+v) 0) = almostLift P A x b + dbarLift P D x (baseBar b)

def Lifted (x : X) (z : ComplexTangent B V x) : Prop :=
  LiftedReal A D x (vr z) ∧ LiftedReal A D x (vi z)

theorem residual_iff_liftedReal (h : x ∈ C.c.source) (v : RealT B V x) :
    residual C A D x v = 0 ↔ LiftedReal A D x v := by
  let b := bundleD (B := B) (V := V) P.f x v
  let z : ComplexTangent B V x := vec (v+v) 0
  let a := representative P A D true x b
  let d := representative P A D false x b
  let Q := (P.T01 x).mkQ
  have ea : Q a = almostLift P A x b := class_eq P A D true x b
  have ed : Q d = dbarLift P D x (baseBar b) := class_eq P A D false x b
  have hz : quotientToComplexBase P x (Q z) = holomorphicInclusion b + (baseBar b).val := by
    change cMap (bundleD (B := B) (V := V) P.f x) (vec (v+v) 0) = _
    apply vec_ext
    · exact map_add (bundleD (B := B) (V := V) P.f x) _ _
    · change bundleD (B := B) (V := V) P.f x 0 = -(I • b) + I • b
      rw [map_zero,neg_add_cancel]
  have hk : Q (z-(a+d)) ∈ LinearMap.ker (quotientToComplexBase P x) := by
    rw [LinearMap.mem_ker,map_sub,map_add,ea,ed,map_sub,map_add,hz,almostLift_right,
      dbarLift_right,sub_self]
  let t := (verticalKernelEquiv P x).symm ⟨_,hk⟩
  have ht : includeVertical P x t = Q (z-(a+d)) :=
    congrArg Subtype.val ((verticalKernelEquiv P x).apply_symm_apply ⟨_,hk⟩)
  let L := fiberComponentD B V C.g x
  let R := reader L
  have hr : C.frame h t = R z - (R a + R d) := by
    rw [← map_add,← map_sub]
    exact read_same _ (P.J x) (P.square x) _ (C.cr _ h) t.val _
      ((quotient_eq_iff (P.T01 x) _ _).mp ht)
  have er : R z = L v := by
    change (2:ℂ)⁻¹ • (L (v+v) + I • L 0) = L v
    rw [map_add,map_zero,smul_zero,add_zero,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  rw [er] at hr
  have hres : residual C A D x v = C.frame h t := by
    rw [hr]
    unfold residual defectVector
    let w : B × V := v
    have ef := direction_fst (E := B × V) C id (s := x) h mdifferentiableAt_id w
    have es := direction_snd (E := B × V) C id (s := x) h mdifferentiableAt_id w
    have hp : projected (B := B) (P := P) (E := B × V) id x w = b := by
      rw [projected,mfderiv_id]
      rfl
    rw [hp] at ef
    rw [mfderiv_id] at es
    refine congrArg₂ (· - ·) es ?_
    refine (congrArg (fun j => horizontal C A D j (C.c x)) ef).trans ?_
    change horizontal C A D ((mfderiv IC IC C.d (P.f x)) b) (C.c x) = R a + R d
    unfold horizontal ProductChart.field Linearization.coefficient
    rw [C.c.left_inv h,(C.over _ h).2,C.base_left (C.over _ h).1]
    rfl
  rw [hres, map_eq_zero_iff _ (C.frame h).injective,
    ← map_eq_zero_iff _ (includeVertical_injective P x),ht,map_sub,map_add,ea,ed,sub_eq_zero]
  rfl

theorem horizontalAt_iff_lifted (h : x ∈ C.c.source) (b : ComplexTangent B V x) :
    HorizontalAt (W := W) A D x b ↔ Lifted A D x b := by
  rw [horizontalAt_iff C A D h,residual_iff_liftedReal C A D h,residual_iff_liftedReal C A D h]
  rfl

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- The projected bracket characterization without any chart hypothesis
on the horizontal directions or on the resulting splitting. -/
theorem horizontal_quotient (L : Native.FiberConnection P W)
    (U : ∀ y, P.T10 y) (Z : ∀ y : X, ComplexTangent B V y)
    (hZ : SmoothComplexAt B V Z x)
    (hH : ∀ᶠ y in 𝓝 x, Lifted A D y (Z y))
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : P.T10 x) :
    (∃ b : ComplexTangent B V x, IsCommutator Z (fun y => (U y).val) x b ∧
      ∃ q : P.T01 x, Lifted A D x (b - a.val - q.val)) ↔
      L.complexCovariant (E := B × V) A D id U x (Z x) = a := by
  have ht : ∀ᶠ y in 𝓝 x, HorizontalAt (W := W) A D y (Z y) := by
    filter_upwards [hH] with y hy
    exact (horizontalAt_iff_lifted (L.chart y) A D (L.mem y) _).mpr hy
  rw [← horizontal_decomposition A D L U Z hZ ht hU]
  exact exists_congr fun b => and_congr_right fun _ => exists_congr fun q =>
    (horizontalAt_iff_lifted (L.chart x) A D (L.mem x) _).symm

end NonlinearBKNMorphism.Vertical.Native
