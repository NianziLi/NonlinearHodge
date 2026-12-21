import NonlinearBKNMorphism.Geometry.Correspondence.FrameIndependence
import NonlinearBKNMorphism.Geometry.Correspondence.MetricGraph

/-!
# Recovering the unshifted lifts in the product

Taking the complex-linear part of the flat lift and subtracting the
Higgs field recovers the lift used for the two ambient forms. The
orthogonality needed on the graph can thus be verified separately on
the two original bundles, without choosing a graph frame.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

/-- The complex-linear part of the total splitting minus the Higgs tensor. -/
def Horizontal.unshift (H : Horizontal P) (I : TotalJ P) (θ : HiggsTensor P) :
    Horizontal P where
  lift x := (2 : ℝ)⁻¹ • (H.lift x - (I.J x).comp ((H.lift x).comp
    (Complex.I • (LinearMap.id : B →ₗ[ℝ] B)))) - (verticalSpace B V P.f x).subtype.comp (θ.theta x)
  base x b := by
    have hv : bundleD (B := B) (V := V) P.f x (θ.theta x b).val = 0 := (θ.theta x b).property
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Submodule.subtype_apply, map_sub, map_smul, H.base, I.base, hv,
      smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, sub_zero]
    rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The antilinear part of the total splitting is vertical. -/
def Horizontal.anti (H : Horizontal P) (I : TotalJ P) (x : X) (r : B) :
    verticalSpace B V P.f x :=
  ⟨(2 : ℝ)⁻¹ • (H.lift x r + I.J x (H.lift x (Complex.I • r))), by
    rw [LinearMap.mem_ker, map_smul, map_add, H.base, I.base, H.base,
      smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]⟩

theorem Horizontal.decomposition (H : Horizontal P) (I : TotalJ P)
    (θ : HiggsTensor P) (x : X) (r : B) :
    H.lift x r = (H.unshift I θ).lift x r + (θ.theta x r).val + (H.anti I x r).val := by
  simp only [unshift, anti, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply]
  module

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

private theorem include_identify (x : X) (v : verticalSpace B V P.f x)
    (w : verticalSpace B W Q.f (F.map x)) :
    C.verticalInclusion x (C.identify x (v,w)) = (v.val,w.val) := by
  simp [verticalInclusion]

/-- The tangent to the graph minus the vertical derivative splits as
the pair of unshifted horizontal lifts. -/
theorem graph_horizontal (x : X) (a : RealT B V x) :
    graphVector F x a - C.verticalInclusion x (C.pMap θ η H G x a + C.qMap K x a) =
      ((H.unshift I θ).lift x (bundleD (B := B) (V := V) P.f x a),
       (G.unshift K η).lift (F.map x) (bundleD (B := B) (V := V) P.f x a)) := by
  have half (y : E x) : (2 : ℂ)⁻¹ • y = (2 : ℝ)⁻¹ • y := by
    rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have eg : graphVector F x a = (a, F.d x a) := F.d_graph x a
  rw [eg]
  simp only [pMap, tMap, qMap, differentialMap, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.coe_coe, Function.prod, half, SmoothMorphism.graphDu,
    ← C.complex, map_add, map_smul, map_sub, include_identify, ← I.vertical, ← K.vertical]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, SmoothMorphism.dbar, Horizontal.unshift,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Submodule.subtype_apply, Submodule.coe_zero, I.base, I.square] <;> module

theorem first_horizontal (x : X) (i : Fin n) :
    C.liftFirst K θ η H G x i =
      ((H.unshift I θ).lift x (bundleD (B := B) (V := V) P.f x (C.frame x i)),
       (G.unshift K η).lift (F.map x) (bundleD (B := B) (V := V) P.f x (C.frame x i))) :=
  C.graph_horizontal K θ η H G x (C.frame x i)

theorem second_horizontal (x : X) (i : Fin n) :
    C.liftSecond K θ η H G x i =
      ((H.unshift I θ).lift x (Complex.I • bundleD (B := B) (V := V) P.f x (C.frame x i)),
       (G.unshift K η).lift (F.map x) (Complex.I • bundleD (B := B) (V := V) P.f x (C.frame x i))) := by
  have eq := C.graph_horizontal K θ η H G x (I.J x (C.frame x i))
  rw [pMap_rotate, qMap_rotate, ← sub_eq_add_neg, ← smul_sub, I.base] at eq
  exact eq

/-- The apparent dependence of the conjugate Higgs coefficient on the
differential of the morphism cancels identically. -/
theorem bar_pair (x : X) (a : RealT B V x) :
    C.bMap K H G x a = C.identify x
      (H.anti I x (bundleD (B := B) (V := V) P.f x a),
       G.anti K (F.map x) (bundleD (B := B) (V := V) P.f x a)) := by
  have half (y : E x) : (2 : ℂ)⁻¹ • y = (2 : ℝ)⁻¹ • y := by
    rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [bMap, qMap, differentialMap, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_mk,
    AddHom.coe_mk, half, SmoothMorphism.graphDu, ← C.complex, ← map_add (C.identify x),
    ← map_smul (C.identify x), ← map_sub (C.identify x)]
  apply congrArg (C.identify x)
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Submodule.coe_zero, SmoothMorphism.dbar,
      Horizontal.anti, ← I.vertical, ← K.vertical, I.base, I.square, map_sub] <;> module

end GraphChart

end
end NonlinearBKNMorphism.Graphs
