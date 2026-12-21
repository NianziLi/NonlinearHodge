import NonlinearBKNMorphism.Geometry.Correspondence.NormalLifts

/-!
# The symplectic connection on the graph

The pullback to the graph of the sum of the two ambient forms is
nondegenerate in the vertical directions. Its symplectic horizontal
lift is the lift obtained by removing the tangential component of the
variation. This identifies it independently of all frame choices.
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

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

/-- The orthogonal representative is real linear in the base vector. -/
def normalPairMap (x : X) : B →ₗ[ℝ] E x where
  toFun := C.normalPair K θ η H G x
  map_add' a b := by
    simp only [normalPair, map_add]
    abel
  map_smul' r a := by
    simp only [normalPair, map_smul, ← smul_add, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- The corrected lifts assemble into a real splitting on the source. -/
def normalHorizontal : Horizontal P where
  lift x := {
    toFun := C.normalLift K θ η H G x
    map_add' a b := by
      simp only [normalLift, map_add, Prod.fst_add]
      abel
    map_smul' r a := by
      have hp (u : E x) : (C.tangent x).starProjection (r • u) =
          r • ((C.tangent x).starProjection u) := by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
      simp only [normalLift, map_smul, ← smul_add, RingHom.id_apply,
        hp, Prod.smul_fst, smul_sub]
  }
  base := C.normalLift_base K θ η H G

theorem normalHorizontal_apply (x : X) (r : B) :
    (C.normalHorizontal K θ η H G).lift x r = C.normalLift K θ η H G x r := rfl

end GraphChart

namespace SmoothMorphism

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)

/-- Pullback to the graph, using the differential of the original map. -/
def graphForm (F : SmoothMorphism P Q)
    (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (x : X) : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  ω₁ x + (ω₂ (F.map x)).compl₁₂ (F.d x) (F.d x)

include d e

theorem graphForm_alt (x : X) : (F.graphForm ω₁ ω₂ x).IsAlt := by
  intro a
  simp only [graphForm, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    d.alt x a, e.alt _ (F.d x a), add_zero]

/-- The horizontal lift is orthogonal for the actual sum of pullbacks. -/
theorem graphForm_orthogonal (x : X) (r : B) (v : verticalSpace B V P.f x) :
    F.graphForm ω₁ ω₂ x ((F.unitaryChart metric hf).normalLift K θ η H G x r) v.val = 0 := by
  let C := F.unitaryChart metric hf
  let u := C.identify x (v, F.dv x v)
  have hv : C.verticalInclusion x u = (v.val, F.d x v.val) := by
    simp [u, GraphChart.verticalInclusion]
  have ht : u ∈ C.tangent x := (C.image x _).mpr rfl
  have hp := C.normalPair_mem K θ η H G x r
  have hzero := (Submodule.mem_orthogonal' _ _).mp hp u ht
  have res (a b : F.HilbertPair x) :
      GraphChart.ambientForm ω₁ ω₂ F x (C.verticalInclusion x a)
        (C.verticalInclusion x b) = (inner ℂ a b).im := by
    let y := (C.identify x).symm a
    let z := (C.identify x).symm b
    change ω₁ x y.1.val z.1.val + ω₂ (F.map x) y.2.val z.2.val = _
    rw [d.res, e.res, ← Complex.add_im, ← (F.unitaryChart_isUnitaryFor metric hf).isometric]
    simp [y, z, C]
  change GraphChart.ambientForm ω₁ ω₂ F x
    (C.normalLift K θ η H G x r, F.d x (C.normalLift K θ η H G x r))
    (v.val, F.d x v.val) = 0
  rw [C.graph_normal_lift, ← hv, map_add, LinearMap.add_apply, res, hzero,
    Complex.zero_im, add_zero, hv]
  change ω₁ x _ v.val + ω₂ (F.map x) _ (F.dv x v).val = 0
  rw [d.orth, e.orth, add_zero]

include hf

theorem graphForm_vertical_positive (x : X) (v : verticalSpace B V P.f x) (hv : v ≠ 0) :
    0 < F.graphForm ω₁ ω₂ x v.val (P.J x v).val := by
  change 0 < ω₁ x v.val (P.J x v).val + ω₂ (F.map x) (F.dv x v).val (F.dv x (P.J x v)).val
  rw [hf, d.res, e.res, (metric.first x).linear_I, (metric.second (F.map x)).linear_I,
    Complex.I_mul_im, Complex.I_mul_im]
  apply add_pos_of_pos_of_nonneg ((metric.first x).pos v hv)
  by_cases h : F.dv x v = 0
  · simp [h]
  · exact ((metric.second _).pos _ h).le

theorem graphForm_vertical_nondegenerate (x : X) (v : verticalSpace B V P.f x)
    (h : ∀ w : verticalSpace B V P.f x, F.graphForm ω₁ ω₂ x v.val w.val = 0) :
    v = 0 := by
  by_contra hn
  exact (F.graphForm_vertical_positive hf d e x v hn).ne' (h (P.J x v))

/-- Uniqueness compares the constructed lift with any other horizontal
lift specified by its projection and graph orthogonality. -/
theorem graphForm_unique (x : X) (r : B) (a : RealT B V x)
    (ha : bundleD (B := B) (V := V) P.f x a = r)
    (ho : ∀ v : verticalSpace B V P.f x, F.graphForm ω₁ ω₂ x a v.val = 0) :
    a = (F.unitaryChart metric hf).normalLift K θ η H G x r := by
  let t := (F.unitaryChart metric hf).normalLift K θ η H G x r
  let v : verticalSpace B V P.f x := ⟨a - t, by
    rw [LinearMap.mem_ker, map_sub, ha, show bundleD (B := B) (V := V) P.f x t = r from
      (F.unitaryChart metric hf).normalLift_base K θ η H G x r, sub_self]⟩
  have hv : v = 0 := by
    apply F.graphForm_vertical_nondegenerate hf d e x
    intro w
    change F.graphForm ω₁ ω₂ x (a - t) w.val = 0
    rw [map_sub, LinearMap.sub_apply, ho, F.graphForm_orthogonal hf d e x r w, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val hv)

end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
