import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernHorizontal

/-! # The (1,0) and (0,1) components of the global Chern splitting -/

noncomputable section
open Complex
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0) {f : X → S}

/-- Recover split complex coordinates from a pair of real and imaginary tangent vectors. -/
theorem complexifiedValue_split_pair {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] (a b : W) :
    complexifiedValue ((1/2 : ℝ) • (a+b)) (-((1/2 : ℝ) • (I • a - I • b))) =
      (a,toConj b) := by
  have e : I • (-((1/2 : ℝ) • (I • a - I • b))) = (1/2 : ℝ) • (a-b) := by
    rw [smul_neg, smul_comm I (1/2 : ℝ), smul_sub, smul_smul, smul_smul, I_mul_I,
      neg_one_smul, neg_one_smul, ← smul_neg]
    simp [smul_sub, sub_eq_add_neg, add_comm]
  refine Prod.ext ?_ ?_
  · change (1/2 : ℝ) • (a+b) + I • _ = a
    rw [e]
    module
  · apply congrArg (toConj (F := W))
    change (1/2 : ℝ) • (a+b) - I • _ = b
    rw [e]
    module

theorem realProductLift_split (D : OperatorCoefficients B K) (p : B × V) (b : B) :
    complexifiedValue ((1/2 : ℝ) • realProductLift direct D p b)
      (-((1/2 : ℝ) • realProductLift direct D p (I • b))) =
      chernHorizontal direct D p b := by
  have sum (u : B) : realProductLift direct D p u =
      holBlock direct D p u + vertical01 D p (toConj u) := by
    refine Prod.ext ?_ rfl
    change u = u + 0
    simp
  have hi : realProductLift direct D p (I • b) =
      I • holBlock direct D p b - I • vertical01 D p (toConj b) := by
    rw [sum, toConj_smul, map_smul, map_smul]
    simp [Complex.star_def, sub_eq_add_neg]
  rw [sum b, hi, complexifiedValue_split_pair]
  rfl

variable (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)

/-- A pair of real tangent vectors encodes the (1,0) part in the intrinsic
real complexification of the total tangent space. -/
def TangentUnitaryAtlas.horizontal10 (x : X) (b : B) : E × E :=
  ((1/2 : ℝ) • A.horizontal direct x b, -((1/2 : ℝ) • A.horizontal direct x (I • b)))

/-- Actual chart representative of the intrinsic (1,0) lift. -/
def TangentUnitaryAtlas.inChart10 (i : ι) (x : (A.charts i).chart.source) (b : B) :
    SplitComplexification (B × V) :=
  complexifiedValue ((A.charts i).jac x (A.horizontal10 direct x.val b).1)
    ((A.charts i).jac x (A.horizontal10 direct x.val b).2)

theorem TangentUnitaryAtlas.inChart10_eq (i : ι) (x : (A.charts i).chart.source) (b : B) :
    A.inChart10 direct i x b =
      chernHorizontal direct (A.coeff i) ((A.charts i).chart x.val) ((A.charts i).baseJac x b) := by
  change complexifiedValue ((A.charts i).jac x ((1/2 : ℝ) • A.horizontal direct x.val b))
    ((A.charts i).jac x (-((1/2 : ℝ) • A.horizontal direct x.val (I • b)))) = _
  erw [map_smul, map_neg, map_smul, A.horizontal_chart direct i x b,
    A.horizontal_chart direct i x (I • b), map_smul]
  exact realProductLift_split direct _ _ _

/-- In the quotient tangent the conjugate of the globally constructed
lift is exactly the prescribed Dolbeault operator. -/
theorem TangentUnitaryAtlas.global_purity (i : ι) (x : (A.charts i).chart.source) (b : B) :
    quotientProjection (LinearMap.fst ℂ B V) (conjugateVector (A.inChart10 direct i x b)) =
      (productDbar (A.coeff i) ((A.charts i).chart x.val)).val (toConj ((A.charts i).baseJac x b)) := by
  rw [A.inChart10_eq direct i x b]
  rfl

end NonlinearHodge.PaperGeometry.ChernConnection
