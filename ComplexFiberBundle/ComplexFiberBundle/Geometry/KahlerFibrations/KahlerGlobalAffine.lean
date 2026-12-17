import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftAt
import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerAtlasOverlap

/-! # The affine space of Kähler lifts of the actual tangent projection -/

noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault RelativeSymplectic KahlerParallel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S]
  [ChartedSpace B S] {f : X → S} {U : OpenCover X ι}
  (k : Atlas (E := E) (B := B) f U V)

local notation "Proj" => TangentSequence.projection (E := E) (B := B) f
local notation "Vert" => TangentSequence.Vertical (E := E) (B := B) f
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
abbrev TangentCorrections (f : X → S) :=
  ∀ x : X, TangentSequence.Coefficient (E := E) (B := B) f x

abbrev RealTangentLifts (f : X → S) :=
  ∀ x : X, Splittings.Splitting ((TangentSequence.projection (E := E) (B := B) f x).restrictScalars ℝ)

local notation "Adjustments" => TangentCorrections (E := E) (B := B) f
local notation "RealLifts" => RealTangentLifts (E := E) (B := B) f

/-- Translation adds a complex-linear vertical correction to a real
right inverse of the actual tangent projection. -/
def translateRealLift (H : RealLifts) (D : Adjustments) : RealLifts :=
  fun x => ⟨(((Vert x).subtype.comp (D x)).restrictScalars ℝ) + (H x).val, by
    intro b
    change Proj x ((D x b).val + (H x).val b) = b
    rw [map_add, (D x b).property, zero_add]
    exact (H x).property b⟩

omit [NormedSpace ℝ B] in
theorem translateRealLift_zero (H : RealLifts) : translateRealLift H 0 = H := by
  funext x
  apply Subtype.ext
  ext b
  change (0 : TangentSpace 𝓘(ℂ,E) x) + (H x).val b = (H x).val b
  exact zero_add _

omit [NormedSpace ℝ B] in
theorem translateRealLift_add (H : RealLifts) (D A : Adjustments) :
    translateRealLift H (D + A) = translateRealLift (translateRealLift H A) D := by
  funext x
  apply Subtype.ext
  ext b
  change ((D x b).val + (A x b).val) + (H x).val b = (D x b).val + ((A x b).val + (H x).val b)
  exact add_assoc _ _ _

omit [NormedSpace ℝ B] in
theorem translateRealLift_injective (H : RealLifts) : Function.Injective (translateRealLift H) := by
  intro D A e
  funext x
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  refine add_right_cancel (b := (H x).val b) ?_
  exact congrArg (fun L : RealLifts => (L x).val b) e

/-- The vertical coordinate of a real lift in an adapted chart,
with the input expressed in base coordinates. -/
def chartRealLift (H : RealLifts) (i : ι) (b : B) (q : B × V) : V := by
  classical
  exact if h : q ∈ (k.chart i).target then
    let y : U.U i := ⟨(k.chart i).symm q, show (k.chart i).symm q ∈ (↑(U.U i) : Set X) from
      k.source i ▸ (k.chart i).map_target h⟩
    (k.totalD i y ((H y.val).val ((k.baseD i y).symm b))).2
  else 0

omit [NormedSpace ℝ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The lift in chart coordinates has the prescribed base direction
and the vertical coordinate read from the actual tangent map. -/
theorem chartRealLift_coordinates (H : RealLifts) (i : ι) (x : U.U i) (b : B) :
    k.totalD i x ((H x.val).val ((k.baseD i x).symm b)) =
      (b,k.chartRealLift H i b (k.chart i x.val)) := by
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have ht := (k.chart i).map_source hs
  let y : U.U i := ⟨(k.chart i).symm (k.chart i x.val),
    show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from k.source i ▸ (k.chart i).map_target ht⟩
  have eq : y = x := Subtype.ext ((k.chart i).left_inv hs)
  apply Prod.ext
  · change (k.totalD i x ((H x.val).val ((k.baseD i x).symm b))).1 = b
    erw [k.base_block]
    have h := (H x.val).property ((k.baseD i x).symm b)
    change Proj x.val ((H x.val).val ((k.baseD i x).symm b)) = _ at h
    erw [h, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [chartRealLift, dif_pos ht]
    change (k.totalD i x ((H x.val).val ((k.baseD i x).symm b))).2 =
      (k.totalD i y ((H y.val).val ((k.baseD i y).symm b))).2
    rw [eq]

/-- Express a vertical-valued one-form in the actual chart frames. -/
def chartCorrection (i : ι) : Adjustments →ₗ[ℂ] LiftCoefficient B V where
  toFun D :=
    { toFun b q := k.coefficientFiberField D i b q.1 q.2
      map_add' := by
        intro b c
        funext q
        rcases q with ⟨s,z⟩
        classical
        by_cases h : (s,z) ∈ (k.chart i).target <;> simp [coefficientFiberField, h, map_add]
        erw [map_add, map_add]
      map_smul' := by
        intro a b
        funext q
        rcases q with ⟨s,z⟩
        classical
        by_cases h : (s,z) ∈ (k.chart i).target <;> simp [coefficientFiberField, h]
        erw [map_smul, map_smul] }
  map_add' D A := by
    apply LinearMap.ext
    intro b
    funext q
    rcases q with ⟨s,z⟩
    classical
    change k.coefficientFiberField (D + A) i b s z =
      k.coefficientFiberField D i b s z + k.coefficientFiberField A i b s z
    by_cases h : (s,z) ∈ (k.chart i).target <;> simp [coefficientFiberField, h, map_add]
    erw [← map_add]
    rfl
  map_smul' a D := by
    ext b q
    rcases q with ⟨s,z⟩
    classical
    change k.coefficientFiberField (a • D) i b s z = a • k.coefficientFiberField D i b s z
    by_cases h : (s,z) ∈ (k.chart i).target <;> simp [coefficientFiberField, h]
    erw [← map_smul]
    rfl

omit [NormedSpace ℝ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Translating an actual lift adds the chart coefficients of the
one-form. The base component of the lift is fixed by the right-inverse
condition. -/
theorem chartRealLift_translate (H : RealLifts) (D : Adjustments) (i : ι) :
    k.chartRealLift (translateRealLift H D) i =
      fun b => k.chartRealLift H i b + k.chartCorrection i D b := by
  funext b q
  rcases q with ⟨s,z⟩
  change k.chartRealLift (translateRealLift H D) i b (s,z) =
    k.chartRealLift H i b (s,z) + k.coefficientFiberField D i b s z
  classical
  by_cases h : (s,z) ∈ (k.chart i).target
  · simp only [chartRealLift, coefficientFiberField, dif_pos h]
    let y : U.U i := ⟨(k.chart i).symm (s,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
      k.source i ▸ (k.chart i).map_target h⟩
    let a := (k.baseD i y).symm b
    change (k.totalD i y ((D y.val a).val + (H y.val).val a)).2 =
      (k.totalD i y ((H y.val).val a)).2 + (k.totalD i y (D y.val a).val).2
    erw [map_add, Prod.snd_add, add_comm]
  · simp [chartRealLift, coefficientFiberField, h]

variable {m : ∀ x : X, TangentSequence.Vertical (E := E) (B := B) f x →
  TangentSequence.Vertical (E := E) (B := B) f x → ℝ} (M : k.FiberMetricCoordinates m)

/-- The fiberwise Kähler lift equations in the adapted chart germs. -/
def IsKahlerRealLift (H : RealLifts) : Prop :=
  ∀ i (x : U.U i), IsKahlerLiftAt (M.metric i) (k.chart i x.val) (k.chartRealLift H i)

omit [IsScalarTower ℝ ℂ V] in
/-- Metric preservation in the chart equations applies to the lift of
any differentiable base field, tested on arbitrary vertical fields. -/
theorem IsKahlerRealLift.preservesVerticalMetric {H : RealLifts}
    (h : k.IsKahlerRealLift M H) (i : ι) (x : U.U i) (b : B → B)
    {A C : B × V → V}
    (hg : DifferentiableAt ℝ (M.metric i) (k.chart i x.val))
    (hA : DifferentiableAt ℝ A (k.chart i x.val))
    (hC : DifferentiableAt ℝ C (k.chart i x.val))
    (hH : DifferentiableAt ℝ (fun q : B × V => (b q.1,k.chartRealLift H i (b q.1) q))
      (k.chart i x.val)) :
    verticalMetricLie (M.metric i) (fun q : B × V => (b q.1,k.chartRealLift H i (b q.1) q))
      A C (k.chart i x.val) = 0 := by
  let p := k.chart i x.val
  rw [verticalMetricLie_lift_eq (M.metric i) (k.chartRealLift H i) b hg hA hC hH
    ((h i x (b p.1)).1.differentiableAt (by simp))]
  exact (h i x _).2.2 _ _

/-- Smooth vertical-valued base forms whose fiber fields are parallel. -/
def parallelOneForms : Submodule ℂ Adjustments :=
  ⨅ i, ⨅ x : U.U i, (parallelCorrectionsAt (M.leviCivita i x)).comap (k.chartCorrection i)

/-- A fixed Dolbeault class is presented by one real lift; all its
members differ from that lift by complex-linear vertical forms. -/
def KahlerLifts (H₀ : RealLifts) :=
  {H : RealLifts // (∃ D : Adjustments, translateRealLift H₀ D = H) ∧ k.IsKahlerRealLift M H}

private def referenceCoefficient {H₀ : RealLifts} (H : k.KahlerLifts M H₀) : Adjustments :=
  Classical.choose H.property.1

omit [IsScalarTower ℝ ℂ V] in
private theorem reference_translate {H₀ : RealLifts} (H : k.KahlerLifts M H₀) :
    translateRealLift H₀ (k.referenceCoefficient M H) = H.val :=
  Classical.choose_spec H.property.1

variable (hm : ∀ i (x : U.U i), DifferentiableAt ℝ (M.metric i) (k.chart i x.val))
include hm

/-- In the fixed class, the Kähler equations are preserved exactly by
the global one-forms with parallel fiber values. -/
theorem translate_isKahler_iff {H : RealLifts} (hH : k.IsKahlerRealLift M H)
    (D : Adjustments) :
    k.IsKahlerRealLift M (translateRealLift H D) ↔ D ∈ k.parallelOneForms M := by
  unfold IsKahlerRealLift parallelOneForms
  simp only [chartRealLift_translate, Submodule.mem_iInf, Submodule.mem_comap]
  exact forall_congr' (fun i => forall_congr' fun x =>
    isKahlerLiftAt_add_iff (M.leviCivita i x) (hm i x) (hH i x) (k.chartCorrection i D))

/-- The actual global difference of two lifts in the same class is
complex-linear and vertical. Under the Kähler equations it is parallel. -/
private theorem difference_is_parallel {H₀ : RealLifts} (H J : k.KahlerLifts M H₀) :
    k.referenceCoefficient M H - k.referenceCoefficient M J ∈ k.parallelOneForms M := by
  apply (k.translate_isKahler_iff M hm J.property.2 _).1
  rw [← k.reference_translate M J, ← translateRealLift_add, sub_add_cancel,
    k.reference_translate M H]
  exact H.property.2

/-- The set of actual Kähler lifts in a fixed Dolbeault class is an
affine space over the smooth parallel vertical-valued base forms. -/
def kahlerLiftTorsor {H₀ : RealLifts} [Nonempty (k.KahlerLifts M H₀)] :
    AddTorsor (k.parallelOneForms M) (k.KahlerLifts M H₀) where
  vadd D H := ⟨translateRealLift H.val D.val,
    ⟨⟨D.val + k.referenceCoefficient M H, by
      rw [translateRealLift_add, k.reference_translate M H]⟩,
      (k.translate_isKahler_iff M hm H.property.2 D.val).2 D.property⟩⟩
  vsub H J := ⟨k.referenceCoefficient M H - k.referenceCoefficient M J,
    k.difference_is_parallel M hm H J⟩
  zero_vadd H := Subtype.ext (translateRealLift_zero H.val)
  add_vadd D A H := Subtype.ext (translateRealLift_add H.val D.val A.val)
  vsub_vadd' H J := Subtype.ext (by
    change translateRealLift J.val (k.referenceCoefficient M H - k.referenceCoefficient M J) = H.val
    rw [← k.reference_translate M J, ← translateRealLift_add, sub_add_cancel,
      k.reference_translate M H])
  vadd_vsub' D H := Subtype.ext (by
    let H' : k.KahlerLifts M H₀ := ⟨translateRealLift H.val D.val,
      ⟨⟨D.val + k.referenceCoefficient M H, by
        rw [translateRealLift_add, k.reference_translate M H]⟩,
        (k.translate_isKahler_iff M hm H.property.2 D.val).2 D.property⟩⟩
    change k.referenceCoefficient M H' - k.referenceCoefficient M H = D.val
    have e : k.referenceCoefficient M H' = D.val + k.referenceCoefficient M H := by
      apply translateRealLift_injective H₀
      rw [k.reference_translate M H', translateRealLift_add, k.reference_translate M H]
    rw [e, add_sub_cancel_right])

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
