import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerGlobalAffine
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault

/-! # Kähler lifts inducing a prescribed Dolbeault operator -/

noncomputable section
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault ComplexConnections KahlerParallel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S] {f : X → S} {U : OpenCover X ι}

local notation "Proj" => TangentSequence.projection (E := E) (B := B) f
local notation "RealLifts" => RealTangentLifts (E := E) (B := B) f
abbrev TangentDolbeaultOperators (f : X → S) :=
  ∀ x : X, DolbeaultOperator (TangentSequence.projection (E := E) (B := B) f x)

local notation "Operators" => TangentDolbeaultOperators (E := E) (B := B) f

/-- The projected lift of a conjugate base tangent. Its first
coordinate is the anti-complex-linear block of the actual real lift. -/
def liftDolbeault (H : RealLifts) : Operators :=
  fun x => by
    let L : B →L[ℝ] E := LinearMap.toContinuousLinearMap (H x).val
    let A := LocalDolbeault.antiPart L
    refine ⟨{ toFun := fun w => (A (ofConj w),w)
              map_add' := fun u v => Prod.ext (map_add A (ofConj u) (ofConj v)) rfl
              map_smul' := ?_ }, ?_⟩
    · intro c w
      apply Prod.ext
      · change A (ofConj (c • w)) = c • A (ofConj w)
        change A ((starRingEnd ℂ c) • (ofConj w : B)) = c • A (ofConj w)
        rw [LocalDolbeault.antiPart_smul]
        simp only [A, starRingEnd_apply, star_star]
      · rfl
    · refine ⟨fun w => ?_, fun _ => rfl⟩
      have base (b : B) : Proj x (L b) = b := (H x).property b
      change Proj x (A (ofConj w)) = 0
      erw [LocalDolbeault.antiPart_apply, map_smul, map_add, map_smul, base, base,
        smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem liftDolbeault_apply (H : RealLifts) (x : X) (b : B) :
    (liftDolbeault H x).val (toConj b) =
      ((2 : ℂ)⁻¹ • ((H x).val b + Complex.I • (H x).val (Complex.I • b)), toConj b) :=
  rfl

/-- The conjugate base lift maps to the induced Dolbeault operator
under the quotient by the conjugate vertical tangent. -/
theorem liftDolbeault_eq_quotient (H : RealLifts) (x : X) (b : B) :
    let a := ((liftDolbeault H x).val (toConj b)).1
    quotientProjection (Proj x) (a, toConj ((H x).val b - a)) =
      (liftDolbeault H x).val (toConj b) := by
  intro a
  apply Prod.ext
  · rfl
  · have base : Proj x ((H x).val b) = b := (H x).property b
    have vert : Proj x a = 0 := (liftDolbeault H x).property.1 (toConj b)
    change toConj (Proj x ((H x).val b - a)) = ((liftDolbeault H x).val (toConj b)).2
    erw [map_sub, base, vert, sub_zero, (liftDolbeault H x).property.2]

/-- A complex-linear vertical correction leaves the induced Dolbeault
operator fixed. -/
theorem liftDolbeault_translate (H : RealLifts) (D : TangentCorrections (E := E) (B := B) f) :
    liftDolbeault (translateRealLift H D) = liftDolbeault H := by
  funext x
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  let b : B := ofConj w
  change (liftDolbeault (translateRealLift H D) x).val (toConj b) =
    (liftDolbeault H x).val (toConj b)
  rw [liftDolbeault_apply, liftDolbeault_apply]
  refine Prod.ext ?_ (by rfl)
  change (2 : ℂ)⁻¹ • ((D x b).val + (H x).val b +
    Complex.I • ((D x (Complex.I • b)).val + (H x).val (Complex.I • b))) =
    (2 : ℂ)⁻¹ • ((H x).val b + Complex.I • (H x).val (Complex.I • b))
  have rot : (D x (Complex.I • b)).val = Complex.I • (D x b).val := by
    erw [map_smul]
    rfl
  erw [rot, smul_add Complex.I, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
  congr 1
  abel

/-- Equality of the induced quotient operators determines exactly the
affine class of lifts differing by complex-linear vertical forms. -/
theorem liftDolbeault_eq_iff_translate (H₀ H : RealLifts) :
    liftDolbeault H = liftDolbeault H₀ ↔
      ∃ D : TangentCorrections (E := E) (B := B) f, translateRealLift H₀ D = H := by
  refine ⟨fun h => ?_, fun ⟨D,h⟩ => h ▸ liftDolbeault_translate H₀ D⟩
  let R (x : X) : B →ₗ[ℝ] E := (H x).val - (H₀ x).val
  have anti (x : X) (b : B) :
      (H x).val b + Complex.I • (H x).val (Complex.I • b) =
      (H₀ x).val b + Complex.I • (H₀ x).val (Complex.I • b) := by
    have e : ((liftDolbeault H x).val (toConj b)).1 =
        ((liftDolbeault H₀ x).val (toConj b)).1 :=
      congrArg (fun F : Operators => ((F x).val (toConj b)).1) h
    rw [liftDolbeault_apply, liftDolbeault_apply] at e
    have e' := congrArg ((2 : ℂ) • ·) e
    simpa only [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul] using e'
  have I_linear (x : X) (b : B) : R x (Complex.I • b) = Complex.I • R x b := by
    have e : R x b + Complex.I • R x (Complex.I • b) = 0 := by
      change (H x).val b - (H₀ x).val b +
        Complex.I • ((H x).val (Complex.I • b) - (H₀ x).val (Complex.I • b)) = 0
      rw [smul_sub, sub_add_sub_comm, anti, sub_self]
    have z := congrArg (Complex.I • ·) e
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero,
      ← sub_eq_add_neg] at z
    exact (sub_eq_zero.mp z).symm
  let L (x : X) : B →ₗ[ℂ] E :=
    { toFun := R x
      map_add' := map_add (R x)
      map_smul' := fun c b => by
        change R x (c • b) = c • R x b
        rw [complex_smul_split c b, complex_smul_split c (R x b), map_add, map_smul, map_smul, I_linear] }
  let D : TangentCorrections (E := E) (B := B) f := fun x =>
    (L x).codRestrict (TangentSequence.Vertical (E := E) (B := B) f x) (by
      intro b
      change Proj x ((H x).val b - (H₀ x).val b) = 0
      erw [map_sub, show Proj x ((H x).val b) = b from (H x).property b,
        show Proj x ((H₀ x).val b) = b from (H₀ x).property b, sub_self])
  refine ⟨D, ?_⟩
  funext x
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change ((H x).val b - (H₀ x).val b) + (H₀ x).val b = (H x).val b
  exact sub_add_cancel _ _

variable (k : Atlas (E := E) (B := B) f U V)
  {m : ∀ x : X, TangentSequence.Vertical (E := E) (B := B) f x →
    TangentSequence.Vertical (E := E) (B := B) f x → ℝ}
  (M : k.FiberMetricCoordinates m)

/-- Real Kähler connections inducing the given Dolbeault operator on
the quotient by the conjugate vertical tangent. -/
def KahlerLiftsInducing (d : Operators) :=
  {H : RealLifts // liftDolbeault H = d ∧ k.IsKahlerRealLift M H}

/-- Lemma 4.9 for the actual tangent sequence in the adapted atlas,
with a prescribed Dolbeault operator. -/
def kahlerLiftsInducing_torsor
    (hm : ∀ i (x : U.U i), DifferentiableAt ℝ (M.metric i) (k.chart i x.val))
    (d : Operators) [Nonempty (k.KahlerLiftsInducing M d)] :
    AddTorsor (k.parallelOneForms M) (k.KahlerLiftsInducing M d) := by
  let H₀ : k.KahlerLiftsInducing M d := Classical.choice inferInstance
  let e : k.KahlerLiftsInducing M d ≃ k.KahlerLifts M H₀.val :=
    { toFun := fun H => ⟨H.val, (liftDolbeault_eq_iff_translate H₀.val H.val).mp
        (H.property.1.trans H₀.property.1.symm), H.property.2⟩
      invFun := fun H => ⟨H.val, ((liftDolbeault_eq_iff_translate H₀.val H.val).mpr
        H.property.1).trans H₀.property.1, H.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Nonempty (k.KahlerLifts M H₀.val) := ⟨e H₀⟩
  letI T := k.kahlerLiftTorsor M hm (H₀ := H₀.val)
  letI : VAdd (k.parallelOneForms M) (k.KahlerLifts M H₀.val) := T.toVAdd
  refine {
    vadd := fun A H => e.symm (A +ᵥ e H)
    vsub := fun H J => e H -ᵥ e J
    add_vadd := ?_
    zero_vadd := ?_
    vsub_vadd' := ?_
    vadd_vsub' := ?_ }
  · intro A D H
    change e.symm ((A + D) +ᵥ e H) = e.symm (A +ᵥ e (e.symm (D +ᵥ e H)))
    simp only [Equiv.apply_symm_apply, add_vadd]
  · intro H
    change e.symm ((0 : k.parallelOneForms M) +ᵥ e H) = H
    simp
  · intro H J
    change e.symm ((e H -ᵥ e J) +ᵥ e J) = H
    simp
  · intro A H
    change e (e.symm (A +ᵥ e H)) -ᵥ e H = A
    simp

/-- The affine action on connections is the actual translation of
their tangent splittings. -/
theorem kahlerLiftsInducing_vadd_val
    (hm : ∀ i (x : U.U i), DifferentiableAt ℝ (M.metric i) (k.chart i x.val))
    (d : Operators) [Nonempty (k.KahlerLiftsInducing M d)]
    (D : k.parallelOneForms M) (H : k.KahlerLiftsInducing M d) :
    letI T := k.kahlerLiftsInducing_torsor M hm d
    letI : VAdd (k.parallelOneForms M) (k.KahlerLiftsInducing M d) := T.toVAdd
    (D +ᵥ H).val = translateRealLift H.val D.val := rfl

/-- Affine subtraction is pointwise subtraction of the horizontal
lifts, evaluated at a tangent direction of the base. -/
theorem kahlerLiftsInducing_vsub_apply
    (hm : ∀ i (x : U.U i), DifferentiableAt ℝ (M.metric i) (k.chart i x.val))
    (d : Operators) [Nonempty (k.KahlerLiftsInducing M d)]
    (H J : k.KahlerLiftsInducing M d) (x : X) (b : B) :
    letI := k.kahlerLiftsInducing_torsor M hm d
    (((H -ᵥ J : k.parallelOneForms M).val x) b).val = (H.val x).val b - (J.val x).val b := by
  letI := k.kahlerLiftsInducing_torsor M hm d
  have e : translateRealLift J.val (H -ᵥ J : k.parallelOneForms M).val = H.val :=
    (k.kahlerLiftsInducing_vadd_val M hm d (H -ᵥ J) J).symm.trans
      (congrArg Subtype.val (vsub_vadd H J))
  apply eq_sub_of_add_eq
  exact congrArg (fun L : RealLifts => (L x).val b) e

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
