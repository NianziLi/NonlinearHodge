import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

noncomputable section

open Filter Set
open scoped Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/- Li–Sheng, proof of Proposition 5.23(ii), projective graph argument.
In local coordinates D on X, E is the space of tuples of forms through p,
A z is evaluation on the lift normalized by u, and i sends a tuple of
scalars to its multiples of u. Evaluation G at a fixed normalized lift
splits i. The parameter R encodes the incidence coordinates (G R, R - i (G R)). -/
def incidenceProjection (A : D → E →L[ℂ] D) (i : D →L[ℂ] E)
    (G : E →L[ℂ] D) (R : E) : E :=
  R - i (A (G R) R)

lemma incidenceProjection_differentiableAt
    (A : D → E →L[ℂ] D) (i : D →L[ℂ] E) (G : E →L[ℂ] D)
    (R : E) (hA : DifferentiableAt ℂ A (G R)) :
    DifferentiableAt ℂ (incidenceProjection A i G) R := by
  unfold incidenceProjection
  exact differentiableAt_id.sub (i.differentiableAt.comp R
    ((hA.comp R G.differentiableAt).clm_apply differentiableAt_id))

/-- At a common zero, an injective derivative of the incidence projection
forces the normalized equations to have injective derivative on X.
The affine lift σ varies only the point coordinate of the incidence chart. -/
lemma regular_projection_injective
    (A : D → E →L[ℂ] D) (i : D →L[ℂ] E) (G : E →L[ℂ] D)
    (s : Set D) (hs : IsOpen s) (hG : ∀ v, G (i v) = v)
    (hi : ∀ y ∈ s, ∀ v, A y (i v) = v)
    (L : E) (z : D) (hz : z ∈ s) (hA : DifferentiableAt ℂ A z)
    (hzero : A z L = 0)
    (hreg : ∀ R, G R ∈ s → incidenceProjection A i G R = L →
      Function.Injective (fderiv ℂ (incidenceProjection A i G) R)) :
    Function.Injective (fderiv ℂ (fun y => A y L) z) := by
  let σ : D → E := fun y => L + (i y - i (G L))
  have hσG : ∀ y, G (σ y) = y := by
    intro y
    simp only [σ, map_add, map_sub, hG, add_sub_cancel]
  have hproj : ∀ y ∈ s, incidenceProjection A i G (σ y) = L - i (A y L) := by
    intro y hy
    unfold incidenceProjection
    rw [hσG]
    simp only [σ, map_add, map_sub, hi y hy, add_sub_add_right_eq_sub]
  have hzG : G (σ z) ∈ s := by rwa [hσG]
  have hzL : incidenceProjection A i G (σ z) = L := by
    rw [hproj z hz, hzero, map_zero, sub_zero]
  have hinj := hreg (σ z) hzG hzL
  have hσ : HasFDerivAt σ i z := by
    exact (i.hasFDerivAt.sub_const (i (G L))).const_add L
  have hP := incidenceProjection_differentiableAt A i G (σ z)
    (by rwa [hσG])
  have hB : DifferentiableAt ℂ (fun y => A y L) z :=
    hA.clm_apply (differentiableAt_const L)
  have heq : (incidenceProjection A i G ∘ σ) =ᶠ[𝓝 z]
      (fun y => L - i (A y L)) := by
    filter_upwards [hs.mem_nhds hz] with y hy
    exact hproj y hy
  have hder := (hP.hasFDerivAt.comp z hσ).unique
    (((i.hasFDerivAt.comp z hB.hasFDerivAt).const_sub L).congr_of_eventuallyEq heq)
  have hval (v : D) :
      fderiv ℂ (incidenceProjection A i G) (σ z) (i v) =
        -(i (fderiv ℂ (fun y => A y L) z v)) := by
    exact congrArg (fun T : D →L[ℂ] E => T v) hder
  intro v w hvw
  have hiv : i v = i w := by
    apply hinj
    rw [hval, hval, hvw]
  simpa only [hG] using congrArg G hiv

open MeasureTheory MeasureTheory.Measure

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Equal-dimensional Sard applied to the underlying real derivative.
A complex kernel vector is also a real kernel vector. The critical set
need not be measurable for the outer-measure conclusion. -/
lemma ae_regular_value (μ : Measure E) [IsAddHaarMeasure μ]
    (f : E → E) (s : Set E) (hf : ∀ x ∈ s, DifferentiableAt ℂ f x) :
    ∀ᵐ L ∂μ, ∀ x ∈ s, f x = L → Function.Injective (fderiv ℂ f x) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let C : Set E := {x | x ∈ s ∧ ¬ Function.Injective (fderiv ℂ f x)}
  let T : E → E →L[ℝ] E := fun x => (fderiv ℂ f x).restrictScalars ℝ
  have hT : ∀ x ∈ C, HasFDerivWithinAt f (T x) C x := by
    intro x hx
    exact ((hf x hx.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ x ∈ C, (T x).det = 0 := by
    intro x hx
    change (T x).toLinearMap.det = 0
    by_contra h
    have hu : IsUnit (T x).toLinearMap := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr h
    apply hx.2
    change Function.Injective (T x).toLinearMap
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    have hl : Function.LeftInverse (↑(u⁻¹) : Module.End ℝ E)
        (↑u : Module.End ℝ E) := by
      intro v
      change (↑(u⁻¹) * ↑u : Module.End ℝ E) v = v
      rw [Units.inv_mul]
      rfl
    exact hl.injective
  have hnull : μ (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (μ := μ) (f := f) (s := C) (f' := T) <;> assumption
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro L hL
  by_contra hout
  apply hL
  intro x hx heq
  by_contra hn
  exact hout ⟨x, ⟨hx, hn⟩, heq⟩

/-- Almost every tuple of forms is transverse at all common zeros in a
single normalized incidence chart, including zero-dimensional charts. -/
lemma ae_transverse_in_chart [FiniteDimensional ℂ D]
    (μ : Measure E) [IsAddHaarMeasure μ]
    (A : D → E →L[ℂ] D) (i : D →L[ℂ] E) (G : E →L[ℂ] D)
    (s : Set D) (hs : IsOpen s) (hG : ∀ v, G (i v) = v)
    (hi : ∀ y ∈ s, ∀ v, A y (i v) = v)
    (hA : ∀ y ∈ s, DifferentiableAt ℂ A y) :
    ∀ᵐ L ∂μ, ∀ z ∈ s, A z L = 0 →
      Function.Bijective (fderiv ℂ (fun y => A y L) z) := by
  have hp : ∀ R ∈ G ⁻¹' s, DifferentiableAt ℂ (incidenceProjection A i G) R := by
    intro R hR
    exact incidenceProjection_differentiableAt A i G R (hA (G R) hR)
  filter_upwards [ae_regular_value μ (incidenceProjection A i G) (G ⁻¹' s) hp]
    with L hL
  intro z hz hzero
  have hinj := regular_projection_injective A i G s hs hG hi L z hz
    (hA z hz) hzero hL
  let T : D →ₗ[ℂ] D := (fderiv ℂ (fun y => A y L) z).toLinearMap
  have hiff : Function.Injective T ↔ Function.Surjective T :=
    LinearMap.injective_iff_surjective
  exact ⟨hinj, hiff.mp hinj⟩

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end


noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The parameter space of tuples of linear forms vanishing on the
representative p of the exterior point. The tuple is viewed as one
vector-valued linear map. -/
def formsThrough (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    (p : V) : Submodule ℂ (V →L[ℂ] D) where
  carrier := {L | L p = 0}
  zero_mem' := rfl
  add_mem' := by
    intro L M hL hM
    change L p = 0 at hL
    change M p = 0 at hM
    change L p + M p = 0
    rw [hL, hM, zero_add]
  smul_mem' := by
    intro a L hL
    change L p = 0 at hL
    change a • L p = 0
    rw [hL, smul_zero]

variable [FiniteDimensional ℂ V]

/-- Evaluation on a homogeneous lift, restricted to forms through p. -/
def liftEvaluation (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    (p : V) : V →L[ℂ] (formsThrough D p) →L[ℂ] D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (ContinuousLinearMap.apply ℂ D v).comp
        (formsThrough D p).subtypeL
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro L
        exact map_add L.val v w
      map_smul' := by
        intro a v
        apply ContinuousLinearMap.ext
        intro L
        exact map_smul L.val a v }

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D]

/-- The summand of tuples whose components are multiples of u. -/
def insertMultiple (p : V) (u : V →L[ℂ] ℂ) (hp : u p = 0) :
    D →L[ℂ] (formsThrough D p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨u.smulRight v, by
        change u p • v = 0
        rw [hp, zero_smul]⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro x
        change u x • (v + w) = u x • v + u x • w
        exact smul_add _ _ _
      map_smul' := by
        intro a v
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro x
        change u x • (a • v) = a • (u x • v)
        exact smul_comm _ _ _ }

private lemma differentiableAt_postcompose
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : V →L[ℂ] (F →L[ℂ] D)) (w : D → V) (z : D)
    (hw : DifferentiableAt ℂ w z) :
    DifferentiableAt ℂ (fun y => T (w y)) z := by
  exact T.differentiableAt.comp z hw

/-- Li–Sheng, Proposition 5.23(ii), projective graph argument.
On a chart with homogeneous lift w normalized by u, evaluation is exactly
L/u. The same parameter space of forms through p works on every chart.
The argument also applies when the model space D has dimension zero. -/
lemma ae_transverse_on_normalized_lift
    (p : V) [MeasurableSpace (formsThrough D p)] [BorelSpace (formsThrough D p)]
    (μ : Measure (formsThrough D p)) [IsAddHaarMeasure μ]
    (u : V →L[ℂ] ℂ) (hp : u p = 0)
    (w : D → V) (s : Set D) (hs : IsOpen s)
    (z₀ : D) (hz₀ : z₀ ∈ s)
    (hw : ∀ z ∈ s, DifferentiableAt ℂ w z)
    (hu : ∀ z ∈ s, u (w z) = 1) :
    ∀ᵐ L ∂μ, ∀ z ∈ s, L.val (w z) = 0 →
      Function.Bijective (fderiv ℂ (fun y => L.val (w y)) z) := by
  let A : D → (formsThrough D p) →L[ℂ] D := fun z => liftEvaluation D p (w z)
  let i : D →L[ℂ] (formsThrough D p) := insertMultiple p u hp
  have hi : ∀ z ∈ s, ∀ v : D, A z (i v) = v := by
    intro z hz v
    change u (w z) • v = v
    rw [hu z hz, one_smul]
  have hA : ∀ z ∈ s, DifferentiableAt ℂ A z := by
    intro z hz
    exact differentiableAt_postcompose (F := ↥(formsThrough D p))
      (liftEvaluation D p) w z (hw z hz)
  exact ae_transverse_in_chart μ A i (A z₀) s hs (hi z₀ hz₀) hi hA

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end


noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D]

/-- At a common zero, a differentiable change of homogeneous lift
multiplies the differential by the value of the scalar factor. -/
lemma bijective_fderiv_rescale_at_zero
    {f g : D → D} {a : D → ℂ} {z : D}
    (hf : DifferentiableAt ℂ f z) (hz : f z = 0)
    (ha : DifferentiableAt ℂ a z) (ha₀ : a z ≠ 0)
    (heq : g =ᶠ[𝓝 z] fun y => a y • f y)
    (hb : Function.Bijective (fderiv ℂ f z)) :
    Function.Bijective (fderiv ℂ g z) := by
  have hd := (ha.hasFDerivAt.smul hf.hasFDerivAt).congr_of_eventuallyEq heq
  have hval (v : D) : fderiv ℂ g z v = a z • fderiv ℂ f z v := by
    rw [hd.fderiv]
    simp [hz]
  constructor
  · intro v w hvw
    rw [hval, hval] at hvw
    apply hb.1
    simpa only [smul_smul, inv_mul_cancel₀ ha₀, one_smul] using
      congrArg (fun t : D => (a z)⁻¹ • t) hvw
  · intro w
    obtain ⟨v, hv⟩ := hb.2 ((a z)⁻¹ • w)
    exact ⟨v, by rw [hval, hv, smul_smul, mul_inv_cancel₀ ha₀, one_smul]⟩

/-- The first-order estimate after applying the inverse differential
isolates a point in its fiber. This also works for a zero-dimensional D. -/
lemma isolated_of_bijective_fderiv {f : D → D} {z : D}
    (hf : DifferentiableAt ℂ f z)
    (hb : Function.Bijective (fderiv ℂ f z)) :
    ∀ᶠ y in 𝓝 z, f y = f z → y = z := by
  let e : D ≃ₗ[ℂ] D := LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap hb
  let S : D →L[ℂ] D := e.symm.toLinearMap.toContinuousLinearMap
  have hST (v : D) : S (fderiv ℂ f z v) = v := e.symm_apply_apply v
  have hd := S.hasFDerivAt.comp z hf.hasFDerivAt
  filter_upwards [hd.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
  intro heq
  simp only [Function.comp_apply, heq, sub_self, ContinuousLinearMap.comp_apply,
    hST, zero_sub, norm_neg] at hy
  by_contra hne
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hy) (mul_lt_of_lt_one_left hpos (by norm_num))

/-- Li–Sheng, Proposition 5.23(ii), projective graph argument.
One full-measure set of tuples works simultaneously for all local changes
of denominator. The zero is isolated already in the normalized lift. -/
lemma ae_isolated_and_transverse_on_lift
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (p : V) [MeasurableSpace (formsThrough D p)] [BorelSpace (formsThrough D p)]
    (μ : Measure (formsThrough D p)) [IsAddHaarMeasure μ]
    (u : V →L[ℂ] ℂ) (hp : u p = 0)
    (w : D → V) (s : Set D) (hs : IsOpen s)
    (z₀ : D) (hz₀ : z₀ ∈ s)
    (hw : ∀ z ∈ s, DifferentiableAt ℂ w z)
    (hu : ∀ z ∈ s, u (w z) = 1) :
    ∀ᵐ L ∂μ, ∀ z ∈ s, L.val (w z) = 0 →
      (∀ᶠ y in 𝓝 z, L.val (w y) = 0 → y = z) ∧
      ∀ (a : D → ℂ) (g : D → D), DifferentiableAt ℂ a z → a z ≠ 0 →
        (g =ᶠ[𝓝 z] fun y => a y • L.val (w y)) →
        Function.Bijective (fderiv ℂ g z) := by
  filter_upwards [ae_transverse_on_normalized_lift p μ u hp w s hs z₀ hz₀ hw hu]
    with L hL
  intro z hz hzero
  have hf : DifferentiableAt ℂ (fun y => L.val (w y)) z :=
    L.val.differentiableAt.comp z (hw z hz)
  have hb := hL z hz hzero
  constructor
  · filter_upwards [isolated_of_bijective_fderiv hf hb] with y hy
    intro h
    exact hy (h.trans hzero.symm)
  · intro a g ha ha₀ heq
    exact bijective_fderiv_rescale_at_zero hf hzero ha ha₀ heq hb

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end


noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/-- Two distinct projective points are separated by a linear form.
The two-coordinate minor gives a form through the first point. -/
lemma exists_separating_form {n : ℕ} (p v : Fin n → ℂ)
    (hp : p ≠ 0) (hv : ¬ ∃ c : ℂ, v = c • p) :
    ∃ u : (Fin n → ℂ) →L[ℂ] ℂ, u p = 0 ∧ u v ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    apply hp
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  let ev : Fin n → ((Fin n → ℂ) →L[ℂ] ℂ) := fun k =>
    ContinuousLinearMap.proj k
  by_contra h
  apply hv
  refine ⟨v j / p j, ?_⟩
  funext k
  let u : (Fin n → ℂ) →L[ℂ] ℂ := p j • ev k - p k • ev j
  have hup : u p = 0 := by
    change p j * p k - p k * p j = 0
    exact sub_eq_zero.mpr (mul_comm _ _)
  have huv : u v = 0 := by
    by_contra hn
    exact h ⟨u, hup, hn⟩
  change p j * v k - p k * v j = 0 at huv
  change v k = v j / p j * p k
  rw [div_mul_eq_mul_div, eq_div_iff hj, mul_comm (v k), mul_comm (v j)]
  exact sub_eq_zero.mp huv

/-- The affine representative of a projective point on the chart U ≠ 0.
The chosen homogeneous representatives q need not vary continuously. -/
def affineLift {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : X → V) (U : V →L[ℂ] ℂ) (x : X) : V :=
  (U (q x))⁻¹ • q x

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D]

/-- Li–Sheng, Proposition 5.23(ii), projective graph argument.
In coordinates on X, holomorphicity of the inclusion is expressed by
its affine lifts. Around any point distinct from p, a single neighborhood
works for almost every tuple through p. The first conclusion at each z
also excludes accumulation of zeros at points outside the zero set. -/
lemma ae_local_projective_slice {n : ℕ}
    (p : Fin n → ℂ) (hp : p ≠ 0)
    [MeasurableSpace (formsThrough D p)] [BorelSpace (formsThrough D p)]
    (μ : Measure (formsThrough D p)) [IsAddHaarMeasure μ]
    (q : D → Fin n → ℂ) (s : Set D) (hs : IsOpen s)
    (hq : ∀ z ∈ s, ∀ U : (Fin n → ℂ) →L[ℂ] ℂ,
      U (q z) ≠ 0 → DifferentiableAt ℂ (affineLift q U) z)
    (z₀ : D) (hz₀ : z₀ ∈ s) (hext : ¬ ∃ c : ℂ, q z₀ = c • p) :
    ∃ t : Set D, IsOpen t ∧ z₀ ∈ t ∧ t ⊆ s ∧
      ∀ᵐ L ∂μ, ∀ z ∈ t,
        (∀ᶠ y in 𝓝 z, L.val (q y) = 0 → y = z) ∧
        (L.val (q z) = 0 → ∀ U : (Fin n → ℂ) →L[ℂ] ℂ,
          U (q z) ≠ 0 →
          Function.Bijective (fderiv ℂ (L.val ∘ affineLift q U) z)) := by
  obtain ⟨u, hup, hu₀⟩ := exists_separating_form p (q z₀) hp hext
  let w := affineLift q u
  have hw₀ : DifferentiableAt ℂ w z₀ := hq z₀ hz₀ u hu₀
  have hc₀ : ContinuousAt (fun y => u (w y)) z₀ :=
    (u.differentiableAt.comp z₀ hw₀).continuousAt
  have hn₀ : u (w z₀) ≠ 0 := by
    change u ((u (q z₀))⁻¹ • q z₀) ≠ 0
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
    exact one_ne_zero
  have hnear : {y | u (q y) ≠ 0} ∈ 𝓝 z₀ := by
    filter_upwards [hc₀.eventually_ne hn₀] with y hy
    intro hzero
    apply hy
    change u ((u (q y))⁻¹ • q y) = 0
    rw [map_smul, hzero, smul_zero]
  obtain ⟨t, ht, hto, ht₀⟩ := mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hz₀) hnear)
  have hts : t ⊆ s := fun _ hy => (ht hy).1
  have hu : ∀ y ∈ t, u (q y) ≠ 0 := fun _ hy => (ht hy).2
  have hw : ∀ y ∈ t, DifferentiableAt ℂ w y :=
    fun y hy => hq y (hts hy) u (hu y hy)
  have hnorm : ∀ y ∈ t, u (w y) = 1 := by
    intro y hy
    change u ((u (q y))⁻¹ • q y) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hu y hy)]
  refine ⟨t, hto, ht₀, hts, ?_⟩
  filter_upwards [ae_isolated_and_transverse_on_lift p μ u hup w t hto
    z₀ ht₀ hw hnorm] with L hL
  have hzero (y : D) (hy : L.val (q y) = 0) : L.val (w y) = 0 := by
    change L.val ((u (q y))⁻¹ • q y) = 0
    rw [map_smul, hy, smul_zero]
  intro z hz
  constructor
  · by_cases h : L.val (q z) = 0
    · filter_upwards [(hL z hz (hzero z h)).1] with y hy
      exact fun h' => hy (hzero y h')
    · have hc : ContinuousAt (fun y => L.val (w y)) z :=
        (L.val.differentiableAt.comp z (hw z hz)).continuousAt
      have hn : L.val (w z) ≠ 0 := by
        change L.val ((u (q z))⁻¹ • q z) ≠ 0
        rw [map_smul]
        exact smul_ne_zero (inv_ne_zero (hu z hz)) h
      filter_upwards [hc.eventually_ne hn] with y hy
      exact fun h' => (hy (hzero y h')).elim
  · intro h U hU
    apply (hL z hz (hzero z h)).2 (fun y => u (affineLift q U y))
      (L.val ∘ affineLift q U)
    · exact u.differentiableAt.comp z (hq z (hts hz) U hU)
    · change u ((U (q z))⁻¹ • q z) ≠ 0
      rw [map_smul, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hU) (hu z hz)
    · filter_upwards [hto.mem_nhds hz] with y hy
      change L.val ((U (q y))⁻¹ • q y) =
        u ((U (q y))⁻¹ • q y) • L.val ((u (q y))⁻¹ • q y)
      simp only [map_smul, smul_eq_mul, smul_smul, mul_assoc,
        mul_inv_cancel₀ (hu y hy), mul_one]

open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace D X]
  [IsManifold 𝓘(ℂ,D) 1 X]

/-- Surjectivity of the coordinate differential implies surjectivity on
 the tangent space. Equal complex dimensions then give bijectivity. -/
lemma bijective_mfderiv_of_coordinates
    (σ : D → X) (f : X → D) (z : D)
    (hσ : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) σ z)
    (hf : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) f (σ z))
    (hb : Function.Bijective (fderiv ℂ (f ∘ σ) z)) :
    Function.Bijective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,D) f (σ z)) := by
  have hchain := mfderiv_comp z hf hσ
  rw [mfderiv_eq_fderiv] at hchain
  let T : D →ₗ[ℂ] D := (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,D) f (σ z)).toLinearMap
  have hsurj : Function.Surjective T := by
    intro v
    obtain ⟨w, hw⟩ := hb.2 v
    refine ⟨mfderiv 𝓘(ℂ,D) 𝓘(ℂ,D) σ z w, ?_⟩
    have he : fderiv ℂ (f ∘ σ) z w = T (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,D) σ z w) := by
      exact DFunLike.congr_fun hchain w
    exact he.symm.trans hw
  have hiff : Function.Injective T ↔ Function.Surjective T :=
    LinearMap.injective_iff_surjective
  exact ⟨hiff.mpr hsurj, hsurj⟩

/-- Li–Sheng, Proposition 5.23(ii), projective graph argument.
Transfer the incidence calculation from a coordinate neighborhood to X.
The hypothesis on affine representatives expresses holomorphicity of the
projective map, independently of the choice of homogeneous representatives. -/
lemma ae_projective_slice_near {n : ℕ}
    (p : Fin n → ℂ) (hp : p ≠ 0)
    [MeasurableSpace (formsThrough D p)] [BorelSpace (formsThrough D p)]
    (μ : Measure (formsThrough D p)) [IsAddHaarMeasure μ]
    (q : X → Fin n → ℂ)
    (hq : ∀ x, ∀ U : (Fin n → ℂ) →L[ℂ] ℂ, U (q x) ≠ 0 →
      MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,Fin n → ℂ) (affineLift q U) x)
    (x₀ : X) (hext : ¬ ∃ c : ℂ, q x₀ = c • p) :
    ∃ t : Set X, IsOpen t ∧ x₀ ∈ t ∧
      ∀ᵐ L ∂μ, ∀ x ∈ t,
        (∀ᶠ y in 𝓝 x, L.val (q y) = 0 → y = x) ∧
        (L.val (q x) = 0 → ∀ U : (Fin n → ℂ) →L[ℂ] ℂ,
          U (q x) ≠ 0 → Function.Bijective
            (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,D) (L.val ∘ affineLift q U) x)) := by
  let e := chartAt D x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source D x₀
  have hinv (z : D) (hz : z ∈ e.target) :
      MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) e.symm z :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,D)) (chart_mem_atlas D x₀) hz
  have hlocal : ∀ z ∈ e.target, ∀ U : (Fin n → ℂ) →L[ℂ] ℂ,
      U ((q ∘ e.symm) z) ≠ 0 →
        DifferentiableAt ℂ (affineLift (q ∘ e.symm) U) z := by
    intro z hz U hU
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hq (e.symm z) U hU).comp z (hinv z hz))
  have hext' : ¬ ∃ c : ℂ, (q ∘ e.symm) (e x₀) = c • p := by
    simpa only [Function.comp_apply, e.left_inv hx₀] using hext
  obtain ⟨s, hs, hs₀, hst, hgood⟩ := ae_local_projective_slice p hp μ
    (q ∘ e.symm) e.target e.open_target hlocal (e x₀) (e.map_source hx₀) hext'
  have hnear : e.source ∩ e ⁻¹' s ∈ 𝓝 x₀ :=
    inter_mem (e.open_source.mem_nhds hx₀)
      ((e.continuousAt hx₀).preimage_mem_nhds (hs.mem_nhds hs₀))
  obtain ⟨t, ht, hto, ht₀⟩ := mem_nhds_iff.mp hnear
  refine ⟨t, hto, ht₀, ?_⟩
  filter_upwards [hgood] with L hL
  intro x hx
  have hxs : x ∈ e.source := (ht hx).1
  have hex : e x ∈ s := (ht hx).2
  have hpair := hL (e x) hex
  constructor
  · filter_upwards [(e.continuousAt hxs).eventually hpair.1,
      e.open_source.mem_nhds hxs] with y hy hys
    intro hyzero
    apply e.injOn hys hxs
    apply hy
    change L.val (q (e.symm (e y))) = 0
    rwa [e.left_inv hys]
  · intro hzero U hU
    have hzero' : L.val ((q ∘ e.symm) (e x)) = 0 := by
      simpa only [Function.comp_apply, e.left_inv hxs] using hzero
    have hU' : U ((q ∘ e.symm) (e x)) ≠ 0 := by
      simpa only [Function.comp_apply, e.left_inv hxs] using hU
    have hLm : MDifferentiableAt 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,D) L.val
        (affineLift q U (e.symm (e x))) :=
      mdifferentiableAt_iff_differentiableAt.mpr L.val.differentiableAt
    have hf : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D)
        (L.val ∘ affineLift q U) (e.symm (e x)) :=
      hLm.comp _ (hq _ U hU')
    have hb := bijective_mfderiv_of_coordinates e.symm
      (L.val ∘ affineLift q U) (e x) (hinv _ (hst hex)) hf
      (hpair.2 hzero' U hU')
    rwa [e.left_inv hxs] at hb

/-- Compactness reduces the local full-measure conditions to finitely
many simultaneous conditions on the same parameter. -/
private lemma exists_of_locally_ae
    {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace E] (μ : Measure E) [NeZero μ]
    (P : E → Y → Prop)
    (h : ∀ x : Y, ∃ t : Set Y, IsOpen t ∧ x ∈ t ∧
      ∀ᵐ L ∂μ, ∀ y ∈ t, P L y) :
    ∃ L, ∀ y, P L y := by
  classical
  choose U hU hx hgood using h
  have hcover : (univ : Set Y) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hall : ∀ᵐ L ∂μ, ∀ i : ↥t, ∀ y ∈ U i.val, P L y := by
    exact ae_all_iff.mpr fun i => hgood i.val
  obtain ⟨L, hL⟩ := hall.exists
  refine ⟨L, fun y => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ y))
  obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
  exact hL ⟨i, hit⟩ y hiy

/-- A subset having at most its center in a neighborhood of every
point of a compact space is finite. This includes the empty space. -/
private lemma finite_of_locally_isolated
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (B : Set Y) (h : ∀ x : Y, ∀ᶠ y in 𝓝 x, y ∈ B → y = x) :
    B.Finite := by
  classical
  let U : Y → Set Y := fun x => interior {y | y ∈ B → y = x}
  have hU : ∀ x, IsOpen (U x) := fun _ => isOpen_interior
  have hx : ∀ x, x ∈ U x := fun x => mem_interior_iff_mem_nhds.mpr (h x)
  have hcover : (univ : Set Y) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  apply t.finite_toSet.subset
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ y))
  obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
  have he : y = i := (interior_subset hiy) hy
  exact he.symm ▸ hit

/-- Li–Sheng, Proposition 5.23(ii), projective graph argument.
The compact complex manifold X is presented with model ℂ^d and homogeneous
representatives q of its projective inclusion. Holomorphicity is expressed
in every affine chart by the normalized lift. The exterior condition also
ensures that every representative is nonzero. The conclusion uses the
actual componentwise ratios and the complex tangent differential.
No immersion or injectivity assumption is needed for this argument. -/
theorem exists_finite_transverse_linear_slice
    {N d : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 Y]
    (q : Y → Fin (N + 1) → ℂ)
    (hq : ∀ x, ∀ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ, U (q x) ≠ 0 →
      MDifferentiableAt 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin (N + 1) → ℂ)
        (affineLift q U) x)
    (p : Fin (N + 1) → ℂ) (hp : p ≠ 0)
    (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p) :
    ∃ L : Fin d → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ),
      (∀ i, L i p = 0) ∧
      {x | ∀ i, L i (q x) = 0}.Finite ∧
      (d = 0 → {x | ∀ i, L i (q x) = 0} = univ) ∧
      ∀ x, (∀ i, L i (q x) = 0) →
        ∀ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ, U (q x) ≠ 0 →
          Function.Bijective
            (mfderiv 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ)
              (fun y i => L i (q y) / U (q y)) x) := by
  classical
  let E := ↥(formsThrough (Fin d → ℂ) p)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  let μ : Measure E := Measure.addHaar
  let P : E → Y → Prop := fun A x =>
    (∀ᶠ y in 𝓝 x, A.val (q y) = 0 → y = x) ∧
    (A.val (q x) = 0 → ∀ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ,
      U (q x) ≠ 0 → Function.Bijective
        (mfderiv 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ)
          (A.val ∘ affineLift q U) x))
  have hlocal : ∀ x : Y, ∃ t : Set Y, IsOpen t ∧ x ∈ t ∧
      ∀ᵐ A ∂μ, ∀ y ∈ t, P A y := by
    intro x
    exact ae_projective_slice_near (D := Fin d → ℂ) p hp μ q hq x (hext x)
  obtain ⟨A, hA⟩ := exists_of_locally_ae μ P hlocal
  let L : Fin d → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ) := fun i =>
    (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).comp A.val
  have hzero (x : Y) : (∀ i, L i (q x) = 0) ↔ A.val (q x) = 0 := by
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      exact congrFun h i
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro i
    have hAp : A.val p = 0 := A.property
    exact congrFun hAp i
  · apply finite_of_locally_isolated
    intro x
    filter_upwards [(hA x).1] with y hy
    exact fun h => hy ((hzero y).mp h)
  · intro hd
    ext x
    constructor
    · exact fun _ => mem_univ x
    · intro _ i
      exact False.elim ((Nat.not_lt_zero i.val) (hd ▸ i.isLt))
  · intro x hx U hU
    have hb := (hA x).2 ((hzero x).mp hx) U hU
    have heq : (fun y i => L i (q y) / U (q y)) =
        A.val ∘ affineLift q U := by
      funext y i
      change A.val (q y) i / U (q y) =
        A.val ((U (q y))⁻¹ • q y) i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hb

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end