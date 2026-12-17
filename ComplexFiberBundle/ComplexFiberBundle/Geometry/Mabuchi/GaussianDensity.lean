import ComplexFiberBundle.Geometry.Mabuchi.GaussianCoordinates
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory Bornology
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open IntegralTransport PotentialEstimate WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


open private density_change from ComplexFiberBundle.Geometry.KahlerFibrations.KahlerVolumeDensity
open private frame_adapted from ComplexFiberBundle.Geometry.KahlerFibrations.SmoothAdaptedKahlerFrame

private theorem adapted_energy (A : Bilinear n) (hA : RoofSemi A)
    {e : Fin n → Coord n} (he : Adapted A e) (a b : Fin n → ℝ) :
    let x := ∑ i, (a i • e i + b i • (Complex.I • e i))
    A x (Complex.I • x) = ∑ i, (a i ^ 2 + b i ^ 2) := by
  intro x
  have ha (j : Fin n) : A x (Complex.I • e j) = a j := by
    unfold x
    rw [map_sum,sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hA.inv, he.1, he.2.1]
    simp
  have hb (j : Fin n) : A x (e j) = -b j := by
    unfold x
    rw [map_sum,sum_apply]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      hA.skew (Complex.I • e _) (e j),he.1,he.2.1]
    simp
  change A (∑ i, (a i • e i + b i • (Complex.I • e i))) (Complex.I • x) = _
  rw [map_sum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hA.inv,
    hA.symm (e i) x,hA.skew (e i) x,ha,hb]
  ring

theorem positive_gaussian (A : Bilinear n) (h : RoofSemi A)
    (hp : ∀ x, x ≠ 0 → 0 < A x (Complex.I • x)) :
    (∫ w, formGaussian A w) * symplecticDensity A = ∫ w, modelGaussian n w := by
  obtain ⟨e,he⟩ : ∃ e, Adapted A e := ⟨_,frame_adapted h.alt h.inv hp⟩
  let f := fun i : Fin n × Bool => if i.2 then Complex.I • e i.1 else e i.1
  let P := ((realFrame n).constr ℝ f).toContinuousLinearMap
  have hP (i : Fin n × Bool) : P (realFrame n i) = f i :=
    (realFrame n).constr_basis ℝ f i
  have hc : symplecticDensity (frameForm A P) = 1 := by
    apply canonical_density
    rintro ⟨i,a⟩ ⟨j,b⟩
    rw [frameForm_apply,← axis_eq_frame,← axis_eq_frame,hP,hP]
    cases a <;> cases b <;> simp [f,h.inv,he.1,he.2.1]
    rw [h.skew,he.1]
    by_cases h : i = j <;> simp [h,eq_comm]
  rw [density_change P (frameForm_apply _ _)] at hc
  have hd : P.det ≠ 0 := by
    intro hz
    rw [hz,abs_zero,zero_mul] at hc
    exact zero_ne_one hc
  have hx (w : Coord n) :
      P w = ∑ i, ((w i).re • e i + (w i).im • (Complex.I • e i)) := by
    have hw := congrArg P ((realFrame n).sum_repr w)
    rw [map_sum,Fintype.sum_prod_type] at hw
    rw [← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,map_smul,map_smul,hP,hP,add_comm]
    rfl
  have hg (w : Coord n) : formGaussian A (P w) = modelGaussian n w := by
    have heq : A (P w) (Complex.I • P w) = ∑ i, ((w i).re ^ 2 + (w i).im ^ 2) := by
      rw [hx]
      exact adapted_energy A h he (fun i => (w i).re) (fun i => (w i).im)
    rw [formGaussian,heq,modelGaussian,← Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]
  rw [gaussian_transport P hd (formGaussian A)]
  simp_rw [hg]
  rw [mul_right_comm,hc,one_mul]


private theorem double_kernel (A : Bilinear n) (ha : RoofSemi A)
    {x : Coord n} (hx : x ≠ 0) (hz : A x (Complex.I • x) = 0) :
    ∃ P : Coord n →L[ℝ] Coord n, P.det = 2 ∧
      (∀ u v, A (P u) (P v) = A u v) ∧ (∀ w, formGaussian A (P w) = formGaussian A w) := by
  classical
  let b := realFrame n
  obtain ⟨i,hi⟩ : ∃ i, b.coord i x ≠ 0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    ext i
    rw [map_zero]
    exact h i
  let y := (b.coord i x)⁻¹ • x
  have hy : b.coord i y = 1 := by
    simp only [y,map_smul,smul_eq_mul,inv_mul_cancel₀ hi]
  let P := (LinearMap.id + (b.coord i).smulRight y).toContinuousLinearMap
  have hp (w : Coord n) : P w = w + (b.coord i w) • y := rfl
  have hd : P.det = 2 := by
    let u := fun j => b.coord j y
    let v := fun j => if i = j then (1 : ℝ) else 0
    have hm : LinearMap.toMatrix b b P.toLinearMap =
        1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
      ext j k
      rw [LinearMap.toMatrix_apply]
      change b.coord j (P (b k)) = _
      rw [hp,map_add,map_smul]
      simp [Matrix.mul_apply,Matrix.one_apply,Module.Basis.coord_apply,Module.Basis.repr_self,
        Finsupp.single_apply,u,v,eq_comm,mul_comm]
    change LinearMap.det P.toLinearMap = 2
    rw [← LinearMap.det_toMatrix b P.toLinearMap,hm,Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hd' : v ⬝ᵥ u = 1 := by
      simpa [dotProduct,v,u] using hy
    rw [hd']
    norm_num
  have hl (v : Coord n) : A y v = 0 := by
    simp only [y,map_smul,smul_apply,ha.annihilates hz v,smul_eq_mul,mul_zero]
  have hr (v : Coord n) : A v y = 0 := by rw [ha.skew,hl,neg_zero]
  have hJ (v : Coord n) : A v (Complex.I • y) = 0 := by rw [ha.symm,hl]
  refine ⟨P,hd,?_,?_⟩
  · intro u v
    rw [hp,hp]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hl,hr,mul_zero,add_zero]
  · intro w
    rw [formGaussian,formGaussian,hp,smul_add,smul_comm Complex.I (b.coord i w)]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hl,hJ,mul_zero,add_zero]

/-- In the presence of a null vector, dilation in the null direction
doubles volume and leaves the Gaussian unchanged. -/
theorem singular_gaussian (A : Bilinear n) (ha : RoofSemi A)
    {x : Coord n} (hx : x ≠ 0) (hz : A x (Complex.I • x) = 0) :
    symplecticDensity A = 0 ∧ ¬ Integrable (formGaussian A) := by
  obtain ⟨P,hd,hA,hg⟩ := double_kernel A ha hx hz
  have hv := density_change P (fun v w => (hA v w).symm)
  have hi := gaussian_transport P (by rw [hd]; norm_num) (formGaussian A)
  simp_rw [hd,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hv hi
  simp_rw [hg] at hi
  refine ⟨by linarith only [hv],fun hint => ?_⟩
  have hp := integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Coord n))
    (formGaussian_continuous A) hint (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  linarith only [hi,hp]

private theorem divergent_mass {D : ℕ → Set (Coord n)} (hm : Monotone D)
    (hb : ∀ R, IsBounded (D R)) (he : AECover volume atTop D)
    {A : Bilinear n} (hf : ¬ Integrable (formGaussian A)) :
    Tendsto (fun R => ∫ w in D R, formGaussian A w) atTop atTop := by
  have hi (R : ℕ) : IntegrableOn (formGaussian A) (D R) :=
    ((formGaussian_continuous A).continuousOn.integrableOn_compact
      (hb R).isCompact_closure).mono_set subset_closure
  have hn (w : Coord n) : 0 ≤ formGaussian A w := (Real.exp_pos _).le
  apply tendsto_atTop.2
  intro b
  obtain ⟨R,hR⟩ : ∃ R, b < ∫ w in D R, formGaussian A w := by
    by_contra! h
    exact hf (he.integrable_of_integral_bounded_of_nonneg_ae b hi
      (Eventually.of_forall hn) (Eventually.of_forall h))
  filter_upwards [eventually_ge_atTop R] with S hS
  exact hR.le.trans (setIntegral_mono_set (hi S) (Eventually.of_forall hn)
    (Eventually.of_forall (fun w => show w ∈ D R → w ∈ D S from fun hw => hm hS hw)))

/-- The constant is independent of both the form and the chosen exhaustion.
For a semipositive form with a null direction the integrals tend to infinity. -/
theorem gaussian_density (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Bilinear n,
      (∀ v w, A v w = -A w v) →
      (∀ v w, A (Complex.I • v) (Complex.I • w) = A v w) →
      (∀ v, 0 ≤ A v (Complex.I • v)) →
      ∀ D : ℕ → Set (Coord n), Monotone D → (∀ R, IsBounded (D R)) →
        (∀ R, MeasurableSet (D R)) → (⋃ R, D R) = univ →
        Tendsto (fun R => (C / (∫ w in D R, Real.exp (-(A w (Complex.I • w)) / 2))))
          atTop (𝓝 (symplecticDensity A)) := by
  let C := ∫ w, modelGaussian n w
  have hc : 0 < C := modelGaussian_pos n
  refine ⟨C,hc,?_⟩
  intro A hs hj hn D hm hb hd hu
  have hA : RoofSemi A := ⟨fun v => by linarith only [hs v v],hj,hn⟩
  have he : AECover volume atTop D := by
    refine ⟨Eventually.of_forall fun w => ?_,hd⟩
    obtain ⟨R,hR⟩ := mem_iUnion.mp (show w ∈ ⋃ i, D i by rw [hu]; exact mem_univ w)
    exact (eventually_ge_atTop R).mono fun S hS => hm hS hR
  by_cases hp : ∀ w, w ≠ 0 → 0 < A w (Complex.I • w)
  · have hi := positive_gaussian A hA hp
    have hne : (∫ w, formGaussian A w) ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hi
      exact hc.ne' hi.symm
    have hint : Integrable (formGaussian A) := by
      by_contra h
      exact hne (integral_undef h)
    have h : C / (∫ w, formGaussian A w) = symplecticDensity A :=
      (div_eq_iff hne).mpr (hi.symm.trans (mul_comm _ _))
    rw [← h]
    exact (tendsto_const_nhds (x := C)).div
      (he.integral_tendsto_of_countably_generated hint) hne
  · push Not at hp
    obtain ⟨x,hx,hz⟩ := hp
    obtain ⟨h0,hf⟩ := singular_gaussian A hA hx (le_antisymm hz (hn x))
    rw [h0]
    exact tendsto_const_nhds.div_atTop (divergent_mass hm hb he hf)
end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
