import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveFourDivergence

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private abbrev Slots (n : ℕ) := Idx n → Idx n → Idx n → Idx n → ℝ

private def sumSlots (f : Slots n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, f i j k l

private lemma switch₁ (f : Slots n) : sumSlots f = sumSlots (fun i j k l => f j i k l) :=
  Finset.sum_comm

private lemma switch₂ (f : Slots n) : sumSlots f = sumSlots (fun i j k l => f i j l k) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma switch₃ (f : Slots n) : sumSlots f = sumSlots (fun i j k l => f k j i l) := by
  unfold sumSlots
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ∑ k, ∑ l, f k j i l)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sumSlots_sub (f g : Slots n) :
    sumSlots (fun i j k l => f i j k l - g i j k l) = sumSlots f - sumSlots g := by
  simp only [sumSlots, Finset.sum_sub_distrib]

private lemma sumSlots_neg (f : Slots n) :
    sumSlots (fun i j k l => -f i j k l) = -sumSlots f := by
  simp only [sumSlots, Finset.sum_neg_distrib]

private def slotsProduct (H : Slots n) (B D : Bilinear n) : ℝ :=
  sumSlots fun i j k l =>
    H i j k l * B (realFrame n i) (realFrame n j) * D (realFrame n k) (realFrame n l)

private lemma slotsProduct_alt (H : Slots n)
    (h₁ : ∀ i j k l, H j i k l = -H i j k l)
    (h₂ : ∀ i j k l, H i j l k = -H i j k l) (B D : Bilinear n) :
    slotsProduct H (altJet B) (altJet D) = 4 * slotsProduct H B D := by
  have flip₁ (T : Bilinear n) : slotsProduct H B.flip T = -slotsProduct H B T := by
    unfold slotsProduct
    rw [switch₁, ← sumSlots_neg]
    congr 1
    funext i j k l
    rw [h₁]
    simp only [ContinuousLinearMap.flip_apply, neg_mul]
  have flip₂ : slotsProduct H B D.flip = -slotsProduct H B D := by
    unfold slotsProduct
    rw [switch₂, ← sumSlots_neg]
    congr 1
    funext i j k l
    rw [h₂]
    simp only [ContinuousLinearMap.flip_apply, neg_mul]
  have ha : slotsProduct H (altJet B) (altJet D) =
      slotsProduct H B (altJet D) - slotsProduct H B.flip (altJet D) := by
    unfold slotsProduct
    rw [← sumSlots_sub]
    congr 1
    funext i j k l
    simp only [altJet, sub_apply]
    ring
  have hb : slotsProduct H B (altJet D) = slotsProduct H B D - slotsProduct H B D.flip := by
    unfold slotsProduct
    rw [← sumSlots_sub]
    congr 1
    funext i j k l
    simp only [altJet, sub_apply, mul_sub]
  rw [ha, flip₁, hb, flip₂]
  ring

variable {om : Forms n Y} (ho : Kahler om) (c : Patch n Y) {x : Coord n}

include ho in
private lemma density_pair (hx : x ∈ c.dom) (B D : Bilinear n) :
    symplecticDensity (om c x) * pairFour (om c x) (altJet B) (altJet D) =
    slotsProduct (weightedFour (om c x)) B D := by
  have h := slotsProduct_alt _ (weightedFour_skew₁ ho c hx)
    (weightedFour_skew₂ ho c hx) B D
  calc
    _ = (4 : ℝ)⁻¹ * slotsProduct (weightedFour (om c x)) (altJet B) (altJet D) := by
      rw [pairFour, mul_left_comm]
      congr 1
      unfold slotsProduct sumSlots weightedFour
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by rw [h]; ring

private def NullIntegral (f : Coord n → ℝ) : Prop :=
  Integrable f (chartLebesgue n) ∧ ∫ z, f z ∂chartLebesgue n = 0

private lemma nullSum {f : Idx n → Coord n → ℝ} (h : ∀ i, NullIntegral (f i)) :
    NullIntegral (fun z => ∑ i, f i z) := by
  have hh (i : Idx n) (_ : i ∈ Finset.univ) := (h i).1
  exact ⟨integrable_finsetSum _ hh, (integral_finsetSum _ hh).trans
    (Finset.sum_eq_zero fun i _ => (h i).2)⟩

private lemma nullPartial {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (u : Coord n) :
    NullIntegral (fun z => fderiv ℝ f z u) := by
  have hder : Continuous (fun z => fderiv ℝ f z u) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Integrable (fun z => fderiv ℝ f z u) (chartLebesgue n) :=
    hder.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ u)
  refine ⟨hd, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := f) (μ := chartLebesgue n) (v := u)
    (by simp) (by simpa using hd) (by simpa using
      hf.continuous.integrable_of_hasCompactSupport (μ := chartLebesgue n) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using h

private def flux (A : Coord n → Bilinear n) (α β : Coord n → Covector n)
    (i j k l : Idx n) (z : Coord n) : ℝ :=
  weightedFour (A z) i j k l * α z (realFrame n j) *
    fderiv ℝ β z (realFrame n k) (realFrame n l)

variable (α β : Coord n → Covector n) (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ c.dom) (hβ : ContDiffOn ℝ ∞ β c.dom)

include ho hα hc hs hβ in
private lemma flux_integral (i j k l : Idx n) :
    NullIntegral (fun z => fderiv ℝ (flux (om c) α β i j k l) z (realFrame n i)) := by
  apply nullPartial
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ c.dom
    · have hD : ContDiffAt ℝ ∞ (fderiv ℝ β) z :=
        (hβ.contDiffAt (c.openDom.mem_nhds hz)).fderiv_right (by simp)
      exact ((weightedFour_smooth ho c hz i j k l).mul
        (hα.contDiffAt.clm_apply contDiffAt_const)).mul
        ((hD.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)] with y hy
      change α y = 0 at hy
      simp [flux, hy]
  · apply hc.mono
    intro y hy ha
    apply hy
    simp [flux, ha]

private lemma eval_derivative {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E → F →L[ℝ] G} {z : E} (ha : DifferentiableAt ℝ A z)
    (u : E) (b : F) :
    fderiv ℝ (fun y => A y b) z u = fderiv ℝ A z u b := by
  rw [fderiv_clm_apply ha (differentiableAt_const b)]
  simp

private def coefficientTerm (A : Coord n → Bilinear n) (α β : Coord n → Covector n)
    (z : Coord n) (i j k l : Idx n) : ℝ :=
  fderiv ℝ (fun y => weightedFour (A y) i j k l) z (realFrame n i) *
    α z (realFrame n j) * fderiv ℝ β z (realFrame n k) (realFrame n l)

private def hessianTerm (A : Coord n → Bilinear n) (α β : Coord n → Covector n)
    (z : Coord n) (i j k l : Idx n) : ℝ :=
  weightedFour (A z) i j k l * α z (realFrame n j) *
    fderiv ℝ (fderiv ℝ β) z (realFrame n i) (realFrame n k) (realFrame n l)

include ho hα hβ in
private lemma flux_derivative (hx : x ∈ c.dom) (i j k l : Idx n) :
    fderiv ℝ (flux (om c) α β i j k l) x (realFrame n i) =
    weightedFour (om c x) i j k l * fderiv ℝ α x (realFrame n i) (realFrame n j) *
      fderiv ℝ β x (realFrame n k) (realFrame n l) +
    coefficientTerm (om c) α β x i j k l + hessianTerm (om c) α β x i j k l := by
  have hD := (hβ.contDiffAt (c.openDom.mem_nhds hx)).fderiv_right
    (show ∞ + 1 ≤ ∞ by simp)
  have hw := (weightedFour_smooth ho c hx i j k l).differentiableAt (by simp)
  have ha := hα.differentiable (by simp) x
  have hb := hD.differentiableAt (by simp)
  have hj := ha.clm_apply (differentiableAt_const (realFrame n j))
  have hk := hb.clm_apply (differentiableAt_const (realFrame n k))
  have hl := hk.clm_apply (differentiableAt_const (realFrame n l))
  unfold flux
  rw [fderiv_fun_mul (hw.fun_mul hj) hl, fderiv_fun_mul hw hj]
  simp only [add_apply, smul_apply, smul_eq_mul, eval_derivative ha, eval_derivative hk,
    eval_derivative hb, coefficientTerm, hessianTerm]
  ring

private lemma sumSlots_add (f g : Slots n) :
    sumSlots (fun i j k l => f i j k l + g i j k l) = sumSlots f + sumSlots g := by
  simp only [sumSlots, Finset.sum_add_distrib]

include ho in
private lemma coefficient_vanish (hx : x ∈ c.dom) :
    sumSlots (coefficientTerm (om c) α β x) = 0 := by
  unfold sumSlots
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold coefficientTerm
  rw [← Finset.sum_mul, ← Finset.sum_mul, weightedFour_divergence ho c hx, zero_mul, zero_mul]

include ho hβ in
private lemma hessian_vanish (hx : x ∈ c.dom) :
    sumSlots (hessianTerm (om c) α β x) = 0 := by
  have hb := (hβ.contDiffAt (c.openDom.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have h : sumSlots (hessianTerm (om c) α β x) = -sumSlots (hessianTerm (om c) α β x) := by
    conv_lhs => rw [switch₃]
    rw [← sumSlots_neg]
    congr 1
    funext i j k l
    unfold hessianTerm
    rw [weightedFour_skew₃ ho c hx i j k l, hb.eq (realFrame n k) (realFrame n i)]
    simp only [neg_mul]
  linarith

private def fluxSum (A : Coord n → Bilinear n) (α β : Coord n → Covector n)
    (z : Coord n) : ℝ :=
  sumSlots fun i j k l => fderiv ℝ (flux A α β i j k l) z (realFrame n i)

include ho hα hs hβ in
private lemma flux_identity :
    (fun z => symplecticDensity (om c z) * pairFour (om c z)
      (localExterior α z) (localExterior β z)) = fluxSum (om c) α β := by
  funext z
  by_cases hz : z ∈ c.dom
  · rw [localExterior, localExterior, density_pair ho c hz]
    unfold fluxSum slotsProduct
    simp_rw [flux_derivative ho c α β hα hβ hz]
    rw [sumSlots_add, sumSlots_add, coefficient_vanish ho c α β hz,
      hessian_vanish ho c α β hβ hz, add_zero, add_zero]
  · have hn := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)
    have hf : fderiv ℝ α z = 0 := by
      rw [hn.fderiv_eq]
      change fderiv ℝ (fun _ : Coord n => (0 : Covector n)) z = 0
      rw [fderiv_fun_const]
      rfl
    have hv (i j k l : Idx n) : fderiv ℝ (flux (om c) α β i j k l) z = 0 := by
      have he : flux (om c) α β i j k l =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hn] with y hy
        change α y = 0 at hy
        simp [flux, hy]
      rw [he.fderiv_eq, fderiv_fun_const]
      rfl
    simp [fluxSum, sumSlots, hv, localExterior, altJet, hf, pairFour]

include ho hα hc hs hβ in
/-- Stokes pairing in a Kähler chart, with the second one-form only
required to be smooth in the chart. The first is compactly supported there. -/
theorem localStokesFour :
    ∫ z, symplecticDensity (om c z) * pairFour (om c z)
        (localExterior α z) (localExterior β z) ∂chartLebesgue n = 0 := by
  have h : NullIntegral (fluxSum (om c) α β) :=
    nullSum fun i => nullSum fun j => nullSum fun k => nullSum fun l =>
      flux_integral ho c α β hα hc hs hβ i j k l
  rw [flux_identity ho c α β hα hs hβ]
  exact h.2

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
