import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData
import ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {x z h : E} {r : ℝ}

omit [NormedSpace ℂ E] in
private theorem shift_in (hr : 0 < r) (hz : z ∈ ball x (13*r/4))
    (hh : ‖h‖ < r/4) : z+h ∈ ball x (4*r) ∧ z-h ∈ ball x (4*r) := by
  have hu : dist (z+h) z = ‖h‖ := by simp [dist_eq_norm]
  have hv : dist (z-h) z = ‖h‖ := by simp
  rw [mem_ball] at hz
  rw [mem_ball,mem_ball]
  constructor <;> linarith [dist_triangle (z+h) z x,dist_triangle (z-h) z x]

variable [FiniteDimensional ℂ E]

theorem second_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (ball x (4*r))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x (13*r/4), ∀ h : E, ‖h‖ < r/4 →
      ‖f (z+h) - f z - (f z - f (z-h))‖ ≤ C * ‖h‖^2 := by
  let K := closedBall x (15*r/4)
  let L := closedBall x (7*r/2)
  have hs (y) (hy : y ∈ K) : ContDiffAt ℝ ∞ f y :=
    hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball.mpr
      (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith))))
  have hd (y) (hy : y ∈ K) : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
    (hs y hy).fderiv_right (by simp)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K :=
    fun y hy => ((hd y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (show IsCompact K from isCompact_closedBall _ _).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) hc
  refine ⟨C,(norm_nonneg _).trans (hC x (mem_closedBall_self (by positivity))),
    fun z hz h hh => ?_⟩
  have hs₁ : L ⊆ K := closedBall_subset_closedBall (by linarith)
  have hs₂ (y) (hy : y ∈ L) : y+h ∈ K := by
    have hu : dist (y+h) y = ‖h‖ := by simp [dist_eq_norm]
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy, dist_triangle (y+h) y x])
  let g := fun y => f (y+h) - f y
  have hg (y) (hy : y ∈ L) :
      HasFDerivAt g (fderiv ℝ f (y+h) - fderiv ℝ f y) y := by
    have hu := ((hs _ (hs₂ y hy)).differentiableAt (by simp)).hasFDerivAt
    have hv := ((hs _ (hs₁ hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hu.comp y ((hasFDerivAt_id y).add_const h)).sub hv
  have hb (y) (hy : y ∈ L) : ‖fderiv ℝ g y‖ ≤ C * ‖h‖ := by
    rw [(hg y hy).fderiv]
    simpa only [add_sub_cancel_left] using (convex_closedBall x (15*r/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hd p hp).differentiableAt_one) hC (hs₁ hy) (hs₂ y hy)
  have hz₀ : z ∈ L := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
  have hz₁ : z-h ∈ L := by
    have hv : dist (z-h) z = ‖h‖ := by simp
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hz,dist_triangle (z-h) z x])
  simpa [g,sq,mul_assoc] using (convex_closedBall x (7*r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hg y hy).differentiableAt) hb hz₁ hz₀

/-- A smooth uniformly strictly convex correction for the coordinate norm,
which need not itself come from an inner product. -/
theorem exists_quad (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ (∀ z, 0 ≤ q z) ∧
      ∀ z a, ‖a‖^2 ≤ fderiv ℝ (fderiv ℝ q) z a a := by
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] X := toEuclidean
  let T : E →L[ℝ] X := ‖e.symm.toContinuousLinearMap‖ • e.toContinuousLinearMap
  let L : E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E X ℝ).flip T).comp ((innerSL ℝ).comp T)
  let q := fun z => ‖T z‖^2
  have hd : fderiv ℝ q = ⇑((2 : ℕ) • L) := by
    funext z
    exact (T.hasFDerivAt.norm_sq).fderiv
  refine ⟨q,T.contDiff.norm_sq ℝ,fun z => sq_nonneg _,fun z a => ?_⟩
  have ht : ‖a‖ ≤ ‖T a‖ := by
    change ‖a‖ ≤ ‖‖e.symm.toContinuousLinearMap‖ • e a‖
    rw [norm_smul,Real.norm_eq_abs,abs_norm]
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e a)
  rw [hd,ContinuousLinearMap.fderiv]
  simp only [smul_apply,nsmul_eq_mul,Nat.cast_ofNat,two_mul]
  change ‖a‖ ^ 2 ≤ inner ℝ (T a) (T a) + inner ℝ (T a) (T a)
  rw [real_inner_self_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (le_add_of_nonneg_right (sq_nonneg _))

variable {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H u v w φ : E → ℝ}

omit [FiniteDimensional ℂ E] in
private theorem hess_lin (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (p q : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => p * u y + q * v y)) z =
      p • fderiv ℝ (fderiv ℝ u) z + q • fderiv ℝ (fderiv ℝ v) z := by
  have he : fderiv ℝ (fun y => p * u y + q * v y) =ᶠ[𝓝 z]
      fun y => p • fderiv ℝ u y + q • fderiv ℝ v y := by
    filter_upwards [((hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y h k
    exact ((h.differentiableAt_one.hasFDerivAt.const_smul p).add
      (k.differentiableAt_one.hasFDerivAt.const_smul q)).fderiv
  rw [he.fderiv_eq]
  exact ((((hu.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt).const_smul p).add
      (((hv.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt).const_smul q)).fderiv

/-- Strict positivity persists under sufficiently small smooth perturbations
on a compact subset of the coordinate domain. -/
theorem positive_perturbation {D K : Set E} (hD : IsOpen D)
    (hA : ContDiffOn ℝ ∞ A D) (hw : ContDiffOn ℝ ∞ w D)
    (hs : ∀ z ∈ D, Strict A w z) (hφ : ContDiffOn ℝ ∞ φ D)
    (hK : IsCompact K) (hi : K ⊆ D) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, Strict A (fun z => w z + t * φ z) z := by
  let L := fun (f : E → ℝ) (z a : E) =>
    fderiv ℝ (fderiv ℝ f) z a a + fderiv ℝ (fderiv ℝ f) z (Complex.I • a) (Complex.I • a)
  let P := fun p : ℝ × (E × E) =>
    2 * A p.2.1 p.2.2 (Complex.I • p.2.2) + L w p.2.1 p.2.2 + p.1 * L φ p.2.1 p.2.2
  let T := K ×ˢ sphere (0 : E) 1
  have hT : IsCompact T := hK.prod (isCompact_sphere _ _)
  have hp : ({0} : Set ℝ) ×ˢ T ⊆ interior {p | 0 < P p} := by
    rintro ⟨t,z,a⟩ ⟨ht,hz,ha⟩
    change t = 0 at ht
    subst t
    have hne : a ≠ 0 := by
      intro h
      subst a
      simp at ha
    have hp0 : 0 < P (0,z,a) := by
      simpa only [P,L,zero_mul,add_zero,add_assoc] using hs z (hi hz) a hne
    have hder {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f D) :
        ContinuousAt (fderiv ℝ (fderiv ℝ f)) z :=
      (((hf.contDiffAt (hD.mem_nhds (hi hz))).fderiv_right (m := 1)
        (by simp)).fderiv_right (m := 0) (by simp)).continuousAt
    have hA' : ContinuousAt A z := (hA.contDiffAt (hD.mem_nhds (hi hz))).continuousAt
    have hw' := hder hw
    have hv' := hder hφ
    have hc : ContinuousAt P (0,z,a) := by
      unfold P L
      fun_prop
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually (lt_mem_nhds hp0))
  obtain ⟨S,V,hS,_,h0,hV,hsub⟩ := generalized_tube_lemma isCompact_singleton hT isOpen_interior hp
  filter_upwards [hS.mem_nhds (h0 (mem_singleton 0))] with t ht
  intro z hz a ha
  let b := ‖a‖⁻¹ • a
  have hb : b ∈ sphere (0:E) 1 := by
    simp [b,norm_smul,ha]
  have hb' : 0 < P (t,z,b) := interior_subset (hsub (show (t,z,b) ∈ S ×ˢ V from
    ⟨ht,hV ⟨hz,hb⟩⟩))
  have he : fderiv ℝ (fderiv ℝ (fun x => w x + t * φ x)) z =
      fderiv ℝ (fderiv ℝ w) z + t • fderiv ℝ (fderiv ℝ φ) z := by
    simpa only [one_mul,one_smul] using hess_lin (hw.contDiffAt (hD.mem_nhds (hi hz)))
      (hφ.contDiffAt (hD.mem_nhds (hi hz))) 1 t
  rw [he]
  have hba : ‖a‖ • b = a := smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) _
  have hma := mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)) hb'
  conv_rhs => rw [← hba]
  dsimp only [P,L] at hma
  simp only [add_apply,smul_apply,smul_comm Complex.I ‖a‖,
    map_smul,smul_eq_mul]
  linarith only [hma]

omit [FiniteDimensional ℂ E] in
private theorem corrected_strict {q : E → ℝ} {M t : ℝ}
    (hf : ContDiffAt ℝ ∞ u (z+h)) (hg : ContDiffAt ℝ ∞ v (z-h))
    (hp : Strict A u (z+h)) (hp' : Strict A v (z-h))
    (hq : ContDiff ℝ ∞ q)
    (hQ : ∀ a, ‖a‖^2 ≤ fderiv ℝ (fderiv ℝ q) z a a)
    (hM : 0 ≤ M)
    (hA : ‖A (z+h) - A z - (A z - A (z-h))‖ ≤ M * ‖h‖^2) :
    Strict A (fun y => 1/2 * u (y+h) + 1/2 * v (y-h) + (M * ‖h‖^2) * q y - t) z := by
  let f := fun y => u (y+h)
  let g := fun y => v (y-h)
  let b := fun y => 1/2 * f y + 1/2 * g y
  let c := M * ‖h‖^2
  have hf' : ContDiffAt ℝ ∞ f z := hf.comp z (contDiffAt_id.add contDiffAt_const)
  have hg' : ContDiffAt ℝ ∞ g z := hg.comp z (contDiffAt_id.sub contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ b z := by unfold b; fun_prop
  have he : fderiv ℝ (fun y => b y + c * q y - t) = fderiv ℝ (fun y => b y + c * q y) := by
    funext y
    rw [fderiv_sub_const]
  have hd := hess_lin hb (hq.contDiffAt (x := z)) 1 c
  simp only [one_mul,one_smul] at hd
  have h₁ : fderiv ℝ f = fun y => fderiv ℝ u (y+h) := by
    funext y
    exact fderiv_comp_add_right h
  have h₂ : fderiv ℝ g = fun y => fderiv ℝ v (y-h) := by
    funext y
    exact fderiv_comp_sub h
  have hm : 0 ≤ c := mul_nonneg hM (sq_nonneg _)
  intro a ha
  let d := Complex.I • a
  have hda : ‖d‖ = ‖a‖ := by simp [d,norm_smul]
  let B := A (z+h) - A z - (A z - A (z-h))
  have hB : B a d ≤ c * ‖a‖^2 := by
    calc
      _ ≤ ‖B a d‖ := le_abs_self _
      _ ≤ ‖B a‖ * ‖d‖ := (B a).le_opNorm _
      _ ≤ c * ‖a‖ * ‖d‖ := mul_le_mul_of_nonneg_right
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [hda,sq,mul_assoc]
  simp only [B,d,sub_apply] at hB
  change 0 < 2 * A z a (Complex.I • a) +
    fderiv ℝ (fderiv ℝ (fun y => b y + c * q y - t)) z a a +
    fderiv ℝ (fderiv ℝ (fun y => b y + c * q y - t)) z (Complex.I • a) (Complex.I • a)
  rw [he,hd]
  have hd' := hess_lin hf' hg' (1/2) (1/2)
  rw [h₁,h₂,fderiv_comp_add_right,fderiv_comp_sub] at hd'
  unfold b
  rw [hd']
  simp only [add_apply,smul_apply,smul_eq_mul]
  linarith only [hp a ha,hp' a ha,hB,mul_le_mul_of_nonneg_left (hQ a) hm,
    mul_nonneg hm ((sq_nonneg _).trans (hQ (Complex.I • a)))]

open WeakGeodesic

omit [FiniteDimensional ℂ E] in
private theorem Strict.congr (hu : Strict A u z) (he : v =ᶠ[𝓝 z] u) :
    Strict A v z := by
  have he' : fderiv ℝ v =ᶠ[𝓝 z] fderiv ℝ u :=
    he.eventually_nhds.mono fun a h => (show v =ᶠ[𝓝 a] u from h).fderiv_eq
  unfold Strict
  rw [he'.fderiv_eq]
  exact hu

omit [FiniteDimensional ℂ E] in
/-- Glue a uniformly lowered competitor to the prescribed outer collar. -/
theorem patch_le_envelope (hr : 0 < r) (hw : Candidate A H x r w)
    (hc : ∀ y ∈ ball x (4*r), 2*r ≤ dist y x → H y = w y)
    (hu : ∀ y ∈ ball x (13*r/4), ContDiffAt ℝ ∞ u y)
    (hp : ∀ y ∈ ball x (13*r/4), Strict A u y)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ y ∈ ball x (13*r/4), u y + δ ≤ H y)
    (hz : z ∈ ball x (3*r)) : u z ≤ envelope A H x r z := by
  classical
  let D := ball x (13*r/4)
  let g := fun y => smoothMax δ (u y) (w y)
  let f := fun y => if y ∈ D then g y else w y
  have he (y) (hy : 2*r < dist y x) : f =ᶠ[𝓝 y] w := by
    have hnear : ∀ᶠ a in 𝓝 y, 2*r < dist a x :=
      (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hy)
    filter_upwards [hnear] with a ha
    change 2*r < dist a x at ha
    by_cases had : a ∈ D
    · have h₁ := hl a had
      rw [hc a (ball_subset_ball (by linarith : 13*r/4 ≤ 4*r) had) ha.le] at h₁
      exact (ite_eq_left had).trans (smoothMax_right hδ h₁)
    · exact ite_eq_right had
  have hfg (y) (hy : y ∈ D) : f =ᶠ[𝓝 y] g :=
    (isOpen_ball.eventually_mem hy).mono fun a ha => ite_eq_left ha
  have hB (y) (hy : y ∈ ball x (4*r)) :
      ContDiffAt ℝ ∞ f y ∧ Strict A f y ∧ f y ≤ H y := by
    have hs := hw.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
    by_cases h : y ∈ D
    · have h' := hfg y h
      refine ⟨(smoothMax_contDiffAt δ (hu y h) hs).congr_of_eventuallyEq h',?_,?_⟩
      · apply Strict.congr (u := g) _ h'
        exact fun a ha => smoothMax_strict hδ (hu y h) hs a (Complex.I • a) _
          (hp y h a ha) (hw.strict y hy a ha)
      · rw [h'.self_of_nhds]
        exact (smoothMax_le hδ _ _).trans (max_le (hl _ h) (hw.le _ hy))
    · have h' := he y (by
        have := not_lt.mp (mt mem_ball.mpr h)
        linarith)
      exact ⟨hs.congr_of_eventuallyEq h', (hw.strict y hy).congr h',
        h'.self_of_nhds.le.trans (hw.le _ hy)⟩
  have hf : Candidate A H x r f :=
    ⟨fun y hy => (hB y hy).1.contDiffWithinAt, fun y hy => (hB y hy).2.1,
      fun y hy => (hB y hy).2.2⟩
  refine le_trans ?_ (hf.le_envelope (ball_subset_ball (by linarith : 3*r ≤ 4*r) hz))
  rw [(hfg z (ball_subset_ball (by linarith : 3*r ≤ 13*r/4) hz)).self_of_nhds]
  exact (le_max_left _ _).trans (smoothMax_bound hδ _ _).1

def Upper (H : E → ℝ) (x : E) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x (13*r/4), ∀ h : E, ‖h‖ < r/4 →
    H (z+h) + H (z-h) - 2 * H z ≤ C * ‖h‖^2

theorem upper_of_smooth (hr : 0 < r) (hu : ContDiffOn ℝ ∞ u (ball x (4*r))) :
    Upper u x r := by
  obtain ⟨C,hC,h⟩ := second_bound hr hu
  refine ⟨C,hC,fun z hz a ha => ?_⟩
  have ht := h z hz a ha
  rw [Real.norm_eq_abs] at ht
  linarith only [(le_abs_self _).trans ht]

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
theorem Upper.min (hu : Upper u x r) (hv : Upper v x r) :
    Upper (fun z => min (u z) (v z)) x r := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,k⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,fun z hz a ha => ?_⟩
  dsimp only
  rcases le_total (u z) (v z) with h₁|h₁
  · rw [min_eq_left h₁]
    linarith only [h z hz a ha,min_le_left (u (z+a)) (v (z+a)),
      min_le_left (u (z-a)) (v (z-a)),mul_nonneg hD (sq_nonneg ‖a‖)]
  · rw [min_eq_right h₁]
    linarith only [k z hz a ha,min_le_right (u (z+a)) (v (z+a)),
      min_le_right (u (z-a)) (v (z-a)),mul_nonneg hC (sq_nonneg ‖a‖)]

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
theorem Upper.congr (hu : Upper u x r) (hr : 0 < r) (h : ∀ z ∈ ball x (4*r), v z = u z) :
    Upper v x r := by
  obtain ⟨C,hC,h'⟩ := hu
  refine ⟨C,hC,fun z hz a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := shift_in hr hz ha
  rw [h _ h₁,h _ h₂,h z (ball_subset_ball (by linarith : 13*r/4 ≤ 4*r) hz)]
  exact h' z hz a ha

/-- The translated average is taken from two independent candidates.
A strictly convex quadratic times the squared shift compensates the second
difference of the background form. No local potential is required. -/
theorem envelope_second_difference (hr : 0 < r) (hA : ContDiffOn ℝ ∞ A (ball x (4*r)))
    (hw : Candidate A H x r w) (hc : ∀ y ∈ ball x (4*r), 2*r ≤ dist y x → H y = w y)
    (hH : Upper H x r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x (3*r), ∀ h : E, ‖h‖ < r/4 →
      envelope A H x r (z+h) + envelope A H x r (z-h) -
        2 * envelope A H x r z ≤ C * ‖h‖^2 := by
  obtain ⟨M,hM,hM'⟩ := second_bound hr hA
  obtain ⟨N,hN,hN'⟩ := hH
  obtain ⟨q,hq,hq₀,hq'⟩ := exists_quad E
  obtain ⟨B,hB⟩ := (isCompact_closedBall x (4*r)).exists_bound_of_continuousOn hq.continuous.continuousOn
  have hB₀ := (norm_nonneg _).trans (hB x (mem_closedBall_self (by positivity)))
  let P := M * B + N + 1
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨2 * P,by positivity,fun z hz h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h
    simp
    linarith
  have hδ : 0 < ‖h‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)
  have hpair (f g : E → ℝ) (hf : Candidate A H x r f) (hg : Candidate A H x r g) :
      f (z+h) + g (z-h) - 2 * envelope A H x r z ≤ 2 * P * ‖h‖^2 := by
    let p := fun y => 1/2 * f (y+h) + 1/2 * g (y-h) + (M * ‖h‖^2) * q y - P * ‖h‖^2
    have hs (y) (hy : y ∈ ball x (13*r/4)) :
        ContDiffAt ℝ ∞ f (y+h) ∧ ContDiffAt ℝ ∞ g (y-h) := by
      obtain ⟨hy₁,hy₂⟩ := shift_in hr hy hh
      exact ⟨hf.smooth.contDiffAt (isOpen_ball.mem_nhds hy₁),
        hg.smooth.contDiffAt (isOpen_ball.mem_nhds hy₂)⟩
    have hu (y) (hy : y ∈ ball x (13*r/4)) : ContDiffAt ℝ ∞ p y := by
      obtain ⟨h₁,h₂⟩ := hs y hy
      unfold p
      fun_prop
    have hp (y) (hy : y ∈ ball x (13*r/4)) : Strict A p y := by
      obtain ⟨h₁,h₂⟩ := hs y hy
      obtain ⟨hy₁,hy₂⟩ := shift_in hr hy hh
      exact corrected_strict h₁ h₂ (hf.strict _ hy₁) (hg.strict _ hy₂) hq (hq' y) hM (hM' y hy h hh)
    have hl (y) (hy : y ∈ ball x (13*r/4)) : p y + ‖h‖^2 ≤ H y := by
      obtain ⟨hy₁,hy₂⟩ := shift_in hr hy hh
      have hu : q y ≤ B := (le_abs_self _).trans
        (hB y (ball_subset_closedBall (ball_subset_ball (by linarith : 13*r/4 ≤ 4*r) hy)))
      unfold p P
      linarith only [hf.le _ hy₁,hg.le _ hy₂,hN' y hy h hh,
        mul_le_mul_of_nonneg_left hu (mul_nonneg hM hδ.le),mul_nonneg hN hδ.le]
    have he := patch_le_envelope hr hw hc hu hp hδ hl hz
    unfold p at he
    linarith only [he,mul_nonneg (mul_nonneg hM hδ.le) (hq₀ z)]
  by_contra! hbad
  let a := (envelope A H x r (z+h) + envelope A H x r (z-h) -
    2 * envelope A H x r z - 2 * P * ‖h‖^2)/3
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨f,hf,hf'⟩ := exists_candidate_gt hw (sub_lt_self (envelope A H x r (z+h)) ha)
  obtain ⟨g,hg,hg'⟩ := exists_candidate_gt hw (sub_lt_self (envelope A H x r (z-h)) ha)
  unfold a at hf' hg'
  linarith only [hbad,hpair f g hf hg,hf',hg']

theorem envelope_three {b : E → ℝ} (hr : 0 < r) (hA : ContDiffOn ℝ ∞ A (ball x (4*r)))
    (hw : Candidate A H x r w) (hc : ∀ z ∈ ball x (4*r), 2*r ≤ dist z x → H z = w z)
    (hu : ContDiffOn ℝ ∞ u (ball x (4*r))) (hv : ContDiffOn ℝ ∞ v (ball x (4*r)))
    (hb : ContDiffOn ℝ ∞ b (ball x (4*r)))
    (hH : ∀ z ∈ ball x (4*r), H z = min (min (u z) (v z)) (b z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x (3*r), ∀ h : E, ‖h‖ < r/4 →
      envelope A H x r (z+h) + envelope A H x r (z-h) -
        2 * envelope A H x r z ≤ C * ‖h‖^2 :=
  envelope_second_difference hr hA hw hc ((((upper_of_smooth hr hu).min
    (upper_of_smooth hr hv)).min (upper_of_smooth hr hb)).congr hr hH)

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
