import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import ComplexFiberBundle.Geometry.Mabuchi.RoofAlex

/-! Local tests for envelopes of smooth strictly plurisubharmonic functions. -/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {D : Set E} {z : E} {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U H : E → ℝ}


namespace RoofTest

/-- At a strict upper contact the inequality for the Levi form is inherited
from the approximating family. There need be no maximizing function. -/
theorem upper (hD : D ∈ 𝓝 z) (hA : ContinuousAt A z)
    (hs : ∀ b < U z, ∃ f : E → ℝ, b < f z ∧ ContDiffOn ℝ ∞ f D ∧
      ∀ y ∈ D, f y ≤ U y ∧ LocalRoof.Strict A f y)
    (hu : ContinuousOn U D) {P : E → ℝ} (hp : ContDiff ℝ ∞ P)
    (he : P z = U z) (ht : ∀ᶠ y in 𝓝[≠] z, U y < P y) (v : E) :
    0 ≤ 2 * A z v (Complex.I • v) +
      fderiv ℝ (fderiv ℝ P) z v v +
      fderiv ℝ (fderiv ℝ P) z (Complex.I • v) (Complex.I • v) := by
  by_cases hv : v = 0
  · simp [hv]
  let _ : Nontrivial E := ⟨v,0,hv⟩
  let Q := fun y => 2 * A y v (Complex.I • v) + fderiv ℝ (fderiv ℝ P) y v v +
    fderiv ℝ (fderiv ℝ P) y (Complex.I • v) (Complex.I • v)
  change 0 ≤ Q z
  by_contra! hneg
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ P) := hp.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by simp)
  have hq : ContinuousAt Q z :=
    ((continuousAt_const.mul ((hA.clm_apply continuousAt_const).clm_apply continuousAt_const)).add
      ((h₂.continuous.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)).add
        ((h₂.continuous.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)
  let V := interior D ∩ {y | Q y < 0} ∩ {y | y ≠ z → U y < P y}
  have hV : V ∈ 𝓝 z := inter_mem
    (inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hD))
      (hq (Iio_mem_nhds hneg))) (eventually_nhdsWithin_iff.mp ht)
  have hsub : V ⊆ D := fun _ h => interior_subset h.1.1
  let S := {f : E → ℝ | ContDiffOn ℝ ∞ f D ∧ ∀ y ∈ D, f y ≤ U y ∧ LocalRoof.Strict A f y}
  have hh : ∀ f ∈ S, ContinuousOn f V ∧ ∀ y ∈ V, f y ≤ U y :=
    fun _ h => ⟨h.1.continuousOn.mono hsub,fun y hy => (h.2 y (hsub hy)).1⟩
  have hm : ∀ b < U z, ∃ f ∈ S, b < f z := by
    intro b hb
    obtain ⟨f,hf,hc,h⟩ := hs b hb
    exact ⟨f,⟨hc,h⟩,hf⟩
  obtain ⟨f,hf,y,hy,hmax⟩ := near_contact hV hp.continuous.continuousOn hh (hu.mono hsub)
    he.symm (fun _ h => h.2) (fun _ _ => by simp) hm
  have hfy : ContDiffAt ℝ 2 f y := (hf.1.contDiffAt (mem_interior_iff_mem_nhds.mp hy.1.1)).of_le
    (by simp)
  have hle := hessian_upper (hp.contDiffAt.of_le (by simp)) hfy hmax
  have hl := (hf.2 y (hsub hy)).2 v hv
  exact (not_le.mpr hy.1.2) (hl.le.trans
    (add_le_add (add_le_add le_rfl (hle v)) (hle (Complex.I • v))))

/-- Strict positivity in complex directions is open, uniformly in the
direction, for continuous variations of both the form and the Hessian. -/
theorem strict_near {T : Type} [TopologicalSpace T] {t : T}
    {L B : T → E →L[ℝ] E →L[ℝ] ℝ} (hL : ContinuousAt L t) (hB : ContinuousAt B t)
    (h : ∀ a : E, a ≠ 0 → 0 < 2 * L t a (Complex.I • a) + B t a a +
      B t (Complex.I • a) (Complex.I • a)) :
    ∀ᶠ s in 𝓝 t, ∀ a : E, a ≠ 0 → 0 < 2 * L s a (Complex.I • a) + B s a a +
      B s (Complex.I • a) (Complex.I • a) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let F := fun p : T × E => 2 * L p.1 p.2 (Complex.I • p.2) + B p.1 p.2 p.2 +
    B p.1 (Complex.I • p.2) (Complex.I • p.2)
  let V := interior {p | 0 < F p}
  have hi : ({t} : Set T) ×ˢ sphere (0:E) 1 ⊆ V := by
    rintro ⟨s,a⟩ ⟨hs,ha⟩
    change s = t at hs
    subst s
    have hn : a ≠ 0 := by
      intro e
      have he : dist a 0 = 1 := ha
      simp [e] at he
    have hc : ContinuousAt (fun p : T × E => Complex.I • p.2) (t,a) :=
      continuousAt_snd.const_smul _
    have h₁ : ContinuousAt (fun p : T × E => L p.1) (t,a) := hL.comp continuousAt_fst
    have h₂ : ContinuousAt (fun p : T × E => B p.1) (t,a) := hB.comp continuousAt_fst
    have hf : ContinuousAt F (t,a) :=
      ((continuousAt_const.mul ((h₁.clm_apply continuousAt_snd).clm_apply hc)).add
        ((h₂.clm_apply continuousAt_snd).clm_apply continuousAt_snd)).add
          ((h₂.clm_apply hc).clm_apply hc)
    exact mem_interior_iff_mem_nhds.mpr (hf (Ioi_mem_nhds (h a hn)))
  obtain ⟨O,W,ho,_,ht,hw,hp⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:E) 1) isOpen_interior hi
  filter_upwards [ho.mem_nhds (ht (mem_singleton t))] with s hs
  intro a ha
  let c := ‖a‖⁻¹
  have he : c • a ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr ha)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hq : 0 < F (s,c • a) := interior_subset (hp (show (s,c • a) ∈ O ×ˢ W from ⟨hs,hw he⟩))
  have e : F (s,c • a) = c^2 * F (s,a) := by
    simp only [F,smul_comm Complex.I c,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [e] at hq
  exact pos_of_mul_pos_right hq (sq_nonneg _)


/-- On a sufficiently small sphere a strict lower support has a positive
uniform gap. A constant shift can use this gap without changing its Hessian. -/
theorem lift_support (hD : D ∈ 𝓝 z) (hu : ContinuousOn U D) (hH : ContinuousAt H z)
    (hlt : U z < H z) {P : E → ℝ} (hp : ContDiff ℝ ∞ P)
    (he : P z = U z) (ht : ∀ᶠ y in 𝓝[≠] z, P y < U y)
    (hs : ∀ᶠ y in 𝓝 z, LocalRoof.Strict A P y) :
    ∃ (r : ℝ) (q : E → ℝ), (∃ δ : ℝ, 0 < δ ∧ q = fun y => P y + δ) ∧
      0 < r ∧ closedBall z r ⊆ D ∧ ContDiff ℝ ∞ q ∧
      U z < q z ∧ (∀ y ∈ closedBall z r, LocalRoof.Strict A q y ∧ q y < H y) ∧
      ∀ y ∈ sphere z r, q y < U y := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨a,ha,hb⟩ := exists_between (sub_pos.mpr (he.trans_lt hlt))
  have hh : ∀ᶠ y in 𝓝 z, a < H y - P y :=
    (hH.sub hp.continuous.continuousAt).eventually (Ioi_mem_nhds hb)
  have h : ∀ᶠ y in 𝓝 z, y ∈ D ∧ LocalRoof.Strict A P y ∧ a < H y - P y ∧
      (y ≠ z → P y < U y) := by
    filter_upwards [hD,hs,hh,eventually_nhdsWithin_iff.mp ht] with y hd hs' hh' ht'
    exact ⟨hd,hs',hh',ht'⟩
  obtain ⟨r,hr,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have hsub : closedBall z r ⊆ D := fun _ hy => (hc hy).1
  have hgap : ∃ b : ℝ, 0 < b ∧ ∀ y ∈ sphere z r, b ≤ U y - P y := by
    by_cases hne : (sphere z r).Nonempty
    · obtain ⟨y,hy,hmin⟩ := (isCompact_sphere z r).exists_isMinOn hne
        ((hu.sub hp.continuous.continuousOn).mono (sphere_subset_closedBall.trans hsub))
      have hn : y ≠ z := by
        intro e
        have h' : dist y z = r := hy
        rw [e,dist_self] at h'
        exact hr.ne h'
      exact ⟨U y - P y,sub_pos.mpr ((hc (sphere_subset_closedBall hy)).2.2.2 hn),
        fun _ hw => hmin hw⟩
    exact ⟨1,zero_lt_one,fun y hy => (hne ⟨y,hy⟩).elim⟩
  obtain ⟨b,hb',hle⟩ := hgap
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min ha hb')
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  refine ⟨r,fun y => P y + δ,⟨δ,hδ,rfl⟩,hr,hsub,hp.add contDiff_const,he.symm.trans_lt (lt_add_of_pos_right _ hδ),?_,?_⟩
  · intro y hy
    obtain ⟨_,hy',hh',_⟩ := hc hy
    refine ⟨?_,by linarith⟩
    have eq : fderiv ℝ (fun y => P y + δ) = fderiv ℝ P := by
      funext y
      simp
    unfold LocalRoof.Strict
    rw [eq]
    exact hy'
  · intro y hy
    linarith [hle y hy]

end RoofTest



theorem roof_semipositive (hD : D ∈ 𝓝 z) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) z) (hA : ContinuousAt A z)
    (hs : ∀ b < U z, ∃ f : E → ℝ, b < f z ∧ ContDiffOn ℝ ∞ f D ∧
      ∀ y ∈ D, f y ≤ U y ∧ LocalRoof.Strict A f y) (v : E) :
    0 ≤ 2 * A z v (Complex.I • v) +
      fderiv ℝ (fderiv ℝ U) z v v +
      fderiv ℝ (fderiv ℝ U) z (Complex.I • v) (Complex.I • v) := by
  let F := fun ε : ℝ => 2 * A z v (Complex.I • v) +
      (fderiv ℝ (fderiv ℝ U) z v v + ε * alexForm E v v) +
      (fderiv ℝ (fderiv ℝ U) z (Complex.I • v) (Complex.I • v) +
        ε * alexForm E (Complex.I • v) (Complex.I • v))
  have hf : Continuous F := by unfold F; fun_prop
  suffices 0 ≤ F 0 by simpa only [F,zero_mul,add_zero] using this
  apply ge_of_tendsto (hf.continuousWithinAt (x := 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht := quadratic_support hD hd hx (show 0 < ε from hε)
  have h := RoofTest.upper hD hA hs hd.continuousOn (contactPoly_smooth U z ε)
    (contactPoly_self U z ε) (ht.mono fun _ a => a.2) v
  simpa only [F,contactPoly_hessian] using h

theorem roof_contact_upper (hD : D ∈ 𝓝 z) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) z) (hf : ContDiffAt ℝ 2 H z)
    (hle : ∀ᶠ y in 𝓝 z, U y ≤ H y) (he : U z = H z) (v : E) :
    fderiv ℝ (fderiv ℝ U) z v v ≤ fderiv ℝ (fderiv ℝ H) z v v := by
  let F := fun ε : ℝ => fderiv ℝ (fderiv ℝ U) z v v + (-ε) * alexForm E v v
  have hf' : Continuous F := by unfold F; fun_prop
  suffices F 0 ≤ fderiv ℝ (fderiv ℝ H) z v v by simpa [F] using this
  apply le_of_tendsto (hf'.continuousWithinAt (x := 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht := quadratic_support hD hd hx (show 0 < ε from hε)
  have hm : IsLocalMax (contactPoly U z (-ε) - H) z := by
    change ∀ᶠ y in 𝓝 z, contactPoly U z (-ε) y - H y ≤ contactPoly U z (-ε) z - H z
    filter_upwards [hle,eventually_nhdsWithin_iff.mp ht] with y hy hy'
    by_cases e : y = z
    · rw [e]
    rw [contactPoly_self,he,sub_self]
    exact sub_nonpos.mpr ((hy' e).1.le.trans hy)
  have h := hessian_upper hf ((contactPoly_smooth U z (-ε)).contDiffAt.of_le (by simp)) hm v
  simpa only [F,contactPoly_hessian] using h

theorem roof_lift_quadratic (hD : D ∈ 𝓝 z) (hA : ContinuousAt A z)
    (hd : DifferentiableOn ℝ U D) (hx : DifferentiableAt ℝ (fderiv ℝ U) z)
    (hH : ContinuousAt H z) (hlt : U z < H z) (hpos : LocalRoof.Strict A U z) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (r : ℝ) (q : E → ℝ),
      (∃ δ : ℝ, 0 < δ ∧ q = fun y => contactPoly U z (-ε) y + δ) ∧
      0 < r ∧ closedBall z r ⊆ D ∧ ContDiff ℝ ∞ q ∧
      U z < q z ∧ (∀ y ∈ closedBall z r, LocalRoof.Strict A q y ∧ q y < H y) ∧
      ∀ y ∈ sphere z r, q y < U y := by
  let B := fun p : E × ℝ => fderiv ℝ (fderiv ℝ U) z + (-p.2) • alexForm E
  have hb : ContinuousAt B (z,0) :=
    continuousAt_const.add (continuousAt_snd.neg.smul continuousAt_const)
  have ha : ContinuousAt (fun p : E × ℝ => A p.1) (z,0) := hA.comp continuousAt_fst
  have hs := RoofTest.strict_near ha hb (by
    intro a h
    simpa only [B,neg_zero,add_apply,smul_apply,smul_eq_mul,zero_mul,add_zero] using hpos a h)
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp hs
  have h' : W ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds hW
  obtain ⟨ε,hε,hε'⟩ := Filter.nonempty_of_mem (inter_mem h' self_mem_nhdsWithin)
  have ht := quadratic_support hD hd hx (show 0 < ε from hε')
  refine ⟨ε,hε',RoofTest.lift_support hD hd.continuousOn hH hlt (contactPoly_smooth U z (-ε))
    (contactPoly_self U z (-ε)) (ht.mono fun _ a => a.1) ?_⟩
  filter_upwards [hV] with y hy
  intro v hv
  have hq := h (show (y,ε) ∈ V ×ˢ W from ⟨hy,hε⟩) v hv
  simpa only [B,contactPoly_hessian,add_apply,smul_apply,smul_eq_mul] using hq

theorem roof_lift_test (hD : D ∈ 𝓝 z) (hA : ContinuousAt A z)
    (hd : DifferentiableOn ℝ U D) (hx : DifferentiableAt ℝ (fderiv ℝ U) z)
    (hH : ContinuousAt H z) (hlt : U z < H z) (hpos : LocalRoof.Strict A U z) :
    ∃ (r : ℝ) (q : E → ℝ), 0 < r ∧ closedBall z r ⊆ D ∧ ContDiff ℝ ∞ q ∧
      U z < q z ∧ (∀ y ∈ closedBall z r, LocalRoof.Strict A q y ∧ q y < H y) ∧
      ∀ y ∈ sphere z r, q y < U y := by
  obtain ⟨_,_,r,q,_,h⟩ := roof_lift_quadratic hD hA hd hx hH hlt hpos
  exact ⟨r,q,h⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
