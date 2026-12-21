import NonlinearBKNMorphism.Examples.Morphisms.WeierstrassSphere
import NonlinearBKNMorphism.Examples.EllipticSections.WeierstrassModel
import NonlinearBKNMorphism.Examples.Sections.TorusCharts

/-!
# A meromorphic function with simple zeros and poles on the square torus

Choose two distinct regular values `a` and `b` of the Weierstrass function.
The quotient `(℘ - a) / (℘ - b)` extends across each lattice point with
value one. Exchanging the two values exchanges the affine and reciprocal
charts on the target.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched

open Examples DegreeChange Complex Filter Topology
open scoped PeriodPair

private def cubic (L : PeriodPair) (x : ℂ) : ℂ := 4 * x ^ 3 - L.g₂ * x - L.g₃

private theorem regular_values (L : PeriodPair) :
    ∃ a b, a ≠ b ∧ cubic L a ≠ 0 ∧ cubic L b ≠ 0 := by
  obtain ⟨z, hz, hd⟩ := GraphDegree.Elliptic.regular_noncritical L
  rw [L.deriv_weierstrassP] at hd
  let a := ℘[L] z
  have ha : cubic L a ≠ 0 := by
    rw [show cubic L a = (℘'[L] z)^2 from (L.derivWeierstrassP_sq z hz).symm]
    exact pow_ne_zero _ hd
  have hc : ContinuousAt (cubic L) a := by unfold cubic; fun_prop
  have he : ∀ᶠ b in 𝓝[≠] a, cubic L b ≠ 0 :=
    (hc.eventually_ne ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hba⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨a, b, Ne.symm hba, ha, hb⟩

private theorem regular_deriv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (ha : cubic L (℘[L] z) ≠ 0) : deriv ℘[L] z ≠ 0 := by
  rw [L.deriv_weierstrassP]
  intro h
  apply ha
  exact (L.derivWeierstrassP_sq z hz).symm.trans (by rw [h]; norm_num)

open Classical in
private def ratio (L : PeriodPair) (a b z : ℂ) : Sphere :=
  if z ∈ L.lattice then ↑(1 : ℂ)
  else if ℘[L] z = b then OnePoint.infty
  else ↑((℘[L] z - a) / (℘[L] z - b))

private theorem ratio_periodic (L : PeriodPair) (a b z w : ℂ) (hw : w ∈ L.lattice) :
    ratio L a b (z + w) = ratio L a b z := by
  have h : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
    L.lattice.toAddSubgroup.add_mem_cancel_right hw
  unfold ratio
  rw [h, L.weierstrassP_add_coe z ⟨w, hw⟩]

private theorem switch_ratio (L : PeriodPair) {a b : ℂ} (hab : a ≠ b) (z : ℂ) :
    switchChart (ratio L a b z) = ratio L b a z := by
  by_cases hz : z ∈ L.lattice
  · simp [ratio, hz, switch_coe one_ne_zero]
  by_cases ha : ℘[L] z = a
  · simp [ratio, hz, ha, hab]
  by_cases hb : ℘[L] z = b
  · simp [ratio, hz, hb, Ne.symm hab]
  have hn := div_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  simp [ratio, hz, ha, hb, switch_coe hn, inv_div]

private def RegularAt (g : ℂ → ℂ) (z : ℂ) : Prop :=
  AnalyticAt ℂ g z ∧ (g z = 0 → deriv g z ≠ 0)

private theorem local_affine (L : PeriodPair) {a b z : ℂ} (ha : cubic L a ≠ 0)
    (hs : ratio L a b z ∈ affineChart.source) :
    ∃ g : ℂ → ℂ, RegularAt g z ∧ ∀ᶠ t in 𝓝 z, ratio L a b t = ↑(g t) := by
  by_cases hz : z ∈ L.lattice
  · have ho := L.order_weierstrassP z hz
    have hn : 0 < meromorphicOrderAt (L.weierstrassP)⁻¹ z := by
      rw [meromorphicOrderAt_inv, ho, neg_neg]
      norm_num
    have hp : ℘[L] z = 0 := L.weierstrassP_coe ⟨z,hz⟩
    have hi : AnalyticAt ℂ (L.weierstrassP)⁻¹ z :=
      AnalyticAt.of_meromorphicOrderAt_pos hn (by simp [hp])
    let g := fun t : ℂ => (1 - a * (℘[L] t)⁻¹) / (1 - b * (℘[L] t)⁻¹)
    have hD : ∀ c : ℂ, AnalyticAt ℂ (fun t => 1 - c * (℘[L] t)⁻¹) z :=
      fun c => analyticAt_const.sub (analyticAt_const.mul hi)
    have hnb : 1 - b * (℘[L] z)⁻¹ ≠ 0 := by simp [hp]
    refine ⟨g, ⟨(hD a).div (hD b) hnb, by simp [g, hp]⟩, ?_⟩
    have he := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (L.meromorphic_weierstrassP z)).mp (by rw [ho]; norm_num)
    filter_upwards [eventually_nhdsWithin_iff.mp he, (hD b).continuousAt.eventually_ne hnb]
      with t ht hd
    by_cases ht' : t ∈ L.lattice
    · have h0 : ℘[L] t = 0 := L.weierstrassP_coe ⟨t, ht'⟩
      simp [ratio, ht', g, h0]
    have ht0 : ℘[L] t ≠ 0 := ht (show t ≠ z by rintro rfl; contradiction)
    have htb : ℘[L] t ≠ b := by
      intro e
      apply hd
      rw [← e, mul_inv_cancel₀ ht0, sub_self]
    have heq : (℘[L] t - a) / (℘[L] t - b) = g t := by
      have he (c : ℂ) : 1 - c * (℘[L] t)⁻¹ = (℘[L] t - c) / (℘[L] t) := by
        rw [sub_div, div_self ht0, div_eq_mul_inv]
      unfold g
      rw [he a, he b, div_div_div_cancel_right₀ ht0]
    simp [ratio, ht', htb, heq]
  · have hb : ℘[L] z ≠ b := by
      intro h
      exact (show ratio L a b z ≠ OnePoint.infty from hs) (by simp [ratio, hz, h])
    have hp := L.analyticOnNhd_weierstrassP z hz
    have hn := sub_ne_zero.mpr hb
    let g := fun t : ℂ => (℘[L] t - a) / (℘[L] t - b)
    refine ⟨g, ⟨(hp.sub analyticAt_const).div (hp.sub analyticAt_const) hn, ?_⟩, ?_⟩
    · intro h
      have hz' : ℘[L] z - a = 0 := (div_eq_zero_iff.mp h).resolve_right hn
      have hder := regular_deriv L hz (by rwa [sub_eq_zero.mp hz'])
      have d := hp.differentiableAt.hasDerivAt
      have hd := ((d.sub_const a).fun_div (d.sub_const b) hn).deriv
      unfold g
      rw [hd, hz', zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero hder hn) (pow_ne_zero _ hn)
    · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz, hp.continuousAt.eventually_ne hb]
        with t ht h
      simp [ratio, show t ∉ L.lattice from ht, h, g]

private theorem affine_regular (L : PeriodPair) {a b z : ℂ} (ha : cubic L a ≠ 0)
    (hs : ratio L a b z ∈ affineChart.source) :
    ContinuousAt (ratio L a b) z ∧ RegularAt (fun u => affineChart (ratio L a b u)) z := by
  obtain ⟨g, ⟨hg, hd⟩, he⟩ := local_affine L ha hs
  have hc : (fun u => affineChart (ratio L a b u)) =ᶠ[𝓝 z] g := by
    filter_upwards [he] with t ht
    rw [ht]
    rfl
  refine ⟨(OnePoint.continuous_coe.continuousAt.comp hg.continuousAt).congr (Filter.EventuallyEq.symm he),
    hg.congr hc.symm, ?_⟩
  rw [hc.deriv_eq]
  intro h
  exact hd (hc.eq_of_nhds.symm.trans h)

private theorem ratio_continuous (L : PeriodPair) {a b : ℂ} (hab : a ≠ b)
    (ha : cubic L a ≠ 0) (hb : cubic L b ≠ 0) : Continuous (ratio L a b) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hs : ratio L a b z = OnePoint.infty
  · have hs' : ratio L b a z ∈ affineChart.source := by
      rw [← switch_ratio L hab, hs, switch_infty]
      exact OnePoint.coe_ne_infty _
    have he : ratio L a b = switchChart ∘ ratio L b a :=
      funext fun w => (switch_ratio L hab.symm w).symm
    rw [he]
    exact switch_continuous.continuousAt.comp (affine_regular L hb hs').1
  · exact (affine_regular L ha (b := b) (z := z) hs).1

private def squarePeriods : PeriodPair := Subexamples.Conic.Elliptic.periods I (by simp)

private theorem lattice_mem {z : ℂ} (hz : z ∈ Square.lattice) :
    z ∈ squarePeriods.lattice := by
  have he : Set.range basisOneI = ({(1 : ℂ), I} : Set ℂ) := by
    rw [coe_basisOneI]
    ext w
    simp [or_comm]
  change z ∈ Submodule.span ℤ (Set.range basisOneI) at hz
  rw [he] at hz
  exact hz

private def quotientRatio (a b : ℂ) : Square.Torus → Sphere :=
  Quotient.lift (ratio squarePeriods a b) (by
    intro z w h
    have he : (QuotientAddGroup.mk z : Square.Torus) = QuotientAddGroup.mk w :=
      Quotient.sound h
    rw [QuotientAddGroup.eq] at he
    have hh := ratio_periodic squarePeriods a b z _ (lattice_mem he)
    simpa using hh.symm)

/-- The square elliptic curve admits a sphere-valued meromorphic function
which attains zero and whose zeros and poles are all simple. -/
theorem exists_function : ∃ g : Square.Torus → Sphere, Continuous g ∧
    (∃ s, g s = ↑(0 : ℂ)) ∧
    ∀ (z : ℂ) (e : OpenPartialHomeomorph Sphere ℂ),
      (e = affineChart ∨ e = inftyChart) → g (Square.π z) ∈ e.source →
        AnalyticAt ℂ (fun u => e (g (Square.π u))) z ∧
          (e (g (Square.π z)) = 0 → deriv (fun u => e (g (Square.π u))) z ≠ 0) := by
  obtain ⟨a, b, hab, ha, hb⟩ := regular_values squarePeriods
  refine ⟨quotientRatio a b, ?_, ?_, ?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk Square.lattice).continuous_iff.mpr
      (ratio_continuous squarePeriods hab ha hb)
  · obtain ⟨z, hz, h⟩ := EllipticSections.Weierstrass.surjective_P squarePeriods a
    refine ⟨Square.π z, ?_⟩
    change ratio squarePeriods a b z = ↑(0 : ℂ)
    simp [ratio, hz, h, hab]
  · intro z e he hs
    rcases he with rfl | rfl
    · exact (affine_regular squarePeriods ha (b := b) (z := z) hs).2
    · have hs' : ratio squarePeriods b a z ∈ affineChart.source := by
        rw [← switch_ratio squarePeriods hab]
        exact hs.2
      change RegularAt (fun u => affineChart (switchChart (ratio squarePeriods a b u))) z
      simp_rw [switch_ratio squarePeriods hab]
      exact (affine_regular squarePeriods hb hs').2

end NonlinearBKNMorphism.Branched

