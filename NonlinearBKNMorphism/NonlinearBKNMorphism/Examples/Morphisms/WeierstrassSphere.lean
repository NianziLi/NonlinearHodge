import NonlinearBKNMorphism.Examples.Morphisms.Elliptic
import NonlinearBKNMorphism.Examples.Subfibrations.EllipticConic

/-!
# The Weierstrass map to the Riemann sphere in Example 6.13

The target is the one-point compactification with the two standard charts.
The reciprocal local representative gives smoothness at lattice points.
The obstruction to the Higgs equation is evaluated by the manifold
differential of the map on the punctured plane.
-/

noncomputable section

namespace NonlinearBKNMorphism.GraphDegree.Elliptic

open Complex Filter DegreeChange
open scoped Manifold ContDiff Topology

local notation "J" => 𝓘(ℂ,ℂ)
local notation "R" => 𝓘(ℝ,ℂ)

/-- Use the one-point compactification topology on the values of the two-chart
description in `Elliptic`. -/
def sphereValue (p : POne) : Sphere := p

/-- The same two charts as for the degree calculation, now with smooth
complex transitions. -/
scoped instance sphereComplexManifold : IsManifold J ∞ Sphere := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 J) he he').1
  change ContDiffOn ℂ 1 (fun x => e' (e.symm x))
    ((e.symm.trans e').source ∩ Set.range (id : ℂ → ℂ)) at h
  rw [Set.range_id, Set.inter_univ] at h
  exact ((h.differentiableOn one_ne_zero).contDiffOn (e.symm.trans e').open_source).mono
    (fun _ hx => hx.1)

scoped instance sphereRealManifold : IsManifold R ∞ Sphere := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  exact ContDiffOn.restrict_scalars ℝ
    (StructureGroupoid.compatible (contDiffGroupoid ∞ J) he he').1

theorem HolomorphicAt.smooth_sphere {f : ℂ → POne} {z : ℂ} (h : HolomorphicAt f z) :
    ContMDiffAt J J ∞ (sphereValue ∘ f) z := by
  rcases h with ⟨g,hg,he⟩ | ⟨g,hg,he⟩
  · have hc : ContMDiffOn J J ∞ affineChart.symm affineChart.target :=
      contMDiffOn_chart_symm (x := (↑(0:ℂ) : Sphere))
    have ha := hc.contMDiffAt (x := g z) (affineChart.open_target.mem_nhds (Set.mem_univ _))
    apply (ha.comp z (contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact congrArg sphereValue ht
  · have hc : ContMDiffOn J J ∞ inftyChart.symm inftyChart.target :=
      contMDiffOn_chart_symm (x := (OnePoint.infty : Sphere))
    have hx : g z ∈ inftyChart.target := ⟨Set.mem_univ _,Set.mem_univ _⟩
    have ha := hc.contMDiffAt (inftyChart.open_target.mem_nhds hx)
    apply (ha.comp z (contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    change sphereValue (f t) = switchChart ↑(g t)
    by_cases hg' : g t = 0
    · rw [ht, ite_eq_left hg', hg', switch_zero]
      rfl
    · rw [ht, ite_eq_right hg', switch_coe hg']
      rfl

theorem HolomorphicAt.real_smooth_sphere {f : ℂ → POne} {z : ℂ} (h : HolomorphicAt f z) :
    ContMDiffAt R R ∞ (sphereValue ∘ f) z := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp h.smooth_sphere
  refine contMDiffAt_iff.mpr ⟨hc,?_⟩
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hd ⊢
  exact hd.restrict_scalars ℝ

/-- At a point with a local affine representative, the preferred tangent
coordinate on the sphere is exactly its affine coordinate. -/
theorem affine_mfderiv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {f : ℂ → Sphere} {g : ℂ → ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) f z)
    (he : ∀ᶠ t in 𝓝 z, f t = ↑(g t)) :
    (show ℂ →L[𝕜] ℂ from mfderiv 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) f z) = fderiv 𝕜 g z := by
  have hc : (chartAt ℂ (f z)) ∘ f =ᶠ[𝓝 z] g := by
    rw [he.self_of_nhds]
    filter_upwards [he] with t ht
    rw [Function.comp_apply, ht]
    rfl
  unfold mfderiv
  rw [ite_eq_left hf]
  change fderivWithin 𝕜 (chartAt ℂ (f z) ∘ f) (Set.range (id : ℂ → ℂ)) z = _
  rw [Set.range_id, fderivWithin_univ, hc.fderiv_eq]

variable (L : PeriodPair)

def sphereMap (w : ℂ) : Sphere := sphereValue (ellipticMap L w)

theorem sphereMap_periodic (z t : ℂ) (ht : t ∈ L.lattice) :
    sphereMap L (z + t) = sphereMap L z := congrArg sphereValue (ellipticMap_periodic L z t ht)

theorem sphereMap_smooth : ContMDiff J J ∞ (sphereMap L) :=
  fun w => (holomorphic L w).smooth_sphere

theorem sphereMap_real_smooth : ContMDiff R R ∞ (sphereMap L) :=
  fun w => (holomorphic L w).real_smooth_sphere

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

def spherePunctured (z : ℂ) : Sphere := sphereValue (onPunctured q h₀ h₁ z)

theorem spherePunctured_exp (w : ℂ) :
    spherePunctured q h₀ h₁ (Complex.exp w) = sphereMap (periods q h₀ h₁) w :=
  congrArg sphereValue (onPunctured_exp q h₀ h₁ w)

theorem spherePunctured_q (z : ℂ) (hz : z ≠ 0) :
    spherePunctured q h₀ h₁ (q * z) = spherePunctured q h₀ h₁ z :=
  congrArg sphereValue (onPunctured_q q h₀ h₁ z hz)

theorem spherePunctured_smooth (z : ℂ) (hz : z ≠ 0) :
    ContMDiffAt J J ∞ (spherePunctured q h₀ h₁) z :=
  (holomorphic_onPunctured q h₀ h₁ z hz).smooth_sphere

theorem spherePunctured_real_smooth (z : ℂ) (hz : z ≠ 0) :
    ContMDiffAt R R ∞ (spherePunctured q h₀ h₁) z :=
  (holomorphic_onPunctured q h₀ h₁ z hz).real_smooth_sphere

/-- Both differentials of the actual sphere-valued map on the punctured
plane obstruct the Higgs equation at the same point. -/
theorem spherePunctured_defects :
    ∃ z : ℂ, z ≠ 0 ∧
      mfderiv J J (spherePunctured q h₀ h₁) z (-(Real.log q : ℂ) / 2 * z) ≠ 0 ∧
      mfderiv R R (spherePunctured q h₀ h₁) z (-(Real.log q : ℂ) / 2 * z) ≠ 0 := by
  obtain ⟨z,g,hz,he,hg,hn⟩ := nonzero_higgs_defect q h₀ h₁
  have ha : ∀ᶠ t in 𝓝 z, spherePunctured q h₀ h₁ t = ↑(g t) :=
    he.mono fun _ h => congrArg sphereValue h
  let v := -(Real.log q : ℂ) / 2 * z
  have hv : v * deriv g z ≠ 0 := by rw [mul_comm]; exact hn
  have hc := affine_mfderiv
    ((spherePunctured_smooth q h₀ h₁ z hz).mdifferentiableAt (by simp)) ha
  have hr := affine_mfderiv
    ((spherePunctured_real_smooth q h₀ h₁ z hz).mdifferentiableAt (by simp)) ha
  rw [hg.hasDerivAt.hasFDerivAt.fderiv] at hc
  rw [(hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv] at hr
  exact ⟨z,hz, fun h => hv ((DFunLike.congr_fun hc v).symm.trans h),
    fun h => hv ((DFunLike.congr_fun hr v).symm.trans h)⟩

theorem spherePunctured_defect :
    ∃ z : ℂ, z ≠ 0 ∧
      mfderiv J J (spherePunctured q h₀ h₁) z (-(Real.log q : ℂ) / 2 * z) ≠ 0 := by
  obtain ⟨z,hz,h,_⟩ := spherePunctured_defects q h₀ h₁
  exact ⟨z,hz,h⟩

/-- Nonzero defect in logarithmic coordinates before passage to the source
quotient. The logarithmic Higgs vector is constant. -/
theorem sphereMap_defects :
    ∃ w : ℂ, w ∉ (periods q h₀ h₁).lattice ∧
      mfderiv J J (sphereMap (periods q h₀ h₁)) w (-(Real.log q : ℂ) / 2) ≠ 0 ∧
      mfderiv R R (sphereMap (periods q h₀ h₁)) w (-(Real.log q : ℂ) / 2) ≠ 0 := by
  let Λ := periods q h₀ h₁
  obtain ⟨w,hw,hd⟩ := regular_noncritical Λ
  have ha : ∀ᶠ t in 𝓝 w, sphereMap Λ t = ↑(Λ.weierstrassP t) := by
    filter_upwards [Λ.isClosed_lattice.isOpen_compl.eventually_mem hw] with t ht
    exact congrArg sphereValue (show ellipticMap Λ t = some (Λ.weierstrassP t) from ite_eq_right ht)
  have hg := (Λ.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt.hasFDerivAt
  let v := -(Real.log q : ℂ) / 2
  have hv : v * deriv Λ.weierstrassP w ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr
      (ofReal_ne_zero.mpr (Real.log_neg h₀ h₁).ne)) two_ne_zero) hd
  have hc := affine_mfderiv ((sphereMap_smooth Λ w).mdifferentiableAt (by simp)) ha
  have hr := affine_mfderiv ((sphereMap_real_smooth Λ w).mdifferentiableAt (by simp)) ha
  rw [hg.fderiv] at hc
  rw [(hg.restrictScalars ℝ).fderiv] at hr
  exact ⟨w,hw, fun h => hv ((DFunLike.congr_fun hc v).symm.trans h),
    fun h => hv ((DFunLike.congr_fun hr v).symm.trans h)⟩

section Curve

open Subexamples.Conic.Elliptic

/-- The map on the compact logarithmic elliptic curve. -/
def onCurve : Base L → Sphere :=
  Quotient.lift (sphereMap L) (by
    intro a b h
    have ht : b - a ∈ L.lattice := by
      change b - a ∈ group L
      rw [sub_eq_neg_add, ← QuotientAddGroup.eq]
      exact Quotient.sound h
    simpa only [add_sub_cancel] using (sphereMap_periodic L a (b - a) ht).symm)

@[simp] theorem onCurve_projection (w : ℂ) : onCurve L (projection L w) = sphereMap L w := rfl

theorem onCurve_smooth : ContMDiff J J ∞ (onCurve L) := by
  intro x
  have hx := mem_chart_source ℂ x
  let c := chartAt ℂ x
  have hs := (contMDiffOn_chart (I := J) (n := ∞) (x := x)).contMDiffAt
    (c.open_source.mem_nhds hx)
  apply ((sphereMap_smooth L _).comp x hs).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  exact congrArg (onCurve L) (atlasChart_right L _ hy).symm

theorem onCurve_nonconstant : ∃ x y, onCurve L x ≠ onCurve L y := by
  obtain ⟨w,hw,_⟩ := regular_noncritical L
  refine ⟨projection L w, projection L 0, ?_⟩
  have h : ellipticMap L w = some (L.weierstrassP w) := ite_eq_right hw
  have h₀ : ellipticMap L 0 = none := ite_eq_left L.lattice.zero_mem
  change sphereValue (ellipticMap L w) ≠ sphereValue (ellipticMap L 0)
  rw [h,h₀]
  exact OnePoint.coe_ne_infty _

end Curve

section Multiplicative

open scoped Subexamples.Conic.Elliptic
open Subexamples.Conic.Elliptic (Base projection group covering atlasChart translation)

/-- The logarithmic representative for the multiplicative quotient. -/
def logClass (z : ℂ) : Base (periods q h₀ h₁) :=
  projection _ (Complex.log z)

theorem logClass_exp (w : ℂ) :
    logClass q h₀ h₁ (Complex.exp w) = projection (periods q h₀ h₁) w := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero w))
  symm
  rw [logClass, hn]
  apply QuotientAddGroup.eq.mpr
  rw [neg_add_cancel_left]
  exact PeriodPair.mem_lattice.mpr ⟨0,n,by simp [periods]⟩

theorem logClass_surjective (x : Base (periods q h₀ h₁)) :
    ∃ z : ℂ, z ≠ 0 ∧ logClass q h₀ h₁ z = x := by
  obtain ⟨w,rfl⟩ := (covering (periods q h₀ h₁)).surjective x
  exact ⟨_, Complex.exp_ne_zero w, logClass_exp q h₀ h₁ w⟩

/-- Equality on the elliptic curve is exactly the action of a power of q.
The imaginary periods account for all choices of logarithm. -/
theorem logClass_eq_iff {z t : ℂ} (hz : z ≠ 0) (ht : t ≠ 0) :
    logClass q h₀ h₁ z = logClass q h₀ h₁ t ↔
      ∃ m : ℤ, t = (q : ℂ) ^ m * z := by
  change QuotientAddGroup.mk (Complex.log z) =
    (QuotientAddGroup.mk (Complex.log t) : Base (periods q h₀ h₁)) ↔ _
  rw [QuotientAddGroup.eq]
  change -Complex.log z + Complex.log t ∈ (periods q h₀ h₁).lattice ↔ _
  rw [PeriodPair.mem_lattice, ← sub_eq_neg_add]
  have he (m : ℤ) :
      Complex.exp ((m : ℂ) * (Real.log q : ℂ)) = (q : ℂ) ^ m := by
    rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log h₀]
  constructor
  · rintro ⟨m,n,h⟩
    change m * (Real.log q : ℂ) + n * (2 * Real.pi * I) =
      Complex.log t - Complex.log z at h
    have ht' := sub_eq_iff_eq_add.mp h.symm
    refine ⟨m, ?_⟩
    calc
      t = Complex.exp (Complex.log t) := (Complex.exp_log ht).symm
      _ = _ := by rw [ht', Complex.exp_add, Complex.exp_add, he,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hz]
  · rintro ⟨m,hm⟩
    have e : Complex.exp (Complex.log t) =
        Complex.exp (m * (Real.log q : ℂ) + Complex.log z) := by
      rw [Complex.exp_log ht, Complex.exp_add, he, Complex.exp_log hz, hm]
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    exact ⟨m,n,by rw [hn]; change (m : ℂ) * (Real.log q : ℂ) + n * (2 * Real.pi * I) = _; abel⟩

private theorem projection_smooth : ContMDiff J J ∞ (projection L) := by
  intro w
  let x := projection L w
  let a := ((covering L).surjective x).choose
  let c := atlasChart L a
  have hx : projection L w ∈ c.source := mem_chart_source ℂ x
  obtain ⟨t,ht⟩ := translation L a w hx
  have hd : ContDiffAt ℂ ∞ (fun y => c (projection L y)) w :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ht
  rw [contMDiffAt_iff]
  exact ⟨(covering L).continuous.continuousAt, hd.contDiffWithinAt⟩

theorem logClass_smooth (z : ℂ) (hz : z ≠ 0) :
    ContMDiffAt J J ∞ (logClass q h₀ h₁) z := by
  let w := Complex.log z
  have hzw : Complex.exp w = z := Complex.exp_log hz
  have hb : AnalyticAt ℂ (branch w) z := by
    unfold branch
    exact analyticAt_const.add (analyticAt_id.div_const.clog (by simp [hzw, hz]))
  have hc : ContMDiffAt J J ∞ (branch w) z :=
    contMDiffAt_iff_contDiffAt.mpr hb.contDiffAt
  apply ((projection_smooth (periods q h₀ h₁) _).comp z hc).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with t ht
  rw [Function.comp_apply, ← logClass_exp q h₀ h₁, branch, Complex.exp_add,
    Complex.exp_log (div_ne_zero ht (Complex.exp_ne_zero w)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero w)]

/-- The map on the punctured plane is the pullback of a nonconstant
holomorphic map on the compact elliptic quotient. -/
theorem spherePunctured_factor :
    spherePunctured q h₀ h₁ = onCurve (periods q h₀ h₁) ∘ logClass q h₀ h₁ := rfl

end Multiplicative

end NonlinearBKNMorphism.GraphDegree.Elliptic

