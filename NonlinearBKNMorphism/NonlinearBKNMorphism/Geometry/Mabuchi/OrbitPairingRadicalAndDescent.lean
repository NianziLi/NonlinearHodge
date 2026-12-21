import NonlinearBKNMorphism.Geometry.Mabuchi.HamiltonianOrbitTangents
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Li–Sheng, arXiv 2602.13838v3, proof of Proposition 5.27.
Both the identity pairing and the quotient tensor use the
volume-normalized Mabuchi pairing of the paper at line 2155.
The radical is the kernel of the curried real bilinear map.
The quotient tensor pairs the normalized differentials of j.
The last theorem is the metric and stabilizer step of the proof. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace Orbit

open LieChart

section Pairing

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [T2Space Y]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Integral of a product of continuous potentials. -/
private def productIntegral (μ : Measure Y) [IsFiniteMeasure μ] (T : V →ₗ[ℝ] (Y → ℝ))
    (ht : ∀ v, Continuous (T v)) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => ∫ y, T u y * T v y ∂μ
      map_add' := by
        intro v w
        have hv := integrable_continuous (μ := μ) ((ht u).mul (ht v))
        have hw := integrable_continuous (μ := μ) ((ht u).mul (ht w))
        simp only [map_add,Pi.add_apply,mul_add]
        exact integral_add hv hw
      map_smul' := by
        intro r v
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change (∫ y, T (u+v) y * T w y ∂μ) =
      (∫ y, T u y * T w y ∂μ) + ∫ y, T v y * T w y ∂μ
    simp only [map_add,Pi.add_apply,add_mul]
    exact integral_add (integrable_continuous ((ht u).mul (ht w)))
      (integrable_continuous ((ht v).mul (ht w)))
  map_smul' := by
    intro r u
    apply LinearMap.ext
    intro v
    change (∫ y, T (r • u) y * T v y ∂μ) = r * ∫ y, T u y * T v y ∂μ
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact integral_const_mul _ _

/-- The Mabuchi pairing pulled back along a linear map of potentials.
The real Kähler density is ω^n/n!. Its total mass contains the same
factor, so the quotient is exactly (1/V) times the integral against ω^n. -/
def integralPairing (μ : Measure Y) [IsFiniteMeasure μ] (T : V →ₗ[ℝ] (Y → ℝ))
    (ht : ∀ v, Continuous (T v)) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (μ.real univ)⁻¹ • productIntegral μ T ht

open scoped ContDiff in
private lemma smooth_bilinear {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {U V : D → E} {x : D}
    (hu : ContDiffAt ℝ ∞ U x) (hv : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun y => B (U y) (V y)) x := by
  let C : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun u => LinearMap.toContinuousLinearMap (B u)
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        exact DFunLike.congr_fun (map_add B u v) w
      map_smul' := by
        intro r u
        apply ContinuousLinearMap.ext
        intro w
        exact DFunLike.congr_fun (map_smul B r u) w }
  exact ((LinearMap.toContinuousLinearMap C).contDiff.contDiffAt.comp x hu).clm_apply hv

end Pairing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]
variable {ω η : Forms n Y}

private lemma totalMass_pos (h : Kahler ω) (y : Y) : 0 < (volumeOf ω).real univ := by
  letI := volume_finite h
  exact ENNReal.toReal_pos (ne_of_gt (volume_positive h isOpen_univ ⟨y,Set.mem_univ y⟩))
    (measure_ne_top _ _)

/- Li–Sheng, line 2145. The compact connected hypothesis ensures that
normalized potentials are intrinsic. We prove the maximum principle
needed here directly on complex lines in the given parametrizations. -/

private lemma minimum_jet {f p : ℝ → ℝ} {q : ℝ}
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (p t) t)
    (hp : HasDerivAt p q 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t) :
    p 0 = 0 ∧ 0 ≤ q := by
  have hmin : IsLocalMin f 0 := hm
  have h0 : p 0 = 0 := hmin.hasDerivAt_eq_zero hf.self_of_nhds
  refine ⟨h0,le_of_not_gt ?_⟩
  intro hq
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope p 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hp) (Iio_mem_nhds hq)
  have hn : {t : ℝ | HasDerivAt f (p t) t ∧ f 0 ≤ f t ∧ (0 < t → p t < 0)} ∈
      𝓝 (0 : ℝ) := by
    filter_upwards [hf,hm,eventually_nhdsWithin_iff.mp hs] with t ht hmt hst
    refine ⟨ht,hmt,?_⟩
    intro ht0
    have hlt : slope p 0 t < 0 := hst (ne_of_gt ht0)
    simp only [slope_def_field,h0,sub_zero] at hlt
    exact lt_of_not_ge (fun h => not_lt_of_ge (div_nonneg h ht0.le) hlt)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  have aux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r/2)) :
      HasDerivAt f (p t) t ∧ f 0 ≤ f t ∧ (0 < t → p t < 0) := by
    exact hb (show t ∈ Metric.ball (0 : ℝ) r by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hr))
  have hd : StrictAntiOn f (Icc (0 : ℝ) (r/2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro t ht
      exact (aux t ht).1.continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      have h := aux t ⟨ht.1.le,ht.2.le⟩
      rw [h.1.deriv]
      exact h.2.2 ht.1
  have ht : r/2 ∈ Icc (0 : ℝ) (r/2) := ⟨(half_pos hr).le,le_rfl⟩
  exact not_lt_of_ge (aux _ ht).2.1
    (hd ⟨le_rfl,(half_pos hr).le⟩ ht (half_pos hr))

private lemma weighted_minimum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {p : V → V →L[ℝ] ℝ} {H : V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (p y) y) (hp : HasFDerivAt p H x)
    (v : V) (b : ℝ)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f x ≤ f (x+t • v) * (1+b*t+t*t)) :
    p x v + f x * b = 0 ∧
    0 ≤ H v v + p x v * b + (p x v * b + f x * 2) := by
  let c : ℝ → V := fun t => x+t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    simpa [c] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : c 0 = x := by simp only [c,zero_smul,add_zero]
  have ht : Tendsto c (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,h0] using (hc 0).continuousAt
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (f ∘ c) (p (c t) v) t := by
    filter_upwards [ht.eventually hf] with t h
    exact h.comp_hasDerivAt t (hc t)
  have h₂ : HasDerivAt (fun t => p (c t) v) (H v v) 0 := by
    have he : HasFDerivAt p H (c 0) := by rw [h0]; exact hp
    have hd : HasDerivAt (p ∘ c) (H v) 0 := he.comp_hasDerivAt 0 (hc 0)
    have hv := hasDerivAt_const (0 : ℝ) v
    first
    | simpa only [Function.comp_apply,map_zero,zero_add,add_zero] using hd.clm_apply hv
    | simpa [Function.comp_def] using (hd.hasFDerivAt.clm_apply hv.hasFDerivAt).hasDerivAt
  let q : ℝ → ℝ := fun t => 1+b*t+t*t
  let dq : ℝ → ℝ := fun t => b+(t+t)
  have hq (t : ℝ) : HasDerivAt q (dq t) t := by
    have hd := hasDerivAt_id' t
    have h := ((hd.const_mul b).const_add 1).add (hd.mul hd)
    simp only [mul_one,one_mul] at h
    exact h
  have hdq : HasDerivAt dq 2 0 := by
    have hd := hasDerivAt_id' (0 : ℝ)
    have hh := (hd.add hd).const_add b
    rw [show (1 : ℝ) + 1 = 2 by ring] at hh
    exact hh
  let J := fun t => (f ∘ c) t * q t
  let dJ := fun t => p (c t) v * q t + (f ∘ c) t * dq t
  have hJ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt J (dJ t) t := by
    filter_upwards [h₁] with t h
    exact h.mul (hq t)
  have hdJ : HasDerivAt dJ
      (H v v * q 0 + p (c 0) v * dq 0 +
        (p (c 0) v * dq 0 + (f ∘ c) 0 * 2)) 0 :=
    (h₂.mul (hq 0)).add (h₁.self_of_nhds.mul hdq)
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), J 0 ≤ J t := by
    simpa only [J,Function.comp_apply,c,q,mul_zero,zero_mul,add_zero,mul_one,zero_smul]
      using hm
  simpa only [dJ,Function.comp_apply,h0,q,dq,mul_zero,zero_mul,add_zero,mul_one]
    using minimum_jet hJ hdJ hmin

/-- If the centre of the disc has a larger value than a global minimum
at 1, a positive perturbation times the squared radius attains its
minimum in the interior of a compact annulus. -/
private lemma annulus_min {g : ℂ → ℝ}
    (hc : ContinuousOn g (Metric.closedBall 0 2))
    (hbase : ∀ z, g 1 ≤ g z) (hlt : g 1 < g 0) :
    ∃ (a : ℂ) (ε : ℝ), 0 < ‖a‖ ∧ ‖a‖ < 2 ∧ 0 < ε ∧
      ∀ᶠ z in 𝓝 a, (g a - g 1 + ε) * ‖a‖^2 ≤ (g z - g 1 + ε) * ‖z‖^2 := by
  let δ := (g 0 - g 1) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  have hn : {z : ℂ | δ < g z - g 1} ∈ 𝓝 0 := by
    have h : ContinuousAt (fun z : ℂ => g z - g 1) 0 :=
      (hc.continuousAt (Metric.closedBall_mem_nhds _ zero_lt_two)).sub continuousAt_const
    exact h (Ioi_mem_nhds (half_lt_self (sub_pos.mpr hlt)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  let s := min (r/2) 1
  have hs : 0 < s := lt_min (half_pos hr) zero_lt_one
  have hsr : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  let ε := δ * s^2
  have he : 0 < ε := mul_pos hδ (pow_pos hs 2)
  let D := Metric.closedBall (0 : ℂ) 2 ∩ {z : ℂ | s ≤ ‖z‖}
  have hD : IsCompact D :=
    (isCompact_closedBall (0 : ℂ) 2).inter_right (isClosed_le continuous_const continuous_norm)
  have h1 : (1 : ℂ) ∈ D := by
    constructor
    · rw [Metric.mem_closedBall,dist_zero_right,norm_one]
      exact one_le_two
    · change s ≤ ‖(1 : ℂ)‖
      rw [norm_one]
      exact min_le_right _ _
  let F := fun z : ℂ => (g z - g 1 + ε) * ‖z‖^2
  have hpow : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  have hg : ContinuousOn g D := hc.mono inter_subset_left
  have hF : ContinuousOn F D :=
    ((hg.sub continuousOn_const).add continuousOn_const).mul hpow.continuousOn
  obtain ⟨a,ha,hm⟩ := hD.exists_isMinOn ⟨1,h1⟩ hF
  have ha1 : (g a - g 1 + ε) * ‖a‖^2 ≤ ε := by
    have hmin : F a ≤ F 1 := hm h1
    simpa only [F,sub_self,zero_add,norm_one,one_pow,mul_one] using hmin
  have hlow : s < ‖a‖ := by
    refine lt_of_le_of_ne ha.2 ?_
    intro heq
    have hsmall : δ < g a - g 1 :=
      hb (show a ∈ Metric.ball (0 : ℂ) r by
        rw [Metric.mem_ball,dist_zero_right,← heq]
        exact hsr)
    rw [← heq] at ha1
    exact not_lt_of_ge ha1
      (mul_lt_mul_of_pos_right (hsmall.trans (lt_add_of_pos_right _ he)) (pow_pos hs 2))
  have hhi : ‖a‖ < 2 := by
    have ha2 : ‖a‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using ha.1
    refine lt_of_le_of_ne ha2 ?_
    intro heq
    rw [heq] at ha1
    linarith only [ha1,hbase a,he]
  have hnorm : ContinuousAt (fun z : ℂ => ‖z‖) a := continuous_norm.continuousAt
  refine ⟨a,ε,hs.trans hlow,hhi,he,?_⟩
  filter_upwards [hnorm (Iio_mem_nhds hhi),hnorm (Ioi_mem_nhds hlow)] with z hz hz'
  have hz2 : ‖z‖ < 2 := hz
  have hs' : s < ‖z‖ := hz'
  exact hm (show z ∈ D from
    ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz2.le),hs'.le⟩)

/-- The radial and imaginary directions at the annular minimum give
incompatible second derivative inequalities when the complex trace
of the real Hessian vanishes. -/
private lemma local_min_pluriharmonic {S : Set (Coord n)} (hs : IsOpen S)
    (f : Coord n → ℝ) (D : Coord n → Coord n →L[ℝ] ℝ)
    (H : Coord n → Coord n →L[ℝ] Coord n →L[ℝ] ℝ)
    (hD : ∀ x ∈ S, HasFDerivAt f (D x) x)
    (hH : ∀ x ∈ S, HasFDerivAt D (H x) x)
    (htr : ∀ x ∈ S, ∀ e : Coord n, H x e e + H x (Complex.I • e) (Complex.I • e) = 0)
    {x : Coord n} (hx : x ∈ S) (hm : ∀ z, f x ≤ f z) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/4 by linarith)] with y hy
  by_contra hne
  let d := x-y
  let L := fun z : ℂ => y + z • d
  have h0 : L 0 = y := by simp only [L,zero_smul,add_zero]
  have h1 : L 1 = x := by
    simp only [L,d,one_smul]
    abel
  have hmem (z : ℂ) (hz : ‖z‖ ≤ 2) : L z ∈ S := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm] at hy ⊢
    rw [show L z - x = (y-x) + z • d by dsimp only [L]; abel]
    calc
      _ ≤ ‖y-x‖ + ‖z • d‖ := norm_add_le _ _
      _ ≤ ‖y-x‖ + 2 * ‖y-x‖ := by
        rw [norm_smul,show ‖d‖ = ‖y-x‖ from norm_sub_rev x y]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      _ < r := by linarith only [hy,hr]
  have hl : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hc : ContinuousOn (f ∘ L) (Metric.closedBall (0 : ℂ) 2) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((hD (L z) (hmem z hz)).continuousAt.comp hl.continuousAt).continuousWithinAt
  have hbase (z : ℂ) : (f ∘ L) 1 ≤ (f ∘ L) z := by
    simp only [Function.comp_apply,h1]
    exact hm _
  have hlt : (f ∘ L) 1 < (f ∘ L) 0 := by
    simp only [Function.comp_apply,h1,h0]
    exact lt_of_le_of_ne (hm y) (Ne.symm hne)
  obtain ⟨a,ε,ha,h2,he,hmin⟩ := annulus_min hc hbase hlt
  let g := fun z => f z - f (L 1) + ε
  have hpos : 0 < g (L a) := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hbase a)) he
  have ha' := hmem a h2.le
  have hd : ∀ᶠ z in 𝓝 (L a), HasFDerivAt g (D z) z := by
    filter_upwards [hs.mem_nhds ha'] with z hz
    exact ((hD z hz).sub_const (f (L 1))).add_const ε
  have test (b : ℝ) (ζ : ℂ)
      (hζ : ∀ t : ℝ, ‖a+t • ζ‖^2 = (1+b*t+t*t) * ‖a‖^2) :
      D (L a) (ζ • d) + g (L a) * b = 0 ∧
      0 ≤ H (L a) (ζ • d) (ζ • d) + D (L a) (ζ • d) * b +
        (D (L a) (ζ • d) * b + g (L a) * 2) := by
    refine weighted_minimum hd (hH _ ha') (ζ • d) b ?_
    have ht : Tendsto (fun t : ℝ => a+t • ζ) (𝓝 0) (𝓝 a) := by
      simpa only [ContinuousAt,zero_smul,add_zero] using
        (show ContinuousAt (fun t : ℝ => a+t • ζ) 0 from
          continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    filter_upwards [ht.eventually hmin] with t ht'
    have hL : L (a+t • ζ) = L a+t • (ζ • d) := by
      dsimp only [L]
      rw [add_smul,smul_assoc,add_assoc]
    change g (L a) * ‖a‖^2 ≤ g (L (a+t • ζ)) * ‖a+t • ζ‖^2 at ht'
    rw [hL,hζ t,← mul_assoc (g (L a+t • (ζ • d))) (1+b*t+t*t) (‖a‖^2)] at ht'
    exact le_of_mul_le_mul_right ht' (pow_pos ha 2)
  have hrad := test 2 a (by
    intro t
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp <;> ring)
  have hcirc := test 0 (Complex.I*a) (by
    intro t
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im] <;> ring)
  simp only [mul_smul] at hcirc
  linarith only [hrad.1,hrad.2,hcirc.2,htr _ ha' (a • d),hpos]

/-- On a compact connected Y, equality of the ddc coefficients on the
chart domains determines a smooth potential of zero volume mean.
Compactness supplies a minimum of the difference. Its minimum set is
open by the complex-line argument, and connectedness makes it all of Y.
The normalization then removes the remaining constant. -/
lemma normalizedPotential_unique [ConnectedSpace Y] (h : Kahler ω) (u v : Y → ℝ)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (hu0 : (∫ y, u y ∂volumeOf ω) = 0) (hv0 : (∫ y, v y ∂volumeOf ω) = 0)
    (he : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ a b : Coord n,
      ddc u c z a b = ddc v c z a b) : u = v := by
  let w := fun y => u y - v y
  have hw : Continuous w := hu.1.sub hv.1
  obtain ⟨y₀,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw.continuousOn
  let S := {y | w y = w y₀}
  have hclosed : IsClosed S := isClosed_eq hw continuous_const
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    obtain ⟨c,q,hq,hqy⟩ := covered (n := n) y
    let x := realFrame n q
    have hx : x ∈ c.dom := hq
    have hxy : c.param x = y := hqy
    let D := fun z => fderiv ℝ (u ∘ c.param) z - fderiv ℝ (v ∘ c.param) z
    let H := fun z => fderiv ℝ (fderiv ℝ (u ∘ c.param)) z -
      fderiv ℝ (fderiv ℝ (v ∘ c.param)) z
    have hD (z : Coord n) (hz : z ∈ c.dom) :
        HasFDerivAt (w ∘ c.param) (D z) z := by
      have hn := c.openDom.mem_nhds hz
      exact (((hu.2 c).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.sub
        (((hv.2 c).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have hH (z : Coord n) (hz : z ∈ c.dom) : HasFDerivAt D (H z) z := by
      have hn := c.openDom.mem_nhds hz
      have h₁ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (u ∘ c.param)) z :=
        ((hu.2 c).contDiffAt hn).fderiv_right (by simp)
      have h₂ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (v ∘ c.param)) z :=
        ((hv.2 c).contDiffAt hn).fderiv_right (by simp)
      exact (h₁.differentiableAt (by simp)).hasFDerivAt.sub
        (h₂.differentiableAt (by simp)).hasFDerivAt
    have htr (z : Coord n) (hz : z ∈ c.dom) (e : Coord n) :
        H z e e + H z (Complex.I • e) (Complex.I • e) = 0 := by
      have ht := he c z hz e (Complex.I • e)
      simp only [ddc,← mul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at ht
      simp only [H,ContinuousLinearMap.sub_apply]
      linarith only [ht]
    have h0 : w (c.param x) = w y₀ := by rw [hxy]; exact hy
    have hmin (z : Coord n) : (w ∘ c.param) x ≤ (w ∘ c.param) z := by
      simp only [Function.comp_apply,h0]
      exact hm (Set.mem_univ _)
    have hn := local_min_pluriharmonic c.openDom (w ∘ c.param) D H hD hH htr hx hmin
    have hyc : y ∈ c.param '' c.dom := ⟨x,hx,hxy⟩
    have ht : Tendsto (recover c) (𝓝 y) (𝓝 x) := by
      rw [← hxy]
      have hr := recover_spec c x hx
      simpa only [ContinuousAt,hr.1] using hr.2.continuousAt
    filter_upwards [c.openImage.mem_nhds hyc,ht.eventually hn] with y' hy' ht'
    change w y' = w y₀
    simpa only [Function.comp_apply,(recover_image c hy').2.1,h0] using ht'
  have hcl : IsClopen S := by constructor <;> assumption
  have hfull : S = univ := by
    have hne : S.Nonempty := ⟨y₀,rfl⟩
    first
    | exact hcl.eq_univ hne
    | exact (isClopen_iff.mp hcl).resolve_left hne.ne_empty
  have hew : w = fun _ => w y₀ := by
    funext y
    exact (show y ∈ S by rw [hfull]; exact Set.mem_univ y)
  letI := volume_finite h
  have hi : (∫ y, w y ∂volumeOf ω) = 0 := by
    dsimp only [w]
    rw [integral_sub (integrable_continuous hu.1) (integrable_continuous hv.1),
      hu0,hv0,sub_zero]
  rw [hew,integral_const,smul_eq_mul] at hi
  have hz := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (totalMass_pos h y₀))
  funext y
  exact sub_eq_zero.mp ((congrFun hew y).trans hz)

private lemma totalMass_pull (f : Bihol n Y) (ω : Forms n Y) :
    (volumeOf (pull f ω)).real univ = (volumeOf ω).real univ := by
  have he : Measure.map f.e (volumeOf (pull f ω)) univ = volumeOf ω univ := by
    rw [volume_map]
  rw [Measure.map_apply f.e.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] at he
  exact congrArg ENNReal.toReal he

lemma zero_of_integral_square (h : Kahler ω) {u : Y → ℝ} (hu : Continuous u)
    (hz : (∫ y, u y * u y ∂volumeOf ω) = 0) : u = 0 := by
  letI := volume_finite h
  have hi := integrable_continuous (μ := volumeOf ω) (hu.mul hu)
  have hae : (fun y => u y * u y) =ᵐ[volumeOf ω] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (u y)) hi).mp hz
  have hnull : volumeOf ω {y | u y * u y ≠ 0} = 0 := ae_iff.mp hae
  funext y
  change u y = 0
  by_contra hy
  let S := {z | 0 < u z * u z}
  have ho : IsOpen S := isOpen_lt continuous_const (hu.mul hu)
  have hm : y ∈ S := by
    change 0 < u y * u y
    simpa only [pow_two] using sq_pos_of_ne_zero hy
  have h0 : volumeOf ω S = 0 := measure_mono_null (fun _ hx => ne_of_gt hx) hnull
  exact (ne_of_gt (volume_positive h ho ⟨y,hm⟩)) h0

namespace MomentMap

variable {A : HolAction P n Y} (M : MomentMap A ω)
    (R : P.RealForm (A.stabilizer ω))

/-- The identity pairing B on the real Lie algebra. -/
def B (h : Kahler ω) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  letI := volume_finite h
  integralPairing (volumeOf ω) (M.tangent R h) (fun X => (M.tangent_smooth R h X).1)

lemma B_apply (h : Kahler ω) (X Z : E) : M.B R h X Z =
    ((volumeOf ω).real univ)⁻¹ *
      (∫ y, M.tangent R h X y * M.tangent R h Z y ∂volumeOf ω) := rfl

/-- The pullback tensor j* g_L² on the coset space. -/
def metric (h : H0 η ω) (q : G ⧸ A.stabilizer ω) :
    P.lie (A.stabilizer ω) →ₗ[ℝ] P.lie (A.stabilizer ω) →ₗ[ℝ] ℝ :=
  letI := volume_finite (A.j h q).property.2.1
  integralPairing (volumeOf (A.j h q).val) (M.dj R h.2.1 q)
    (fun v => (M.dj_smooth R h.2.1 q v).1)

lemma metric_apply (h : H0 η ω) (q : G ⧸ A.stabilizer ω)
    (v w : P.lie (A.stabilizer ω)) : M.metric R h q v w =
    ((volumeOf (A.j h q).val).real univ)⁻¹ *
      (∫ y, M.dj R h.2.1 q v y * M.dj R h.2.1 q w y ∂volumeOf (A.j h q).val) := rfl

lemma metric_symmetric (h : H0 η ω) (q : G ⧸ A.stabilizer ω)
    (v w : P.lie (A.stabilizer ω)) : M.metric R h q v w = M.metric R h q w v := by
  rw [M.metric_apply,M.metric_apply]
  apply congrArg (fun s : ℝ => ((volumeOf (A.j h q).val).real univ)⁻¹ * s)
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => mul_comm _ _)

lemma diagonal_zero [FiniteDimensional ℝ E] (h : Kahler ω) (X : E) :
    M.B R h X X = 0 ↔ X ∈ P.lie (A.stabilizer ω) := by
  constructor
  · intro hx
    rw [M.B_apply] at hx
    have hz : M.tangent R h X = 0 := by
      funext y
      have hzero := (mul_eq_zero.mp hx).resolve_left
        (ne_of_gt (inv_pos.mpr (totalMass_pos h y)))
      exact congrFun (zero_of_integral_square h (M.tangent_smooth R h X).1 hzero) y
    rw [← A.kernel h]
    change A.dF ω X = 0
    funext c z u v
    by_cases hc : z ∈ c.dom
    · rw [M.dF_ddc R h X c z hc u v,hz]
      simp [ddc,Function.comp_def]
    · exact A.dF_off h X c z hc u v
  · intro hx
    rw [M.B_apply,M.tangent_zero R h hx]
    simp

lemma radical [FiniteDimensional ℝ E] (h : Kahler ω) :
    LinearMap.ker (M.B R h) = LinearMap.ker (A.dF ω) := by
  rw [A.kernel h]
  ext X
  change M.B R h X = 0 ↔ X ∈ P.lie (A.stabilizer ω)
  constructor
  · intro hx
    exact (M.diagonal_zero R h X).mp (DFunLike.congr_fun hx X)
  · intro hx
    apply LinearMap.ext
    intro Z
    rw [M.B_apply,M.tangent_zero R h hx]
    simp

lemma translated (h : H0 η ω) (a : G) (U V : E) :
    M.metric R h (project (A.stabilizer ω) a) (dProject R a U) (dProject R a V) =
      M.B R h.2.1 U V := by
  rw [M.metric_apply,A.j_project,M.dj_project,M.dj_project,M.B_apply]
  have hmove := integral_move (A.back a) ω
    (u := fun y => M.tangent R h.2.1 U y * M.tangent R h.2.1 V y)
    ((M.tangent_smooth R h.2.1 U).1.mul (M.tangent_smooth R h.2.1 V).1)
  simp only [HolAction.orbit,Function.comp_apply,totalMass_pull]
  exact congrArg (fun s : ℝ => ((volumeOf ω).real univ)⁻¹ * s) hmove

lemma translated_identity (h : H0 η ω) (a : G) (U V : E) :
    M.metric R h (project (A.stabilizer ω) a)
      (dLeft R a (project (A.stabilizer ω) 1) (dProject R 1 U))
      (dLeft R a (project (A.stabilizer ω) 1) (dProject R 1 V)) = M.B R h.2.1 U V := by
  rw [dLeft_project,dLeft_project,mul_one]
  exact M.translated R h a U V

lemma metric_positive [FiniteDimensional ℝ E] (h : H0 η ω)
    (q : G ⧸ A.stabilizer ω) (v : P.lie (A.stabilizer ω)) (hv : v ≠ 0) :
    0 < M.metric R h q v v := by
  obtain ⟨a,rfl⟩ : ∃ a : G, project (A.stabilizer ω) a = q := ⟨rep q,project_rep q⟩
  obtain ⟨X,rfl⟩ := dProject_surjective R a v
  rw [M.translated]
  have hn : M.B R h.2.1 X X ≠ 0 := fun hz =>
    hv ((dProject_zero R a X).mpr ((M.diagonal_zero R h.2.1 X).mp hz))
  refine lt_of_le_of_ne ?_ (Ne.symm hn)
  rw [M.B_apply]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg (fun _ => mul_self_nonneg _))

lemma metric_invariant (h : H0 η ω) (b : G) (q : G ⧸ A.stabilizer ω)
    (v w : P.lie (A.stabilizer ω)) :
    M.metric R h (left b q) (dLeft R b q v) (dLeft R b q w) = M.metric R h q v w := by
  obtain ⟨a,rfl⟩ : ∃ a : G, project (A.stabilizer ω) a = q := ⟨rep q,project_rep q⟩
  obtain ⟨U,rfl⟩ := dProject_surjective R a v
  obtain ⟨V,rfl⟩ := dProject_surjective R a w
  rw [left_project,dLeft_project,dLeft_project,M.translated,M.translated]

lemma metric_smooth [FiniteDimensional ℝ E] (h : H0 η ω) :
    SmoothTensor R (M.metric R h) := by
  intro d x s U V _ hu hv
  simp only [M.translated]
  exact smooth_bilinear (M.B R h.2.1) hu hv

end MomentMap
end Orbit

open Orbit Orbit.LieChart

/-- The stabilizer kernel and translated quotient metric in the proof
of Li–Sheng, Proposition 5.27. The real Lie algebra is expressed in the
centred chart, and Lie(K) consists of subgroup velocities. The real
form condition gives its imaginary complement. The compact connected hypothesis of line 2145 makes the normalized
potential of a form velocity unique. The velocity and normalization
conclusions therefore identify both intrinsic differentials used in
the integral formulas for B and m. The kernel proof uses the locally
constructed group integral curves. The exponential characterization
also holds for every global presentation of the group exponential. -/
theorem orbitPairingRadicalAndDescent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]
    (P : LieChart G E) (A : HolAction P n Y)
    {η : Forms n Y} (ωY : MabuchiSpace η)
    (R : P.RealForm (A.stabilizer ωY.val)) (M : MomentMap A ωY.val) :
    let ω := ωY.val
    let K := A.stabilizer ω
    let k := P.lie K
    let h := ωY.property
    let B := M.B R h.2.1
    let m := M.metric R h
    LinearMap.ker B = LinearMap.ker (A.dF ω) ∧
    LinearMap.ker (A.dF ω) = k ∧
    (∀ (L : P.Exponential) (X : E), A.dF ω X = 0 ↔ ∀ t : ℝ, L.exp (t • X) ∈ K) ∧
    (∀ (γ : ℝ → Forms n Y) (u v : Y → ℝ), H0 η (γ 0) →
      SmoothPotential (n := n) u → SmoothPotential (n := n) v →
      (∫ y, u y ∂volumeOf (γ 0)) = 0 → (∫ y, v y ∂volumeOf (γ 0)) = 0 →
      Velocity γ (ddc u) → Velocity γ (ddc v) → u = v) ∧
    (∀ X : E, SmoothPotential (n := n) (M.tangent R h.2.1 X) ∧
      (∫ y, M.tangent R h.2.1 X y ∂volumeOf ω) = 0 ∧
      ∀ c : ℝ → G, P.Curve c X →
        Velocity (fun t => A.orbit ω (c t)) (ddc (M.tangent R h.2.1 X))) ∧
    (∀ a : G, (A.j h (project K a)).val = A.orbit ω a) ∧
    A.SmoothDescent h ∧
    (∀ a : G, Function.Surjective (dProject R a) ∧ LinearMap.ker (dProject R a) = k) ∧
    (∀ (q : G ⧸ K) (v : k), SmoothPotential (n := n) (M.dj R h.2.1 q v) ∧
      (∫ y, M.dj R h.2.1 q v y ∂volumeOf (A.j h q).val) = 0) ∧
    (∀ (p : ℝ → G ⧸ K) (v : k), QuotientVelocity R p v →
      Velocity (fun t => (A.j h (p t)).val) (ddc (M.dj R h.2.1 (p 0) v))) ∧
    (∀ (a : G) (U : E) (c : ℝ → G), P.Curve c U →
      QuotientVelocity R (fun t => left a (project K (c t)))
        (dLeft R a (project K 1) (dProject R 1 U))) ∧
    (∀ (a : G) (U V : E), m (project K a)
      (dLeft R a (project K 1) (dProject R 1 U))
      (dLeft R a (project K 1) (dProject R 1 V)) = B U V) ∧
    SmoothTensor R m ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w = m q w v) ∧
    (∀ (q : G ⧸ K) (v : k), v ≠ 0 → 0 < m q v v) ∧
    (∀ (b : G) (q : G ⧸ K) (v w : k),
      m (left b q) (dLeft R b q v) (dLeft R b q w) = m q v w) := by
  dsimp only
  refine ⟨M.radical R ωY.property.2.1,A.kernel ωY.property.2.1,
    A.exp_iff ωY.property.2.1,?_,?_,A.j_project ωY.property,A.smooth_descent ωY.property,
    ?_,?_,?_,?_,M.translated_identity R ωY.property,M.metric_smooth R ωY.property,
    M.metric_symmetric R ωY.property,M.metric_positive R ωY.property,
    M.metric_invariant R ωY.property⟩
  · intro γ u v hγ hu hv hu0 hv0 h₁ h₂
    apply normalizedPotential_unique hγ.2.1 u v hu hv hu0 hv0
    intro c z hz a b
    exact (h₁ c z hz a b).unique (h₂ c z hz a b)
  · intro X
    exact ⟨M.tangent_smooth R ωY.property.2.1 X,
      M.tangent_normalized R ωY.property.2.1 X,
      fun _ hc => M.orbit_velocity R ωY.property.2.1 hc⟩
  · intro a
    refine ⟨dProject_surjective R a,?_⟩
    ext X
    exact dProject_zero R a X
  · intro q v
    exact ⟨M.dj_smooth R ωY.property.2.1 q v,M.dj_normalized R ωY.property q v⟩
  · intro p v hp
    exact M.quotient_differential R ωY.property hp
  · intro a U c hc
    have hp : QuotientVelocity R (fun t => project (A.stabilizer ωY.val) (c t))
        (dProject R 1 U) :=
      ⟨1,c,U,by simpa only [inv_one,one_mul] using hc,EventuallyEq.rfl,rfl⟩
    simpa only [hc.start] using velocity_left hp a

end ComplexFiberBundle.Geometry.Mabuchi
end
