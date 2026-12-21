import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothGeodesicSpray
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Squared-distance argument for Theorem 5.16, source line 1986.
The metric derivative of a field along a curve gives the energy
identity used for radial geodesics and their variations. -/
lemma hasDerivAt_metricSquare
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {x V : ℝ → E} {t : ℝ} {u w : E}
    (hs : ∀ a b : E, G (x t) a b = G (x t) b a)
    (hG : DifferentiableAt ℝ G (x t))
    (hΓ : IsMetricChristoffelAt G Γ (x t))
    (hx : HasDerivAt x u t) (hV : HasDerivAt V w t) :
    HasDerivAt (fun s => G (x s) (V s) (V s))
      (2 * G (x t) (w + Γ (x t) u (V t)) (V t)) t := by
  have hd := hG.hasFDerivAt.comp t hx.hasFDerivAt
  have h := ((hd.clm_apply hV.hasFDerivAt).clm_apply
    hV.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s => G (x s) (V s) (V s))
    (G (x t) (V t) ((1 : ℝ) • w) +
      (G (x t) ((1 : ℝ) • w) (V t) +
        fderiv ℝ G (x t) ((1 : ℝ) • u) (V t) (V t))) t at h
  have hval : 2 * G (x t) (w + Γ (x t) u (V t)) (V t) =
      G (x t) (V t) w + (G (x t) w (V t) +
        fderiv ℝ G (x t) u (V t) (V t)) := by
    rw [map_add, add_apply, hΓ u (V t) (V t), hs (V t) w]
    ring
  rw [hval]
  simpa only [one_smul] using h

variable [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The squared speed of an affinely parametrized metric geodesic
has zero derivative in every chart containing the point. This also
covers stationary geodesics and zero-dimensional model spaces. -/
theorem geodesicSpeedSq_hasDerivAt
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    {J : Set ℝ} (hJ : IsOpen J) {c : ℝ → M}
    (hc : IsMetricGeodesicOn g c J) {t : ℝ} (ht : t ∈ J)
    (a : M) (ha : c t ∈ (chartAt E a).source) :
    let x := chartAt E a ∘ c
    HasDerivAt (fun s => metricInChart g a (x s) (deriv x s) (deriv x s)) 0 t := by
  let x := chartAt E a ∘ c
  let G := metricInChart g a
  let Γ := metricChristoffel G
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2
      (extChartAt 𝓘(ℝ, E) a) (c t) := by
    have hOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (extChartAt 𝓘(ℝ, E) a) (chartAt E a).source :=
      contMDiffOn_extChartAt
    have hmem : (chartAt E a).source ∈ 𝓝 (c t) :=
      (chartAt E a).open_source.mem_nhds ha
    exact (hOn.contMDiffAt hmem).of_le (by simp)
  have hd : ContDiffAt ℝ 2 x t :=
    contMDiffAt_iff_contDiffAt.mp
      (hchart.comp t (hc.1.contMDiffAt (hJ.mem_nhds ht)))
  have hx : HasDerivAt x (deriv x t) t :=
    (hd.differentiableAt (by norm_num)).hasDerivAt
  have hv : HasDerivAt (deriv x) (-(Γ (x t) (deriv x t) (deriv x t))) t :=
    hc.2 t ht a ha
  have hs : ∀ u v : E, G (x t) u v = G (x t) v u := by
    intro u v
    change metricInChart g a (chartAt E a (c t)) u v =
      metricInChart g a (chartAt E a (c t)) v u
    rw [metricInChart_apply g ha, metricInChart_apply g ha]
    exact hsymm _ _ _
  have hΓ : IsMetricChristoffelAt G Γ (x t) :=
    (smoothGeodesicSpray g hsymm hpos hg).1 a (c t) ha
  have hG : DifferentiableAt ℝ G (x t) :=
    (hg a (c t) ha).differentiableAt (by simp)
  have he := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := x)
    (V := deriv x) hs hG hΓ hx hv
  simpa only [neg_add_cancel, map_zero, zero_apply,
    mul_zero] using he

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric compatibility along a curve, obtained by polarizing the
squared-norm derivative. Here a and b are the covariant derivatives. -/
lemma hasDerivAt_metricPair
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {x V W : ℝ → E} {t : ℝ} {u a b : E}
    (hs : ∀ᶠ s in 𝓝 t, ∀ y z : E, G (x s) y z = G (x s) z y)
    (hG : DifferentiableAt ℝ G (x t))
    (hΓ : IsMetricChristoffelAt G Γ (x t))
    (hx : HasDerivAt x u t)
    (hV : HasDerivAt V (a - Γ (x t) u (V t)) t)
    (hW : HasDerivAt W (b - Γ (x t) u (W t)) t) :
    HasDerivAt (fun s => G (x s) (V s) (W s))
      (G (x t) a (W t) + G (x t) (V t) b) t := by
  have hs₀ := hs.self_of_nhds
  have hsum : HasDerivAt (fun s => V s + W s)
      (a + b - Γ (x t) u (V t + W t)) t := by
    rw [map_add, ← sub_add_sub_comm]
    exact hV.add hW
  have hp := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := x)
    (V := fun s => V s + W s) hs₀ hG hΓ hx hsum
  have hv := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := x)
    (V := V) hs₀ hG hΓ hx hV
  have hw := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := x)
    (V := W) hs₀ hG hΓ hx hW
  rw [sub_add_cancel] at hp hv hw
  have h := ((hp.sub hv).sub hw).const_mul (1 / 2 : ℝ)
  have heq : G (x t) a (W t) + G (x t) (V t) b =
      1 / 2 * (2 * G (x t) (a + b) (V t + W t) -
        2 * G (x t) a (V t) - 2 * G (x t) b (W t)) := by
    simp only [map_add, add_apply]
    rw [hs₀ (V t) b]
    ring
  rw [heq]
  apply h.congr_of_eventuallyEq
  filter_upwards [hs] with s hss
  change G (x s) (V s) (W s) = 1 / 2 *
    (G (x s) (V s + W s) (V s + W s) - G (x s) (V s) (V s) -
      G (x s) (W s) (W s))
  simp only [map_add, add_apply]
  rw [hss (W s) (V s)]
  ring

/-- R(j,u)u in local coordinates, with the convention in the
second variation formula for the squared-distance argument at line 1986. -/
def radialCurvatureInChart (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (y j u : E) : E :=
  fderiv ℝ Γ y j u u - fderiv ℝ Γ y u j u +
    Γ y j (Γ y u u) - Γ y u (Γ y j u)

/-- For a Jacobi field J and W = D_t J, the derivative of
⟨W,J⟩ - (t + ε)⁻¹ ⟨J,J⟩ is |W - (t + ε)⁻¹ J|² - ⟨R(J,u)u,J⟩.
Taking ε positive makes the comparison regular at the initial endpoint.
The formula also applies to vanishing fields. -/
theorem jacobiDefect_hasDerivAt_nonneg
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {x J W : ℝ → E} {t ε : ℝ} {u : E}
    (ht : t + ε ≠ 0)
    (hs : ∀ᶠ s in 𝓝 t, ∀ y z : E, G (x s) y z = G (x s) z y)
    (hpos : ∀ y : E, 0 ≤ G (x t) y y)
    (hG : DifferentiableAt ℝ G (x t))
    (hΓ : IsMetricChristoffelAt G Γ (x t))
    (hx : HasDerivAt x u t)
    (hJ : HasDerivAt J (W t - Γ (x t) u (J t)) t)
    (hW : HasDerivAt W
      (-radialCurvatureInChart Γ (x t) (J t) u - Γ (x t) u (W t)) t)
    (hR : G (x t) (radialCurvatureInChart Γ (x t) (J t) u) (J t) ≤ 0) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt
      (fun s => G (x s) (W s) (J s) - (s + ε)⁻¹ * G (x s) (J s) (J s)) d t := by
  let R := radialCurvatureInChart Γ (x t) (J t) u
  have hs₀ := hs.self_of_nhds
  have hJJ := hasDerivAt_metricSquare (G := G) (Γ := Γ) (x := x)
    (V := J) hs₀ hG hΓ hx hJ
  rw [sub_add_cancel] at hJJ
  have hWJ := hasDerivAt_metricPair (G := G) (Γ := Γ) (x := x)
    (V := W) (W := J) (a := -R) (b := W t) hs hG hΓ hx hW hJ
  have hi : HasDerivAt (fun s : ℝ => s + ε) 1 t :=
    (hasDerivAt_id t).add_const ε
  have hinv : HasDerivAt (fun s : ℝ => (s + ε)⁻¹)
      (-((t + ε)⁻¹ ^ 2)) t := by
    have hi' := hi.inv ht
    simp only [div_eq_mul_inv, neg_mul, one_mul] at hi'
    rw [inv_pow]
    exact hi'
  have hd := hWJ.sub (hinv.mul hJJ)
  let a := (t + ε)⁻¹
  refine ⟨G (x t) (W t - a • J t) (W t - a • J t) -
    G (x t) R (J t), ?_, ?_⟩
  · exact sub_nonneg.mpr (le_trans hR (hpos _))
  · have heq : G (x t) (W t - a • J t) (W t - a • J t) -
        G (x t) R (J t) =
        (G (x t) (-R) (J t) + G (x t) (W t) (W t)) -
          (-(a ^ 2) * G (x t) (J t) (J t) +
            a * (2 * G (x t) (W t) (J t))) := by
      simp only [map_sub, map_smul, map_neg, sub_apply,
        smul_apply, neg_apply, smul_eq_mul]
      rw [hs₀ (J t) (W t)]
      ring
    rw [heq]
    exact hd

end ComplexFiberBundle.Analysis.HarmonicMaps

end

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

open Filter
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Coordinates of a tangent field along a curve in the chart at a. -/
def fieldAlongInChart (c : ℝ → M) (a : M) (V : ℝ → E) (s : ℝ) : E :=
  tangentCoordChange 𝓘(ℝ, E) (c s) a (c s) (V s)

omit [FiniteDimensional ℝ E] in
lemma metricInChart_fieldAlong (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ → M) (a : M) (V Z : ℝ → E) {s : ℝ}
    (ha : c s ∈ (chartAt E a).source) :
    metricInChart g a (chartAt E a (c s))
      (fieldAlongInChart c a V s) (fieldAlongInChart c a Z s) =
      g (c s) (V s) (Z s) := by
  unfold fieldAlongInChart
  have he := chartTransition_leftInverse (mem_chart_source E (c s)) ha
  rw [metricInChart_apply g ha,he (V s),he (Z s)]

/-- The coordinate equations D_t J = W and D_t W = -R(J,c')c'.
The fields use the preferred tangent coordinates at each point of c. -/
def IsJacobiPairOn (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ → M) (J W : ℝ → E) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ContinuousAt c t ∧ ∀ a : M, c t ∈ (chartAt E a).source →
    let x := chartAt E a ∘ c
    let Γ := metricChristoffel (metricInChart g a)
    let j := fieldAlongInChart c a J
    let w := fieldAlongInChart c a W
    ∃ u : E, HasDerivAt x u t ∧
      HasDerivAt j (w t - Γ (x t) u (j t)) t ∧
      HasDerivAt w (-radialCurvatureInChart Γ (x t) (j t) u -
        Γ (x t) u (w t)) t

/-- The endpoint comparison used in the squared-distance argument for
Theorem 5.16, line 1986. Regularization at zero avoids dividing by the
length of a Jacobi field, including for the identically zero field. -/
theorem jacobiPair_endpoint_comparison
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    (hR : ∀ a r : M, r ∈ (chartAt E a).source → ∀ j u : E,
      metricInChart g a (chartAt E a r)
        (radialCurvatureInChart (metricChristoffel (metricInChart g a))
          (chartAt E a r) j u) j ≤ 0)
    {c : ℝ → M} {J W : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hJac : IsJacobiPairOn g c J W (Set.Icc 0 T)) (hzero : J 0 = 0) :
    g (c T) (J T) (J T) ≤ T * g (c T) (W T) (J T) := by
  have hreg : ∀ ε : ℝ, 0 < ε →
      (T + ε)⁻¹ * g (c T) (J T) (J T) ≤ g (c T) (W T) (J T) := by
    intro ε hε
    let F : ℝ → ℝ := fun s => g (c s) (W s) (J s) -
      (s + ε)⁻¹ * g (c s) (J s) (J s)
    have hd : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt F d t := by
      intro t ht
      let a := c t
      have ha : c t ∈ (chartAt E a).source := mem_chart_source E (c t)
      obtain ⟨hc, hj⟩ := hJac t ht
      obtain ⟨u, hx, hJ, hW⟩ := hj a ha
      let x := chartAt E a ∘ c
      let G := metricInChart g a
      let Γ := metricChristoffel G
      let j := fieldAlongInChart c a J
      let w := fieldAlongInChart c a W
      have hn : ∀ᶠ s in 𝓝 t, c s ∈ (chartAt E a).source :=
        hc.eventually ((chartAt E a).open_source.eventually_mem ha)
      have hs : ∀ᶠ s in 𝓝 t, ∀ y z : E, G (x s) y z = G (x s) z y := by
        filter_upwards [hn] with s hsa
        intro y z
        change metricInChart g a (chartAt E a (c s)) y z =
          metricInChart g a (chartAt E a (c s)) z y
        rw [metricInChart_apply g hsa, metricInChart_apply g hsa]
        exact hsymm _ _ _
      have hp : ∀ y : E, 0 ≤ G (x t) y y := by
        intro y
        change 0 ≤ metricInChart g a (chartAt E a (c t)) y y
        rw [metricInChart_apply g ha]
        by_cases hy : tangentCoordChange 𝓘(ℝ, E) a (c t) (c t) y = 0
        · simp only [hy, map_zero,  le_refl]
        · exact (hpos _ _ hy).le
      have hG : DifferentiableAt ℝ G (x t) :=
        (hg a (c t) ha).differentiableAt (by simp)
      have hΓ : IsMetricChristoffelAt G Γ (x t) :=
        (smoothGeodesicSpray g hsymm hpos hg).1 a (c t) ha
      obtain ⟨d, hd₀, hder⟩ := jacobiDefect_hasDerivAt_nonneg
        (G := G) (Γ := Γ) (x := x) (J := j) (W := w) (ε := ε)
        (ne_of_gt (add_pos_of_nonneg_of_pos ht.1 hε)) hs hp hG hΓ
        hx hJ hW (hR a (c t) ha (j t) u)
      refine ⟨d, hd₀, hder.congr_of_eventuallyEq ?_⟩
      filter_upwards [hn] with s hsa
      change g (c s) (W s) (J s) - (s + ε)⁻¹ * g (c s) (J s) (J s) =
        metricInChart g a (chartAt E a (c s))
          (fieldAlongInChart c a W s) (fieldAlongInChart c a J s) -
        (s + ε)⁻¹ * metricInChart g a (chartAt E a (c s))
          (fieldAlongInChart c a J s) (fieldAlongInChart c a J s)
      rw [metricInChart_fieldAlong g c a W J hsa,
        metricInChart_fieldAlong g c a J J hsa]
    have hm : MonotoneOn F (Set.Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) T)
      · intro t ht
        obtain ⟨d, _, h⟩ := hd t ht
        exact h.continuousAt.continuousWithinAt
      · intro t ht
        obtain ⟨d, _, h⟩ := hd t (interior_subset ht)
        exact h.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨d, hd₀, h⟩ := hd t (interior_subset ht)
        rw [h.deriv]
        exact hd₀
    have hcomp := hm (Set.left_mem_Icc.mpr hT.le)
      (Set.right_mem_Icc.mpr hT.le) hT.le
    have hF : F 0 = 0 := by
      simp only [F, hzero, map_zero, 
        mul_zero, sub_zero]
    rw [hF] at hcomp
    exact sub_nonneg.mp hcomp
  have hcont : ContinuousAt
      (fun ε : ℝ => (T + ε)⁻¹ * g (c T) (J T) (J T)) 0 := by
    exact ((continuousAt_const.add continuousAt_id).inv₀
      (by simpa [Pi.add_apply] using hT.ne')).mul continuousAt_const
  have hlim := hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (T + ε)⁻¹ * g (c T) (J T) (J T) ≤ g (c T) (W T) (J T) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hreg ε hε
  have hbound := le_of_tendsto hlim hev
  simp only [add_zero] at hbound
  exact (inv_mul_le_iff₀ hT).mp hbound

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps
namespace Hadamard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate the logarithmic derivative estimate without dividing by the
Jacobi field. The statement includes the case of a zero initial derivative. -/
lemma quotient_bound {N P : ℝ → ℝ} {T L : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt N (2 * P t) t)
    (hb : ∀ t ∈ Ioc 0 T, N t ≤ t * P t)
    (hl : Tendsto (fun t => N t / t ^ 2) (𝓝[>] 0) (𝓝 L)) :
    T ^ 2 * L ≤ N T := by
  let F := fun t => N t / t ^ 2
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt F b t := by
    have hn : t ^ 2 ≠ (0:ℝ) := pow_ne_zero 2 ht.1.ne'
    have hs : HasDerivAt (fun r : ℝ => r ^ 2) (2*t) t := by
      simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
    refine ⟨_,?_,(hd t ⟨ht.1.le,ht.2⟩).div hs hn⟩
    apply div_nonneg _ (sq_nonneg _)
    rw [show 2 * P t * t ^ 2 - N t * (2 * t) = 2 * t * (t * P t - N t) by ring]
    exact mul_nonneg (mul_nonneg zero_le_two ht.1.le) (sub_nonneg.mpr (hb t ht))
  have hm : MonotoneOn F (Ioc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · intro t ht
      obtain ⟨_,_,h⟩ := hF t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,h⟩ := hF t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,hb,h⟩ := hF t (interior_subset ht)
      exact h.deriv.symm ▸ hb
  have hlim : L ≤ N T / T ^ 2 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)]
      with t ht ht'
    have hu : t < T := ht'
    exact hm ⟨ht,hu.le⟩ ⟨hT,le_rfl⟩ hu.le
  exact (le_div_iff₀' (sq_pos_of_pos hT)).mp hlim

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : M → E →L[ℝ] E →L[ℝ] ℝ}

/-- Coordinate form of a smooth Riemannian metric with nonpositive
sectional curvature, using the Levi-Civita symbols constructed from g.
No geodesic flow or global exponential chart is part of this data. -/
structure NPC (g : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ r : M, ∀ u v : E, g r u v = g r v u
  pos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u
  smooth : ∀ a r : M, r ∈ (chartAt E a).source →
    ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r)
  curv : ∀ a r : M, r ∈ (chartAt E a).source → ∀ j u : E,
    metricInChart g a (chartAt E a r)
      (radialCurvatureInChart (metricChristoffel (metricInChart g a))
        (chartAt E a r) j u) j ≤ 0

variable {c : ℝ → M} {J W : ℝ → E}

lemma NPC.square_rate (h : NPC g) {t : ℝ}
    (hj : IsJacobiPairOn g c J W {t}) :
    HasDerivAt (fun s => g (c s) (J s) (J s))
      (2 * g (c t) (W t) (J t)) t := by
  let a := c t
  have ha := mem_chart_source E a
  obtain ⟨hc,hj'⟩ := hj t rfl
  obtain ⟨u,hx,hJ,_⟩ := hj' a ha
  have hs (v w : E) : metricInChart g a (chartAt E a (c t)) v w =
      metricInChart g a (chartAt E a (c t)) w v := by
    rw [metricInChart_apply g ha,metricInChart_apply g ha]
    exact h.symm _ _ _
  have hd := hasDerivAt_metricSquare (G := metricInChart g a)
    (Γ := metricChristoffel (metricInChart g a)) (x := chartAt E a ∘ c)
    (V := fieldAlongInChart c a J) hs
    ((h.smooth a (c t) ha).differentiableAt (by simp))
    ((smoothGeodesicSpray g h.symm h.pos h.smooth).1 a _ ha) hx hJ
  simp only [sub_add_cancel,Function.comp_apply,metricInChart_fieldAlong g c a W J ha] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.eventually ((chartAt E a).open_source.eventually_mem ha)] with s hs'
  exact (metricInChart_fieldAlong g c a J J hs').symm

omit [FiniteDimensional ℝ E] in
lemma NPC.slope_norm (h : NPC g)
    {a : M} (ha : c 0 ∈ (chartAt E a).source) (hc : ContinuousAt c 0)
    (hzero : J 0 = 0)
    (hd : HasDerivAt (fieldAlongInChart c a J) (fieldAlongInChart c a W 0) 0) :
    Tendsto (fun t => g (c t) (J t) (J t) / t ^ 2) (𝓝[>] 0)
      (𝓝 (g (c 0) (W 0) (W 0))) := by
  let j := fieldAlongInChart c a J
  let w := fieldAlongInChart c a W 0
  let x := chartAt E a ∘ c
  let G := metricInChart g a
  have hj : j 0 = 0 := by simp only [j,fieldAlongInChart,hzero,map_zero]
  have hu : Tendsto (fun t : ℝ => t⁻¹ • j t) (𝓝[>] 0) (𝓝 w) := by
    change HasDerivAt j w 0 at hd
    simpa only [zero_add,hj,sub_zero] using hd.tendsto_slope_zero_right
  have hg : ContinuousAt (fun t => G (x t)) 0 :=
    ((h.smooth a (c 0) ha).continuousAt.comp ((chartAt E a).continuousAt ha)).comp hc
  have hv := (hg.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  have hb : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have he := (hb.tendsto (G (x 0),w)).comp (hv.prodMk_nhds hu)
  rw [← metricInChart_fieldAlong g c a W W ha]
  apply he.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hc.eventually ((chartAt E a).open_source.eventually_mem ha))] with t ht
  change G (x t) (t⁻¹ • j t) (t⁻¹ • j t) = _
  simp only [map_smul,smul_apply,smul_eq_mul,G,x,j,Function.comp_apply,
    metricInChart_fieldAlong g c a J J ht,div_eq_mul_inv,← inv_pow]
  ring

/-- Rauch and endpoint estimates for arbitrary metric Jacobi pairs
vanishing at the first endpoint. The same choice of charts is not
required along the path. In particular there are no nontrivial
initial Jacobi derivatives with a second zero. -/
theorem jacobi_bounds (h : NPC g) {T : ℝ} (hT : 0 < T)
    (hj : IsJacobiPairOn g c J W (Icc 0 T)) (hzero : J 0 = 0) :
    T ^ 2 * g (c 0) (W 0) (W 0) ≤ g (c T) (J T) (J T) ∧
    g (c T) (J T) (J T) ≤ T * g (c T) (W T) (J T) ∧
    (J T = 0 → W 0 = 0) := by
  have he (s : ℝ) (hs : s ∈ Ioc 0 T) :
      g (c s) (J s) (J s) ≤ s * g (c s) (W s) (J s) :=
    jacobiPair_endpoint_comparison g h.symm h.pos h.smooth h.curv hs.1
      (fun t ht => hj t ⟨ht.1,ht.2.trans hs.2⟩) hzero
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => g (c s) (J s) (J s)) (2 * g (c t) (W t) (J t)) t := by
    apply h.square_rate
    rintro x rfl
    exact hj _ ht
  obtain ⟨hc,hj'⟩ := hj 0 (left_mem_Icc.mpr hT.le)
  have ha := mem_chart_source E (c 0)
  obtain ⟨u,_,hu,_⟩ := hj' _ ha
  have hn : fieldAlongInChart c (c 0) J 0 = 0 := by simp [fieldAlongInChart,hzero]
  rw [hn,map_zero,sub_zero] at hu
  have hl := quotient_bound (N := fun t => g (c t) (J t) (J t))
    (P := fun t => g (c t) (W t) (J t)) hT hd he (h.slope_norm ha hc hzero hu)
  refine ⟨hl,he T ⟨hT,le_rfl⟩,?_⟩
  intro hz
  simp only [hz,map_zero] at hl
  by_contra hw
  exact (mul_pos (sq_pos_of_pos hT) (h.pos _ _ hw)).not_ge hl

end Hadamard
end ComplexFiberBundle.Analysis.HarmonicMaps
end
