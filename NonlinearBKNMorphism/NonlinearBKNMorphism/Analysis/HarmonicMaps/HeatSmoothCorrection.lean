import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNonlinearCorrection
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {A X Y Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


/-- A family of fixed points of a uniformly contracting map is smooth
where the map is smooth at its graph. No continuity of the family of
fixed points is assumed. -/
theorem smoothCorrection (G : A → X → X) (f : A → X) {a : A} {r : ℝ}
    (hf : ‖f a‖ < r)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry G) (a,f a))
    (h : ∀ᶠ b in 𝓝 a, (‖f b‖ ≤ r ∧ f b = G b (f b)) ∧
      ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖G b x - G b y‖ ≤ ‖x-y‖/2) :
    ContDiffAt ℝ ∞ f a ∧ (1 - fderiv ℝ (G a) (f a)).IsInvertible ∧
    HasFDerivAt f ((1 - fderiv ℝ (G a) (f a)).inverse.comp
      (fderiv ℝ (fun b => G b (f a)) a)) a := by
  let H := fun p : A × X => p.2 - G p.1 p.2
  have hH : ContDiffAt ℝ ∞ H (a,f a) := contDiffAt_snd.sub hs
  have h0 : H (a,f a) = 0 := sub_eq_zero.mpr h.self_of_nhds.1.2
  have hnorm : ‖fderiv ℝ (G a) (f a)‖ ≤ 1/2 := by
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hf)] with x hx
    have h' := h.self_of_nhds.2 x (f a) (le_of_lt hx) hf.le
    linarith
  have hi : (1 - fderiv ℝ (G a) (f a)).IsInvertible := by
    obtain ⟨v,hv⟩ := isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt (by norm_num))
    exact ⟨ContinuousLinearEquiv.ofUnit v,hv⟩
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have hdf : fderiv ℝ H (a,f a) =
      ContinuousLinearMap.snd ℝ A X - fderiv ℝ (Function.uncurry G) (a,f a) :=
    (hasFDerivAt_snd.sub hd).fderiv
  have h₁ : (fderiv ℝ H (a,f a)).comp (ContinuousLinearMap.inl ℝ A X) =
      -fderiv ℝ (fun b => G b (f a)) a := by
    have he := (hd.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (f a))).fderiv
    change fderiv ℝ (fun b => G b (f a)) a = _ at he
    rw [hdf,he]
    ext v
    simp
  have h₂ : (fderiv ℝ H (a,f a)).comp (ContinuousLinearMap.inr ℝ A X) =
      1 - fderiv ℝ (G a) (f a) := by
    have he := (hd.comp (f a) (hasFDerivAt_prodMk_right (𝕜 := ℝ) a (f a))).fderiv
    change fderiv ℝ (G a) (f a) = _ at he
    rw [hdf,he]
    ext v
    simp
  have hi' : ((fderiv ℝ H (a,f a)).comp (ContinuousLinearMap.inr ℝ A X)).IsInvertible :=
    by rw [h₂]; exact hi
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := hH.implicitFunction hn hi'
  have hg : ContDiffAt ℝ ∞ g a := hH.contDiffAt_implicitFunction hn hi'
  have hga : g a = f a := hH.implicitFunction_apply_self hn hi'
  have heq : f =ᶠ[𝓝 a] g := by
    have hb : ‖g a‖ < r := hga.symm ▸ hf
    have hp : ∀ᶠ b in 𝓝 a, H (b,g b) = H (a,f a) :=
      hH.eventually_apply_implicitFunction hn hi'
    filter_upwards [h,hp,hg.continuousAt.norm.eventually (gt_mem_nhds hb)]
      with b hb' hp' hsmall
    have he : g b = G b (g b) := sub_eq_zero.mp (hp'.trans h0)
    have hdist := hb'.2 (f b) (g b) hb'.1.1 (le_of_lt hsmall)
    rw [← hb'.1.2,← he] at hdist
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (f b - g b)]))
  refine ⟨hg.congr_of_eventuallyEq heq,hi,?_⟩
  have hder := (hH.hasStrictFDerivAt_implicitFunction hn hi').hasFDerivAt
  rw [h₁,h₂,ContinuousLinearMap.comp_neg,neg_neg] at hder
  exact hder.congr_of_eventuallyEq heq


/-- Right-hand side of the nonlinear source equation. Here `P` is the
potential operator, `D` its spatial gradient, and `R` the residual. -/
def correctionStep (P : A → X →L[ℝ] Y) (D : A → X →L[ℝ] Z) (R : A → X →L[ℝ] X)
    (N : A → Y → Z → X) (a : A) (x : X) : X :=
  N a (P a x) (D a x) - R a x

/-- The common existence time is independent of the coefficient parameter.
Smoothness in the parameter and its derivative are obtained from the
implicit equation on the same ball as the contraction argument. -/
theorem smoothShortTimeCorrection
    (P : ℝ → A → X →L[ℝ] Y) (D : ℝ → A → X →L[ℝ] Z) (R : ℝ → A → X →L[ℝ] X)
    (N : A → Y → Z → X) {U : Set A} (hU : IsOpen U)
    {C L M r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hP : ∀ T, 0 < T → ∀ a ∈ U, ‖P T a‖ ≤ C*T ∧ ContDiffAt ℝ ∞ (P T) a)
    (hD : ∀ T, 0 < T → ∀ a ∈ U, ‖D T a‖ ≤ C*Real.sqrt T ∧ ContDiffAt ℝ ∞ (D T) a)
    (hR : ∀ T, 0 < T → ∀ a ∈ U, ‖R T a‖ ≤ C*Real.sqrt T ∧ ContDiffAt ℝ ∞ (R T) a)
    (hM : ∀ a ∈ U, ‖N a 0 0‖ ≤ M)
    (hN : ∀ a ∈ U, ∀ y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖N a y z - N a y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖))
    (hs : ∀ a ∈ U, ∀ y z, ‖y‖ < r → ‖z‖ < r →
      ContDiffAt ℝ ∞ (fun q : A × Y × Z => N q.1 q.2.1 q.2.2) (a,y,z)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, 0 < T → T ≤ T₀ →
      let G := correctionStep (P T) (D T) (R T) N
      ∃ f : A → X, ∀ a ∈ U,
        ‖f a‖ < 2*M+1 ∧ ‖P T a (f a)‖ < r ∧ ‖D T a (f a)‖ < r ∧
        f a = G a (f a) ∧ (∀ x, ‖x‖ ≤ 2*M+1 → x = G a x → x = f a) ∧
        ContDiffAt ℝ ∞ f a ∧ (1 - fderiv ℝ (G a) (f a)).IsInvertible ∧
        HasFDerivAt f ((1 - fderiv ℝ (G a) (f a)).inverse.comp
          (fderiv ℝ (fun b => G b (f a)) a)) a := by
  obtain ⟨T₀,h₀,h⟩ := correction_window C L M (half_pos hr)
  refine ⟨T₀,h₀,?_⟩
  intro T hT hT'
  let G := correctionStep (P T) (D T) (R T) N
  obtain ⟨hp,hd,he⟩ := h T hT hT'
  have hr' := half_lt_self hr
  have hc (a : A) (ha : a ∈ U) :
      ∀ x y, ‖x‖ ≤ 2*M+1 → ‖y‖ ≤ 2*M+1 → ‖G a x - G a y‖ ≤ ‖x-y‖/2 :=
    correction_lipschitz (P T a) (D T a) (R T a) (N a) hL
      (hP T hT a ha).1 (hD T hT a ha).1 (hR T hT a ha).1
      (hp.trans hr'.le) (hd.trans hr'.le) he (hN a ha)
  have hex (a : A) : ∃ x : X, a ∈ U →
      ‖x‖ < 2*M+1 ∧ x = G a x ∧ (∀ y, ‖y‖ ≤ 2*M+1 → y = G a y → y = x) := by
    by_cases ha : a ∈ U
    · have hbound : ‖G a 0‖ ≤ M := by simpa [G,correctionStep] using hM a ha
      obtain ⟨x,hx⟩ := correction_fixedPoint (G a) hbound (hc a ha)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => False.elim (ha h)⟩
  choose f hf using hex
  refine ⟨f,?_⟩
  intro a ha
  obtain ⟨haP,hp'⟩ := hP T hT a ha
  obtain ⟨haD,hd'⟩ := hD T hT a ha
  obtain ⟨haR,hR'⟩ := hR T hT a ha
  obtain ⟨hx,hfix,hunique⟩ := hf a ha
  have hy : ‖P T a (f a)‖ < r :=
    ((P T a).le_opNorm _).trans_lt ((mul_le_mul haP hx.le (norm_nonneg _)
      ((norm_nonneg _).trans haP)).trans_lt (hp.trans_lt hr'))
  have hz : ‖D T a (f a)‖ < r :=
    ((D T a).le_opNorm _).trans_lt ((mul_le_mul haD hx.le (norm_nonneg _)
      ((norm_nonneg _).trans haD)).trans_lt (hd.trans_lt hr'))
  refine ⟨hx,hy,hz,hfix,hunique,smoothCorrection G f hx ?_ ?_⟩
  · have cy : ContDiffAt ℝ ∞ (fun p : A × X => P T p.1 p.2) (a,f a) :=
      (hp'.comp (a,f a) (f := Prod.fst) contDiffAt_fst).clm_apply contDiffAt_snd
    have cz : ContDiffAt ℝ ∞ (fun p : A × X => D T p.1 p.2) (a,f a) :=
      (hd'.comp (a,f a) (f := Prod.fst) contDiffAt_fst).clm_apply contDiffAt_snd
    have cr : ContDiffAt ℝ ∞ (fun p : A × X => R T p.1 p.2) (a,f a) :=
      (hR'.comp (a,f a) (f := Prod.fst) contDiffAt_fst).clm_apply contDiffAt_snd
    have cn := (hs a ha _ _ hy hz).comp (a,f a)
      (f := fun p : A × X => (p.1,P T p.1 p.2,D T p.1 p.2))
      (contDiffAt_fst.prodMk (cy.prodMk cz))
    exact cn.sub cr
  · filter_upwards [hU.mem_nhds ha] with b hb
    exact ⟨⟨(hf b hb).1.le,(hf b hb).2.1⟩,hc b hb⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
