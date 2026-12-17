import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightPsh
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightDomain

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
variable {z : Coord n} {r R M : ℝ} {N : ℕ} {p : StripPoint n} {f : StripPoint n → ℝ}

theorem familyWeight_near (hr : 0 < r) (hR : 1 ≤ R)
    (hN : 1 ≤ N) (hm : M+1 ≤ (N:ℝ)^2) (hd : (N:ℝ)⁻¹ * (R+2) < r/2)
    (hb : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), |f p| < M)
    (hs : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ ∞ f q ∧ ∀ a b w, 0 ≤ mixedValue 0 f q a b w)
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r) :
    ∀ᶠ q in 𝓝 p, GoodWeight (familyWeight R N f) q := by
  let A := fun x : StripPoint n × Coord n => (x.1.1,x.1.2+(N:ℝ)⁻¹ • x.2)
  let Ω := {u : StripPoint n | |f u| < M ∧ ContDiffAt ℝ ∞ f u ∧
    ∀ a b w, 0 ≤ mixedValue 0 f u a b w}
  have ha : Continuous A := by unfold A; fun_prop
  have hsub : ({p} : Set (StripPoint n)) ×ˢ closedBall (0 : Coord n) (R+2) ⊆
      A ⁻¹' (interior Ω) := by
    rintro ⟨q,w⟩ ⟨hq,hw⟩
    change q = p at hq
    subst q
    have hv : A (p,w) ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r) := domain_point hr hd hp hw
    have hx := hs _ hv
    have hu := hx.self_of_nhds.1.continuousAt.abs
    apply mem_interior_iff_mem_nhds.mpr
    exact (hu.eventually (gt_mem_nhds (hb _ hv))).and hx
  obtain ⟨U,V,hU,_,hpu,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_interior.preimage ha) hsub
  have hlocal (q : StripPoint n) (hq : q ∈ U) (w : Coord n)
      (hw : w ∈ closedBall 0 (R+2)) : A (q,w) ∈ Ω :=
    interior_subset (he (show (q,w) ∈ U ×ˢ V from ⟨hq,hv hw⟩))
  filter_upwards [hU.mem_nhds (hpu (mem_singleton p))] with q hq
  apply good_familyWeight hR hN hm
  · filter_upwards [hU.mem_nhds hq] with y hy w hw
    exact (hlocal y hy w hw).1.le
  · exact fun w hw => (hlocal q hq w hw).2

theorem familyWeight_approx (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn f (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ H : StripPoint n → ℝ,
      (∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), |H p - f p| ≤ ε) ∧
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ∞ H q ∧ ∀ a b w, 0 ≤ mixedValue 0 H q a b w)
    (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ H : StripPoint n → ℝ,
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r, ContDiffAt ℝ ∞ H p ∧
        |H p - (logKernel (familyWeight R N f p) + c)| ≤ ε ∧
        ∀ a b w, 0 ≤ mixedValue 0 H p a b w := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod
    (isCompact_closedBall z (2*r))).exists_bound_of_continuousOn hc
  filter_upwards [domain_scale R hr,cutoff_threshold (M+2)] with N hd hn
  intro ε hε
  have hN : 1 ≤ N := hn.1
  have hp : 0 < (N:ℝ)^2 := by have hpos : 0 < N := hN; positivity
  let δ := min 1 (ε/2/(N:ℝ)^2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨G,hG,hs⟩ := ha δ hδ
  have hb : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), |G p| < M+2 := by
    intro p h
    have hx := hM p h
    rw [Real.norm_eq_abs] at hx
    have hd' : |G p - f p| ≤ 1 := (hG p h).trans (min_le_left _ _)
    exact lt_of_le_of_lt (abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hd').1,(abs_le.mp hd').2]))
      (show M+1 < M+2 by linarith)
  obtain ⟨H,hH⟩ := psh_kernel (χ := familyWeight R N G)
    (isCompact_Icc.prod (isCompact_closedBall z r))
    (fun p hp => familyWeight_near hr hR hN hn.2 hd hb hs hp) (ε/2) (by positivity)
  refine ⟨fun p => H p + c,?_⟩
  intro p h
  obtain ⟨hsH,hA,hB⟩ := hH p h
  refine ⟨hsH.add contDiffAt_const,?_,?_⟩
  · rw [add_sub_add_right_eq_sub]
    have h₁ := logKernel_familyWeight_bound hr hd h hδ.le hG
    have h₂ := (le_div_iff₀ hp).mp (show δ ≤ ε/2/(N:ℝ)^2 from min_le_right _ _)
    refine (abs_sub_le _ (logKernel (familyWeight R N G p)) _).trans ?_
    linarith
  · intro a b w
    have he : fderiv ℝ (fun p => H p + c) = fderiv ℝ H :=
      funext fun _ => fderiv_add_const _
    simpa only [mixedValue,he] using hB a b w

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end