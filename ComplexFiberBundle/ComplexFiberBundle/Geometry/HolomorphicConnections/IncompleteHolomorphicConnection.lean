import ComplexFiberBundle.Geometry.HolomorphicConnections.CurveConnection
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

noncomputable section

open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry

namespace NzLean.HolomorphicConnections.QuadraticExample

set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, §3.2, Example 3.25,
   ex:Incomplete_Hol_Conn and eq:parallel_transport_noncompact.
   The product has one global adapted chart. Its tangent projection is
   the derivative of Prod.fst. We use the project's horizontal generators,
   lifted vector fields and curvature bracket in this chart.
   This example explains the completeness hypothesis of Theorem 3.21.
   The general Riemann–Hilbert equivalence and construction of transport
   for arbitrary complete bundles remain outside this calculation. -/

abbrev X := ℂ × ℂ
abbrev Slope := X → ℂ

def square (p : X) : ℂ := p.2 ^ 2

def zeroSlope (_ : X) : ℂ := 0

def baseDirection : ℂ →L[ℂ] X :=
  (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)

def fiberDirection : ℂ →L[ℂ] X :=
  (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)

def horizontalMap (A : Slope) (p : X) : ℂ →L[ℂ] X :=
  baseDirection + A p • fiberDirection

theorem horizontalMap_apply (A : Slope) (p : X) (v : ℂ) :
    horizontalMap A p v = (v, A p * v) := by
  change (v + A p * 0, 0 + A p * v) = (v, A p * v)
  simp

/-- Holomorphic splitting and vanishing curvature in the global product chart. -/
def FlatHolomorphic (A : Slope) : Prop :=
  Differentiable ℂ (Prod.fst : X → ℂ) ∧
  Differentiable ℂ A ∧ Differentiable ℂ (horizontalMap A) ∧
  (∀ p v, fderiv ℂ (Prod.fst : X → ℂ) p (horizontalMap A p v) = v) ∧
  (∀ (u : ℂ → ℂ) (p : X), horizontalMap A p (u p.1) =
    CurveConnection.lift A u p) ∧
  ∀ (u v : ℂ → ℂ) (p : X), DifferentiableAt ℂ u p.1 →
    DifferentiableAt ℂ v p.1 →
    VectorField.lieBracket ℂ (CurveConnection.lift A u)
      (CurveConnection.lift A v) p =
      CurveConnection.lift A (VectorField.lieBracket ℂ u v) p

theorem flat_of_holomorphic (A : Slope) (h : Differentiable ℂ A) :
    FlatHolomorphic A := by
  refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable, h, ?_, ?_, ?_, ?_⟩
  · intro p
    have hb : DifferentiableAt ℂ (fun _ : X => baseDirection) p :=
      differentiableAt_const _
    have hv : DifferentiableAt ℂ (fun _ : X => fiberDirection) p :=
      differentiableAt_const _
    exact hb.add ((h p).smul hv)
  · intro p v
    have hp : HasFDerivAt (Prod.fst : X → ℂ)
        (ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    rw [hp.fderiv, horizontalMap_apply]
    rfl
  · intro u p
    rw [horizontalMap_apply]
    change (u p.1, A p * u p.1) = (u p.1 * 1, u p.1 * A p)
    rw [mul_one, mul_comm (A p)]
  · exact fun u v p hu hv => CurveConnection.lieBracket_lift A u v p (h p) hu hv

theorem square_flat : FlatHolomorphic square := by
  apply flat_of_holomorphic
  intro p
  have h : DifferentiableAt ℂ (Prod.snd : X → ℂ) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt
  change DifferentiableAt ℂ (fun x : X => x.2 ^ 2) p
  simp only [pow_two]
  exact h.mul h

theorem zero_flat : FlatHolomorphic zeroSlope := by
  apply flat_of_holomorphic
  intro p
  exact differentiableAt_const _

theorem horizontal_tangent (A : Slope) (p : X) (v w : ℂ) :
    (v, w) ∈ Set.range (horizontalMap A p) ↔ w = A p * v := by
  constructor
  · rintro ⟨a, ha⟩
    rw [horizontalMap_apply] at ha
    have e : a = v := congrArg Prod.fst ha
    subst v
    exact (congrArg Prod.snd ha).symm
  · intro h
    exact ⟨v, by rw [horizontalMap_apply, h]⟩

/-- The velocity belongs to the horizontal line. Derivatives within the
    time domain accommodate the one-sided derivatives at endpoints. -/
def HorizontalOn (A : Slope) (I : Set ℝ) (s z : ℝ → ℂ) : Prop :=
  ∀ t ∈ I, ∃ v w : ℂ, HasDerivWithinAt s v I t ∧
    HasDerivWithinAt z w I t ∧ (v, w) ∈ Set.range (horizontalMap A (s t, z t))

theorem horizontal_equation (I : Set ℝ) (s z : ℝ → ℂ) :
    HorizontalOn square I s z ↔ ∀ t ∈ I, ∃ v : ℂ,
      HasDerivWithinAt s v I t ∧ HasDerivWithinAt z (z t ^ 2 * v) I t := by
  constructor
  · intro h t ht
    obtain ⟨v, w, hv, hw, hm⟩ := h t ht
    have e : w = z t ^ 2 * v := (horizontal_tangent square (s t, z t) v w).mp hm
    rw [e] at hw
    exact ⟨v, hv, hw⟩
  · intro h t ht
    obtain ⟨v, hv, hw⟩ := h t ht
    exact ⟨v, z t ^ 2 * v, hv, hw,
      (horizontal_tangent square (s t, z t) v (z t ^ 2 * v)).mpr rfl⟩

def segment : Set ℝ := Icc 0 1

def gamma (t : ℝ) : ℂ := (t : ℂ)

def LiftFrom (A : Slope) (I : Set ℝ) (s : ℝ → ℂ) (a : ℂ) (z : ℝ → ℂ) : Prop :=
  z 0 = a ∧ HorizontalOn A I s z

def Transport (A : Slope) (s : ℝ → ℂ) (a b : ℂ) : Prop :=
  ∃ z : ℝ → ℂ, LiftFrom A segment s a z ∧ z 1 = b

def CompleteConnection (A : Slope) : Prop :=
  ∀ s : ℝ → ℂ, ContDiffOn ℝ ∞ s segment → ∀ a : ℂ,
    ∃ z : ℝ → ℂ, LiftFrom A segment s a z

private theorem left_endpoint : (0 : ℝ) ∈ segment := by simp [segment]
private theorem right_endpoint : (1 : ℝ) ∈ segment := by simp [segment]

theorem gamma_deriv (t : ℝ) : HasDerivAt gamma 1 t := by
  have h : HasFDerivAt gamma Complex.ofRealCLM t := Complex.ofRealCLM.hasFDerivAt
  have h' : HasDerivAt gamma ((1 : ℝ) : ℂ) t := h.hasDerivAt
  simpa only [Complex.ofReal_one] using h'

theorem gamma_smooth : ContDiffOn ℝ ∞ gamma segment :=
  Complex.ofRealCLM.contDiff.contDiffOn

theorem straight_equation (z : ℝ → ℂ) :
    HorizontalOn square segment gamma z ↔
      ∀ t ∈ segment, HasDerivWithinAt z (z t ^ 2) segment t := by
  rw [horizontal_equation]
  constructor
  · intro h t ht
    obtain ⟨v, hv, hz⟩ := h t ht
    have hu : UniqueDiffOn ℝ segment := uniqueDiffOn_Icc zero_lt_one
    have hg : HasDerivWithinAt gamma (1 : ℂ) segment t :=
      (gamma_deriv t).hasDerivWithinAt
    have e : v = 1 := (hv.derivWithin (hu t ht)).symm.trans (hg.derivWithin (hu t ht))
    rwa [e, mul_one] at hz
  · intro h t ht
    exact ⟨1, (gamma_deriv t).hasDerivWithinAt, by simpa only [mul_one] using h t ht⟩

/-- Propagation of a locally invariant proposition along the unit interval. -/
private theorem propagate (P : ℝ → Prop) (h0 : P 0)
    (step : ∀ x ∈ segment, ∀ᶠ y in 𝓝 x, y ∈ segment → (P y ↔ P x)) : P 1 := by
  classical
  let U := interior {x | x ∈ segment → P x}
  let V := interior {x | x ∈ segment → ¬ P x}
  have pos (x : ℝ) (hx : x ∈ segment) (hp : P x) : x ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (step x hx).mono (fun _ h hy => (h hy).mpr hp)
  have neg (x : ℝ) (hx : x ∈ segment) (hp : ¬ P x) : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (step x hx).mono (fun _ h hy py => hp ((h hy).mp py))
  have cover : segment ⊆ U ∪ V := by
    intro x hx
    by_cases h : P x
    · exact Or.inl (pos x hx h)
    · exact Or.inr (neg x hx h)
  by_contra h1
  have hc : IsPreconnected segment := isPreconnected_Icc
  obtain ⟨x, hx⟩ := hc U V isOpen_interior isOpen_interior cover
    ⟨0, left_endpoint, pos 0 left_endpoint h0⟩
    ⟨1, right_endpoint, neg 1 right_endpoint h1⟩
  have hm : x ∈ segment ∧ x ∈ U ∧ x ∈ V := by
    simpa only [mem_inter_iff, and_assoc, and_left_comm, and_comm] using hx
  have hu : x ∈ {y | y ∈ segment → P y} := interior_subset hm.2.1
  have hv : x ∈ {y | y ∈ segment → ¬ P y} := interior_subset hm.2.2
  exact hv hm.1 (hu hm.1)

/- The local first integral at x is z(y)/(1+(s(y)-s(x))*z(y)).
   Its denominator is one at x. The mean value inequality applied to
   its zero derivative gives local constancy without dividing by z.
   This handles the zero solution and rules out continuation through
   a pole. The argument applies to real time and complex base slices. -/
private theorem first_integral {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {I : Set K} (hI : Convex ℝ I) (h0 : 0 ∈ I) (s z : K → ℂ) (hs0 : s 0 = 0)
    (h : ∀ t ∈ I, ∃ a : ℂ, HasDerivWithinAt s a I t ∧
      HasDerivWithinAt z (z t ^ 2 * a) I t) :
    ∀ t ∈ I, 1 - s t * z 0 ≠ 0 ∧ z t = z 0 / (1 - s t * z 0) := by
  let P (t : K) := z t * (1 - s t * z 0) - z 0 = 0
  have localStep : ∀ x ∈ I, ∀ᶠ y in 𝓝 x, y ∈ I → (P y ↔ P x) := by
    intro x hx
    let d (u : K) := 1 + (s u - s x) * z u
    have dx : d x = 1 := by simp [d]
    have hd : Tendsto d (𝓝[I] x) (𝓝 (d x)) := by
      obtain ⟨a, hs, hz⟩ := h x hx
      exact (((hs.sub_const (s x)).mul hz).const_add (1 : ℂ)).continuousWithinAt
    have nz : ∀ᶠ v in 𝓝 (d x), v ≠ 0 := by
      change ({0} : Set ℂ)ᶜ ∈ 𝓝 (d x)
      exact isClosed_singleton.isOpen_compl.mem_nhds (by simp [dx])
    have near : ∀ᶠ y in 𝓝[I] x, d y ≠ 0 := hd.eventually nz
    have nb : {y | y ∈ I → d y ≠ 0} ∈ 𝓝 x := eventually_nhdsWithin_iff.mp near
    obtain ⟨r, hr, br⟩ := Metric.mem_nhds_iff.mp nb
    let J := I ∩ Metric.ball x r
    have hJ : Convex ℝ J := hI.inter (convex_ball x r)
    have nd (u : K) (hu : u ∈ J) : d u ≠ 0 := (br hu.2) hu.1
    have dq (u : K) (hu : u ∈ J) :
        HasDerivWithinAt (fun y => z y / d y) (0 : ℂ) J u := by
      obtain ⟨a, hs, hz⟩ := h u hu.1
      have dd := ((hs.sub_const (s x)).mul hz).const_add (1 : ℂ)
      have q := (hz.div dd (nd u hu)).mono (show J ⊆ I from inter_subset_left)
      refine q.congr_deriv ?_
      simp only [Pi.mul_apply, div_eq_mul_inv]
      ring
    have hxJ : x ∈ J := ⟨hx, Metric.mem_ball_self hr⟩
    have ball : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
    refine ball.mono ?_
    intro y hy hyI
    have hyJ : y ∈ J := ⟨hyI, hy⟩
    have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => z v / d v) (f' := fun _ => (0 : ℂ)) (C := 0)
      dq (by simp) hJ hxJ hyJ
    rw [zero_mul] at bound
    have eq : z y / d y = z x / d x :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
    rw [dx, div_one] at eq
    have rel : z y = z x * d y := (div_eq_iff (nd y hyJ)).mp eq
    have factor : z y * (1 - s y * z 0) - z 0 =
        (z x * (1 - s x * z 0) - z 0) * d y := by
      calc
        _ = z y * (1 - s x * z 0) - z 0 * d y := by dsimp [d]; ring
        _ = _ := by rw [rel]; ring
    change z y * (1 - s y * z 0) - z 0 = 0 ↔ z x * (1 - s x * z 0) - z 0 = 0
    rw [factor, mul_eq_zero, or_iff_left (nd y hyJ)]
  have p0 : P 0 := by simp [P, hs0]
  intro t ht
  have memLine (r : ℝ) (hr : r ∈ segment) : r • t ∈ I := by
    have m := hI h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel (1 : ℝ) r)
    simpa only [smul_zero, zero_add] using m
  have line : Continuous (fun r : ℝ => r • t) := continuous_id.smul continuous_const
  have step (r : ℝ) (hr : r ∈ segment) :
      ∀ᶠ u in 𝓝 r, u ∈ segment → (P (u • t) ↔ P (r • t)) := by
    have b := (line.tendsto r).eventually (localStep (r • t) (memLine r hr))
    exact b.mono (fun u hu hu' => hu (memLine u hu'))
  have pt : P t := by
    have p := propagate (fun u => P (u • t)) (by simpa only [zero_smul] using p0) step
    simpa only [one_smul] using p
  have e : z t * (1 - s t * z 0) = z 0 := sub_eq_zero.mp pt
  have hn : 1 - s t * z 0 ≠ 0 := by
    intro he
    rw [he, mul_zero] at e
    rw [← e, mul_zero, sub_zero] at he
    exact one_ne_zero he
  exact ⟨hn, (eq_div_iff hn).mpr e⟩

/-- The rational expression is used as a solution only off its poles. -/
def flow (a : ℂ) (t : ℝ) : ℂ := a / (1 - (t : ℂ) * a)

theorem flow_deriv (a : ℂ) (t : ℝ) (hn : 1 - (t : ℂ) * a ≠ 0) :
    HasDerivAt (flow a) (flow a t ^ 2) t := by
  have hd : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * a) (-a) t := by
    simpa only [gamma, one_mul] using ((gamma_deriv t).mul_const a).const_sub (1 : ℂ)
  have hc : HasDerivAt (fun _ : ℝ => a) (0 : ℂ) t := hasDerivAt_const _ _
  have e : flow a t ^ 2 =
      (0 * (1 - (t : ℂ) * a) - a * (-a)) / (1 - (t : ℂ) * a) ^ 2 := by
    unfold flow
    rw [div_pow]
    ring
  rw [e]
  exact hc.div hd hn

theorem flow_lift (I : Set ℝ) (a : ℂ)
    (hn : ∀ t ∈ I, 1 - (t : ℂ) * a ≠ 0) : LiftFrom square I gamma a (flow a) := by
  refine ⟨by simp [flow], (horizontal_equation I gamma (flow a)).mpr ?_⟩
  intro t ht
  refine ⟨1, (gamma_deriv t).hasDerivWithinAt, ?_⟩
  rw [mul_one]
  exact (flow_deriv a t (hn t ht)).hasDerivWithinAt

theorem solution_on_interval (I : Set ℝ) (hI : Convex ℝ I) (h0 : 0 ∈ I)
    (a : ℂ) (z : ℝ → ℂ) (hz : LiftFrom square I gamma a z) :
    ∀ t ∈ I, 1 - (t : ℂ) * a ≠ 0 ∧ z t = a / (1 - (t : ℂ) * a) := by
  obtain ⟨ha, hh⟩ := hz
  subst a
  exact first_integral hI h0 gamma z (by simp [gamma])
    ((horizontal_equation I gamma z).mp hh)

theorem interval_domain (I : Set ℝ) (hI : Convex ℝ I) (h0 : 0 ∈ I) (a : ℂ) :
    (∃ z : ℝ → ℂ, LiftFrom square I gamma a z) ↔
      ∀ t ∈ I, 1 - (t : ℂ) * a ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩ t ht
    exact (solution_on_interval I hI h0 a z hz t ht).1
  · intro hn
    exact ⟨flow a, flow_lift I a hn⟩

/-- The real ray [1,∞) embedded in the complex fiber. -/
def excluded : Set ℂ := Complex.ofReal '' Ici (1 : ℝ)

theorem no_pole_iff (a : ℂ) :
    (∀ t ∈ segment, 1 - (t : ℂ) * a ≠ 0) ↔ a ∉ excluded := by
  constructor
  · rintro h ⟨r, hr, rfl⟩
    have hr1 : (1 : ℝ) ≤ r := hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hr2 : 1 / r ≤ 1 := (div_le_iff₀ hr0).mpr (by simpa only [one_mul] using hr1)
    apply h (1 / r) ⟨(one_div_pos.mpr hr0).le, hr2⟩
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hr0.ne', Complex.ofReal_one, sub_self]
  · intro h t ht he
    apply h
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 ?_
      intro e
      rw [← e] at he
      simp at he
    refine ⟨1 / t, ?_, ?_⟩
    · change 1 ≤ 1 / t
      exact (le_div_iff₀ ht0).mpr (by simpa only [one_mul] using ht.2)
    · have htn : (t : ℂ) ≠ 0 := by
        intro e
        exact ht0.ne' (by simpa using congrArg Complex.re e)
      rw [Complex.ofReal_div, Complex.ofReal_one]
      apply (div_eq_iff htn).mpr
      rw [mul_comm a]
      exact sub_eq_zero.mp he

theorem existence_iff (a : ℂ) :
    (∃ z : ℝ → ℂ, LiftFrom square segment gamma a z) ↔ a ∉ excluded := by
  exact (interval_domain segment (convex_Icc _ _) left_endpoint a).trans (no_pole_iff a)

theorem transport_graph (a b : ℂ) :
    Transport square gamma a b ↔ a ∉ excluded ∧ b = a / (1 - a) := by
  constructor
  · rintro ⟨z, hz, hb⟩
    have e := (solution_on_interval segment (convex_Icc _ _) left_endpoint
      a z hz 1 right_endpoint).2
    refine ⟨(existence_iff a).mp ⟨z, hz⟩, hb.symm.trans ?_⟩
    simpa using e
  · rintro ⟨ha, rfl⟩
    exact ⟨flow a, flow_lift segment a ((no_pole_iff a).mpr ha), by simp [flow]⟩

theorem lift_before_one : LiftFrom square (Ico 0 1) gamma 1 (flow 1) := by
  apply flow_lift
  intro t ht he
  have e : (1 : ℂ) = (t : ℂ) := by simpa only [mul_one] using sub_eq_zero.mp he
  exact ht.2.ne (by simpa using (congrArg Complex.re e).symm)

theorem blow_up : Tendsto (fun t : ℝ => ‖flow 1 t‖) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop.2 ?_
  intro M
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right M 1)
  have hleft : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - 1 / B < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self 1 (one_div_pos.mpr hB)))
  have hright : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  refine (hleft.and hright).mono ?_
  intro t ht
  have hp : 0 < 1 - t := sub_pos.mpr ht.2
  have hs : 1 - t < 1 / B := sub_lt_comm.mp ht.1
  have hb : B ≤ 1 / (1 - t) := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact ((lt_div_iff₀ hB).mp hs).le
  have e : flow 1 t = ((1 / (1 - t) : ℝ) : ℂ) := by simp [flow]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)]
  exact (le_max_left M 1).trans hb

theorem no_full_lift_one : ¬ ∃ z : ℝ → ℂ, LiftFrom square segment gamma 1 z := by
  intro hz
  have hbad : (1 : ℂ) ∈ excluded := by
    refine ⟨(1 : ℝ), ?_, Complex.ofReal_one⟩
    change (1 : ℝ) ≤ 1
    exact le_rfl
  exact (existence_iff 1).mp hz hbad

theorem incomplete : ¬ CompleteConnection square := by
  intro h
  exact no_full_lift_one (h gamma gamma_smooth 1)

/-- The group of biholomorphic automorphisms of the complex line. -/
def holAut : Subgroup (Equiv.Perm ℂ) where
  carrier := {g | Differentiable ℂ (fun z => g z) ∧
    Differentiable ℂ (fun z => g.symm z)}
  one_mem' := ⟨differentiable_id, differentiable_id⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, ha.1⟩

abbrev Loops := FundamentalGroup ℂ (0 : ℂ)
abbrev Representation := Loops →* ↥holAut

/-- Straight-line interpolation between two paths fixes both endpoints. -/
private def straightHomotopy {x y : ℂ} (p q : Path x y) : Path.Homotopy p q where
  toFun := fun u => (1 - (u.1 : ℝ)) • p u.2 + (u.1 : ℝ) • q u.2
  continuous_toFun := by
    have h : Continuous (fun u : unitInterval × unitInterval => (u.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun _ : unitInterval × unitInterval => (1 : ℝ)) :=
      continuous_const
    exact ((h1.sub h).smul (p.continuous.comp continuous_snd)).add
      (h.smul (q.continuous.comp continuous_snd))
  map_zero_left := by
    intro t
    change (1 - (0 : ℝ)) • p t + (0 : ℝ) • q t = p t
    simp
  map_one_left := by
    intro t
    change (1 - (1 : ℝ)) • p t + (1 : ℝ) • q t = q t
    simp
  prop' := by
    intro t u hu
    have e : q u = p u := by
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl <;> simp
    have he : (1 - (t : ℝ)) • p u + (t : ℝ) • q u = p u := by
      rw [e, ← add_smul, sub_add_cancel, one_smul]
    exact he

/-- Every path-homotopy quotient between two points has at most one element. -/
theorem plane_simply_connected : SimplyConnectedSpace ℂ := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, ?_⟩
  intro x y
  constructor
  rintro ⟨p⟩ ⟨q⟩
  exact Quotient.sound ⟨straightHomotopy p q⟩

theorem loops_trivial : Subsingleton Loops := by
  let _ : SimplyConnectedSpace ℂ := plane_simply_connected
  infer_instance

theorem representation_trivial (ρ : Representation) : ρ = 1 := by
  let _ : Subsingleton Loops := loops_trivial
  apply MonoidHom.ext
  intro g
  exact (congrArg ρ (Subsingleton.elim g 1)).trans (map_one ρ)

/-- The simply connected plane has the identity universal cover. The
    diagonal action on its product with the fiber acts on the fiber alone. -/
def deck (ρ : Representation) (g : Loops) (p : X) : X :=
  (p.1, (ρ g).val p.2)

theorem deck_identity (ρ : Representation) (g : Loops) (p : X) : deck ρ g p = p := by
  rw [representation_trivial ρ]
  rfl

def sameOrbit (ρ : Representation) (p q : X) : Prop :=
  ∃ g : Loops, deck ρ g p = q

theorem orbit_iff (ρ : Representation) (p q : X) : sameOrbit ρ p q ↔ p = q := by
  constructor
  · rintro ⟨g, h⟩
    exact (deck_identity ρ g p).symm.trans h
  · intro h
    exact ⟨1, (deck_identity ρ 1 p).trans h⟩

def orbitSetoid (ρ : Representation) : Setoid X where
  r := sameOrbit ρ
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact (orbit_iff ρ p p).mpr rfl
    · intro p q h
      exact (orbit_iff ρ q p).mpr ((orbit_iff ρ p q).mp h).symm
    · intro p q r h k
      exact (orbit_iff ρ p r).mpr (((orbit_iff ρ p q).mp h).trans ((orbit_iff ρ q r).mp k))

abbrev Associated (ρ : Representation) := Quotient (orbitSetoid ρ)

def project (ρ : Representation) : X → Associated ρ := Quotient.mk (orbitSetoid ρ)

/-- Singleton orbits give the global product chart of the associated quotient. -/
def quotientChart (ρ : Representation) : Associated ρ ≃ X where
  toFun := Quotient.lift (fun p : X => p) (fun p q h => (orbit_iff ρ p q).mp h)
  invFun := project ρ
  left_inv := by
    intro u
    refine Quotient.inductionOn u ?_
    intro p
    rfl
  right_inv := fun _ => rfl

/-- Push the product horizontal generator through the quotient projection
    in its global chart and read its vertical component. -/
def associatedSlope (ρ : Representation) (p : X) : ℂ :=
  (fderiv ℂ (fun x => quotientChart ρ (project ρ x)) p (1, 0)).2

theorem associated_trivial (ρ : Representation) : associatedSlope ρ = zeroSlope := by
  funext p
  have h : HasFDerivAt (fun x => quotientChart ρ (project ρ x))
      (ContinuousLinearMap.id ℂ X) p := (ContinuousLinearMap.id ℂ X).hasFDerivAt
  unfold associatedSlope
  rw [h.fderiv]
  rfl

def Intertwines (A B : Slope) (F : X → X) : Prop :=
  ∀ p : X, fderiv ℂ F p (CurveConnection.horizontalGenerator A p) =
    CurveConnection.horizontalGenerator B (F p)

def FlatIso (A B : Slope) (F : X ≃ X) : Prop :=
  Differentiable ℂ F ∧ Differentiable ℂ F.symm ∧
    (∀ p : X, (F p).1 = p.1) ∧ Intertwines A B F

def ArisesFrom (A : Slope) (ρ : Representation) : Prop :=
  ∃ F : Associated ρ ≃ X,
    FlatIso (associatedSlope ρ) A ((quotientChart ρ).symm.trans F)

private theorem slice_deriv (F : X → X) (hF : Differentiable ℂ F)
    (L : X →L[ℂ] ℂ) (s w : ℂ) :
    HasDerivAt (fun u : ℂ => L (F (u, w))) (L (fderiv ℂ F (s, w) (1, 0))) s := by
  have hc : HasFDerivAt (fun _ : ℂ => w) (0 : ℂ →L[ℂ] ℂ) s := by
    apply hasFDerivAt_const
  have hi : HasFDerivAt (fun u : ℂ => (u, w)) baseDirection s :=
    (ContinuousLinearMap.id ℂ ℂ).hasFDerivAt.prodMk hc
  have he : HasFDerivAt (fun u : ℂ => F (u, w))
      ((fderiv ℂ F (s, w)).comp baseDirection) s :=
    (hF (s, w)).hasFDerivAt.comp s hi
  have h : HasFDerivAt (fun u : ℂ => L (F (u, w)))
      (L.comp ((fderiv ℂ F (s, w)).comp baseDirection)) s :=
    L.hasFDerivAt.comp s he
  exact h.hasDerivAt

/-- Intertwining the horizontal generators is exactly the paper's
    partial differential equation for the second coordinate of F. -/
theorem intertwining_iff (F : X → X) (hF : Differentiable ℂ F)
    (hp : ∀ p : X, (F p).1 = p.1) :
    Intertwines zeroSlope square F ↔ ∀ w s : ℂ,
      HasDerivAt (fun u : ℂ => (F (u, w)).2) ((F (s, w)).2 ^ 2) s := by
  have sndDeriv (s w : ℂ) : HasDerivAt (fun u : ℂ => (F (u, w)).2)
      (fderiv ℂ F (s, w) (1, 0)).2 s :=
    slice_deriv F hF (ContinuousLinearMap.snd ℂ ℂ ℂ) s w
  constructor
  · intro h w s
    have e : fderiv ℂ F (s, w) (1, 0) = (1, (F (s, w)).2 ^ 2) := h (s, w)
    have d := sndDeriv s w
    rw [e] at d
    exact d
  · intro h p
    obtain ⟨s, w⟩ := p
    have d : HasDerivAt (fun u : ℂ => (F (u, w)).1)
        (fderiv ℂ F (s, w) (1, 0)).1 s :=
      slice_deriv F hF (ContinuousLinearMap.fst ℂ ℂ ℂ) s w
    have d' : HasDerivAt (fun u : ℂ => u) (fderiv ℂ F (s, w) (1, 0)).1 s := by
      simpa only [hp] using d
    apply Prod.ext
    · exact d'.unique (hasDerivAt_id s)
    · exact (sndDeriv s w).unique (h w s)

theorem complex_solution (u : ℂ → ℂ) (h : ∀ s, HasDerivAt u (u s ^ 2) s) (s : ℂ) :
    1 - s * u 0 ≠ 0 ∧ u s = u 0 / (1 - s * u 0) := by
  have hd : ∀ t ∈ (univ : Set ℂ), ∃ a : ℂ,
      HasDerivWithinAt (fun v : ℂ => v) a univ t ∧
      HasDerivWithinAt u (u t ^ 2 * a) univ t := by
    intro t _
    refine ⟨1, (hasDerivAt_id t).hasDerivWithinAt, ?_⟩
    rw [mul_one]
    exact (h t).hasDerivWithinAt
  exact first_integral (I := (univ : Set ℂ)) convex_univ (mem_univ 0)
    (fun v : ℂ => v) u rfl hd s (mem_univ s)

/-- Restrict a fiber-preserving biholomorphism and its inverse to a fiber. -/
theorem fiber_automorphism (F : X ≃ X) (hF : Differentiable ℂ F)
    (hi : Differentiable ℂ F.symm) (hp : ∀ p : X, (F p).1 = p.1) (s : ℂ) :
    ∃ g : ↥holAut, ∀ w : ℂ, g.val w = (F (s, w)).2 := by
  have hpi (p : X) : (F.symm p).1 = p.1 := by
    have e := hp (F.symm p)
    rw [F.apply_symm_apply] at e
    exact e.symm
  let e : Equiv.Perm ℂ := {
    toFun := fun w => (F (s, w)).2
    invFun := fun w => (F.symm (s, w)).2
    left_inv := by
      intro w
      have k : F (s, w) = (s, (F (s, w)).2) := Prod.ext (hp (s, w)) rfl
      change (F.symm (s, (F (s, w)).2)).2 = w
      rw [← k, F.symm_apply_apply]
    right_inv := by
      intro w
      have k : F.symm (s, w) = (s, (F.symm (s, w)).2) := Prod.ext (hpi (s, w)) rfl
      change (F (s, (F.symm (s, w)).2)).2 = w
      rw [← k, F.apply_symm_apply]
  }
  have ins : Differentiable ℂ (fun w : ℂ => (s, w)) := by
    intro w
    have c : DifferentiableAt ℂ (fun _ : ℂ => s) w := differentiableAt_const _
    exact c.prodMk (ContinuousLinearMap.id ℂ ℂ).differentiableAt
  have pr : Differentiable ℂ (Prod.snd : X → ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable
  have he : e ∈ holAut := ⟨pr.comp (hF.comp ins), pr.comp (hi.comp ins)⟩
  exact ⟨⟨e, he⟩, fun _ => rfl⟩

/-- Surjectivity of the initial fiber automorphism directly gives the
    value 1/s used in the paper's affine-coordinate argument. -/
theorem hits_pole (F : X ≃ X) (hF : Differentiable ℂ F)
    (hi : Differentiable ℂ F.symm) (hp : ∀ p : X, (F p).1 = p.1)
    (s : ℂ) (hs : s ≠ 0) :
    ∃ w : ℂ, (F (0, w)).2 = 1 / s ∧ 1 - s * (F (0, w)).2 = 0 := by
  obtain ⟨g, hg⟩ := fiber_automorphism F hF hi hp 0
  obtain ⟨w, hw⟩ := g.val.surjective (1 / s)
  have e : (F (0, w)).2 = 1 / s := (hg w).symm.trans hw
  refine ⟨w, e, ?_⟩
  rw [e, one_div, mul_inv_cancel₀ hs, sub_self]

theorem no_flat_iso : ¬ ∃ F : X ≃ X, FlatIso zeroSlope square F := by
  rintro ⟨F, hF, hi, hp, hc⟩
  have ode := (intertwining_iff F hF hp).mp hc
  obtain ⟨w, _, pole⟩ := hits_pole F hF hi hp 1 one_ne_zero
  exact (complex_solution (fun s => (F (s, w)).2) (ode w) 1).1 pole

theorem no_representation : ¬ ∃ ρ : Representation, ArisesFrom square ρ := by
  rintro ⟨ρ, F, hF⟩
  rw [associated_trivial ρ] at hF
  exact no_flat_iso ⟨_, hF⟩

/-- Example 3.25. The quadratic horizontal lift is holomorphic and flat.
    Its exact transport domain omits a real ray. The lift from one blows
    up, and no representation of the fundamental group produces this
    flat holomorphic bundle. -/
theorem example325 :
    (∀ p : X, CurveConnection.horizontalGenerator square p = (1, p.2 ^ 2)) ∧
    FlatHolomorphic square ∧
    (∀ (I : Set ℝ) (s z : ℝ → ℂ), HorizontalOn square I s z ↔
      ∀ t ∈ I, ∃ v : ℂ, HasDerivWithinAt s v I t ∧
        HasDerivWithinAt z (z t ^ 2 * v) I t) ∧
    (gamma 0 = 0 ∧ gamma 1 = 1 ∧ ContDiffOn ℝ ∞ gamma segment ∧
      ∀ t : ℝ, HasDerivAt gamma 1 t) ∧
    (∀ z : ℝ → ℂ, HorizontalOn square segment gamma z ↔
      ∀ t ∈ segment, HasDerivWithinAt z (z t ^ 2) segment t) ∧
    (∀ a : ℂ, flow a 0 = a ∧ ∀ t : ℝ, 1 - (t : ℂ) * a ≠ 0 →
      HasDerivAt (flow a) (flow a t ^ 2) t) ∧
    (∀ (I : Set ℝ) (a : ℂ), (∀ t ∈ I, 1 - (t : ℂ) * a ≠ 0) →
      LiftFrom square I gamma a (flow a)) ∧
    (∀ I : Set ℝ, Convex ℝ I → 0 ∈ I → ∀ (a : ℂ) (z : ℝ → ℂ),
      LiftFrom square I gamma a z → ∀ t ∈ I,
        1 - (t : ℂ) * a ≠ 0 ∧ z t = a / (1 - (t : ℂ) * a)) ∧
    (∀ I : Set ℝ, Convex ℝ I → 0 ∈ I → ∀ a : ℂ,
      (∃ z : ℝ → ℂ, LiftFrom square I gamma a z) ↔
        ∀ t ∈ I, 1 - (t : ℂ) * a ≠ 0) ∧
    (∀ a : ℂ, (∃ z : ℝ → ℂ, LiftFrom square segment gamma a z) ↔ a ∉ excluded) ∧
    (∀ a b : ℂ, Transport square gamma a b ↔ a ∉ excluded ∧ b = a / (1 - a)) ∧
    (∀ t : ℝ, flow 1 t = 1 / (1 - (t : ℂ))) ∧
    LiftFrom square (Ico 0 1) gamma 1 (flow 1) ∧
    Tendsto (fun t : ℝ => ‖flow 1 t‖) (𝓝[<] (1 : ℝ)) atTop ∧
    (¬ ∃ z : ℝ → ℂ, LiftFrom square segment gamma 1 z) ∧
    (¬ CompleteConnection square) ∧
    SimplyConnectedSpace ℂ ∧ Subsingleton Loops ∧
    (∀ ρ : Representation, ρ = 1 ∧
      (∀ p : X, quotientChart ρ (project ρ p) = p) ∧ associatedSlope ρ = zeroSlope) ∧
    FlatHolomorphic zeroSlope ∧
    (∀ p : X, CurveConnection.horizontalGenerator zeroSlope p = (1, 0)) ∧
    (∀ F : X → X, Differentiable ℂ F → (∀ p : X, (F p).1 = p.1) →
      (Intertwines zeroSlope square F ↔ ∀ w s : ℂ,
        HasDerivAt (fun u : ℂ => (F (u, w)).2) ((F (s, w)).2 ^ 2) s)) ∧
    (∀ u : ℂ → ℂ, (∀ s, HasDerivAt u (u s ^ 2) s) → ∀ s : ℂ,
      1 - s * u 0 ≠ 0 ∧ u s = u 0 / (1 - s * u 0)) ∧
    (∀ F : X ≃ X, Differentiable ℂ F → Differentiable ℂ F.symm →
      (∀ p : X, (F p).1 = p.1) → ∀ s : ℂ,
      ∃ g : ↥holAut, ∀ w : ℂ, g.val w = (F (s, w)).2) ∧
    (∀ F : X ≃ X, Differentiable ℂ F → Differentiable ℂ F.symm →
      (∀ p : X, (F p).1 = p.1) → ∀ s : ℂ, s ≠ 0 →
      ∃ w : ℂ, (F (0, w)).2 = 1 / s ∧ 1 - s * (F (0, w)).2 = 0) ∧
    (¬ ∃ F : X ≃ X, FlatIso zeroSlope square F) ∧
    ¬ ∃ ρ : Representation, ArisesFrom square ρ := by
  exact ⟨fun _ => rfl, square_flat, horizontal_equation,
    ⟨by simp [gamma], by simp [gamma], gamma_smooth, gamma_deriv⟩,
    straight_equation, fun a => ⟨by simp [flow], flow_deriv a⟩,
    flow_lift, solution_on_interval, interval_domain, existence_iff, transport_graph,
    fun t => by simp [flow], lift_before_one, blow_up, no_full_lift_one, incomplete,
    plane_simply_connected, loops_trivial,
    fun ρ => ⟨representation_trivial ρ, fun _ => rfl, associated_trivial ρ⟩,
    zero_flat, fun _ => rfl, intertwining_iff, complex_solution,
    fiber_automorphism, hits_pole, no_flat_iso, no_representation⟩

end NzLean.HolomorphicConnections.QuadraticExample

end