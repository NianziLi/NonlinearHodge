import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Abel
import Batteries.Tactic.OpenPrivate

/-!
# Propagation of complex linearity for a varying vertical complex structure

Li–Sheng, Lemma 3.15 (line 1315). For a solution of L′ = B L, the
defect JL − LJ₀ satisfies the same homogeneous equation if J′ + JB − BJ
vanishes. The initial point can be an endpoint of the closed interval.
Right and left uniqueness allow propagation starting at any time.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold NNReal
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
namespace ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000
universe u

section ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zeroIff {a b : ℝ} {B : ℝ → E →L[ℝ] E} {w : ℝ → E} (hab : a ≤ b)
    (hB : ContinuousOn B (Icc a b))
    (hw : ∀ s ∈ Icc a b, HasDerivWithinAt w (B s (w s)) (Icc a b) s) :
    w a = 0 ↔ w b = 0 := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hl (t : ℝ) (ht : t ∈ Icc a b) :
      LipschitzOnWith (Real.toNNReal K) (fun x => B t x) univ :=
    ((B t).lipschitzWith.weaken (by
      change ‖B t‖₊ ≤ _
      exact_mod_cast (hK t ht).trans (Real.le_coe_toNNReal _))).lipschitzOnWith
  have co : ContinuousOn w (Icc a b) := fun t ht => (hw t ht).continuousWithinAt
  have dz (u : Set ℝ) (t : ℝ) : HasDerivWithinAt (fun _ => (0 : E)) (B t 0) u t := by
    rw [map_zero]
    exact hasDerivWithinAt_const _ _ _
  constructor
  · intro h
    have hu := ODE_solution_unique_of_mem_Icc_right
      (v := fun t x => B t x) (s := fun _ => univ)
      (fun t ht => hl t (Ico_subset_Icc_self ht)) co
      (fun t ht => (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => dz _ t) (fun _ _ => mem_univ _) h
    exact hu (right_mem_Icc.mpr hab)
  · intro h
    have hu := ODE_solution_unique_of_mem_Icc_left
      (v := fun t x => B t x) (s := fun _ => univ)
      (fun t ht => hl t (Ioc_subset_Icc_self ht)) co
      (fun t ht => (hw t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht))
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => dz _ t) (fun _ _ => mem_univ _) h
    exact hu (left_mem_Icc.mpr hab)

variable {I : Set ℝ} {t : ℝ} {J L : ℝ → E →L[ℝ] E}
    {A dJ J₀ : E →L[ℝ] E}

def Preserved (J₀ Jt Lt : E →L[ℝ] E) : Prop := ∀ v, Jt (Lt v) = Lt (J₀ v)

theorem transportDefect (v : E)
    (hJ : HasDerivWithinAt J dJ I t)
    (hL : ∀ u, HasDerivWithinAt (fun s => L s u) (A (L t u)) I t) :
    HasDerivWithinAt (fun s => J s (L s v) - L s (J₀ v))
      ((dJ (L t v) + J t (A (L t v)) - A (J t (L t v))) +
        A (J t (L t v) - L t (J₀ v))) I t := by
  have dh := (hJ.clm_apply (hL v)).sub (hL (J₀ v))
  rw [map_sub]
  convert dh using 1
  abel

/-- One- or two-sided propagation, allowing varying J along the lift. -/
theorem propagation {B R : ℝ → E →L[ℝ] E} (ht : t ∈ timeInterval)
    (h : ∀ᶠ s in 𝓝[timeInterval] t,
      ContinuousWithinAt B timeInterval s ∧
      HasDerivWithinAt J (R s) timeInterval s ∧
      (∀ v, HasDerivWithinAt (fun r => L r v) (B s (L s v)) timeInterval s) ∧
      (∀ v, R s v + J s (B s v) - B s (J s v) = 0)) :
    ∀ᶠ s in 𝓝[timeInterval] t, Preserved J₀ (J t) (L t) ↔ Preserved J₀ (J s) (L s) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  let U := Metric.ball t ε ∩ timeInterval
  have oc : OrdConnected U :=
    ((convex_ball t ε).inter (convex_Icc (0:ℝ) 1)).ordConnected
  have local_iff (a b : ℝ) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) :
      Preserved J₀ (J a) (L a) ↔ Preserved J₀ (J b) (L b) := by
    have sub : Icc a b ⊆ U := oc.out ha hb
    have inside : Icc a b ⊆ timeInterval := fun _ hu => (sub hu).2
    have hB : ContinuousOn B (Icc a b) := fun r hr => (he (sub hr)).1.mono inside
    apply forall_congr'
    intro v
    let w := fun r => J r (L r v) - L r (J₀ v)
    have hw (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivWithinAt w (B r (w r)) (Icc a b) r := by
      obtain ⟨_,hJ,hL,hR⟩ := he (sub hr)
      have hd := transportDefect (J₀ := J₀) (L := L) v hJ hL
      rw [hR (L r v),zero_add] at hd
      exact hd.mono inside
    exact sub_eq_zero.symm.trans ((zeroIff hab hB hw).trans sub_eq_zero)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)] with s hs hb
  have htu : t ∈ U := ⟨Metric.mem_ball_self hε,ht⟩
  exact (le_total t s).elim (local_iff t s htu ⟨hb,hs⟩)
    (fun hst => (local_iff s t ⟨hb,hs⟩ htu hst).symm)

/-- Recover the initial derivative from a germ of complex-linear maps. -/
theorem initial {B R : ℝ → E →L[ℝ] E} (ht : t ∈ timeInterval) (h0 : ∀ v, L t v = v)
    (hJ : HasDerivWithinAt J (R t) timeInterval t)
    (hL : ∀ v, HasDerivWithinAt (fun r => L r v) (B t (L t v)) timeInterval t)
    (h : ∀ᶠ s in 𝓝[timeInterval] t, Preserved (J t) (J s) (L s))
    (v : E) : R t v + J t (B t v) - B t (J t v) = 0 := by
  have hd := transportDefect (J₀ := J t) (L := L) v hJ hL
  simp only [h0,sub_self,map_zero,add_zero] at hd
  have hn : HasDerivWithinAt (fun s => J s (L s v) - L s (J t v))
      0 timeInterval t := by
    apply (hasDerivWithinAt_const t timeInterval (0 : E)).congr_of_eventuallyEq
    · filter_upwards [h] with s hs
      exact sub_eq_zero.mpr (hs v)
    · simp only [h0,sub_self]
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  exact (hd.derivWithin hu).symm.trans (hn.derivWithin hu)

end ODE

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
