import NonlinearBKNMorphism.Analysis.ODE.SmoothLocalOdeEvolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen

/-!
Local comparison for the smooth transport argument in Li–Sheng,
arXiv:2602.13838v3, §3.2, proof of Lemma 3.15.

The evolution is constructed on an open coordinate domain. Comparison
with an existing trajectory only uses derivatives within its time interval.
In particular no uniform chart containment of perturbed trajectories is
assumed.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.ParallelTransport

set_option maxHeartbeats 2700000

universe u v

/-- A property that propagates locally in both directions on a connected
interval propagates from any one of its points. -/
theorem propagateOnInterval {J : Set ℝ} (hc : IsPreconnected J)
    (P : ℝ → Prop) (h : ∀ t ∈ J, ∀ᶠ r in 𝓝[J] t, P t ↔ P r)
    {a : ℝ} (ha : a ∈ J) (hp : P a) : ∀ r ∈ J, P r := by
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hc
  have loc (u : J) : ∀ᶠ v : J in 𝓝 u, P u.val ↔ P v.val := by
    have ht : Tendsto (Subtype.val : J → ℝ) (𝓝 u) (𝓝[J] u.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall Subtype.property⟩
    exact ht.eventually (h u.val u.property)
  let s : Set J := {t | P t.val}
  have op : IsOpen s := isOpen_iff_mem_nhds.mpr fun u hu =>
    (loc u).mono fun _ eq => eq.mp hu
  have cp : IsOpen sᶜ := isOpen_iff_mem_nhds.mpr fun u hu =>
    (loc u).mono fun _ eq hv => hu (eq.mpr hv)
  have all : s = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp cp,op⟩ ⟨⟨a,ha⟩,hp⟩
  intro r hr
  show (⟨r,hr⟩ : J) ∈ s
  rw [all]
  exact mem_univ _

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem zeroDerivativeOnConvex {J : Set ℝ} (hJ : Convex ℝ J)
    {g : ℝ → E}
    (hg : ∀ r ∈ J, HasFDerivWithinAt g (0 : ℝ →L[ℝ] E) J r)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : g s = g t := by
  have hb : ∀ _ ∈ J, ‖(0 : ℝ →L[ℝ] E)‖ ≤ (0 : ℝ) := by
    intro r hr
    exact le_of_eq norm_zero
  have h := hJ.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb hs ht
  rw [zero_mul] at h
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact e.symm

/-- Substitution of a curve with the same first derivative into a smooth
first integral works also for a one-sided derivative. -/
private theorem substituteDerivative {G : ℝ × E → E} {r : ℝ}
    {z w : ℝ → E} {J : Set ℝ} {v b : E}
    (hG : DifferentiableAt ℝ G (r,z r))
    (hz : HasDerivWithinAt z v J r) (hw : HasDerivAt w v r)
    (he : w r = z r)
    (hc : (fun q => G (q,w q)) =ᶠ[𝓝 r] fun _ => b) :
    HasFDerivWithinAt (fun q => G (q,z q)) (0 : ℝ →L[ℝ] E) J r := by
  have hG' : HasFDerivAt G (fderiv ℝ G (r,z r)) (r,w r) := by
    rw [he]
    exact hG.hasFDerivAt
  have hi := (hasDerivAt_id' r).hasFDerivAt
  have hj : HasDerivWithinAt (fun q : ℝ => q) 1 J r :=
    (hasDerivAt_id' r).hasDerivWithinAt
  have h₁ := hG'.comp r (hi.prodMk hw.hasFDerivAt)
  have h₂ := hG.hasFDerivAt.comp_hasFDerivWithinAt r
    (hj.hasFDerivWithinAt.prodMk hz.hasFDerivWithinAt)
  have h₀ : HasFDerivAt (fun _ : ℝ => b) (0 : ℝ →L[ℝ] E) r := by
    apply hasFDerivAt_const
  have eq := h₁.unique (h₀.congr_of_eventuallyEq hc)
  rw [eq] at h₂
  exact h₂

/-- A smooth coordinate evolution around an initial spacetime point.
The final clause compares it with every continuous trajectory satisfying
the coordinate equation wherever it is in the chart. The starting time
may be anywhere in the convex comparison interval. -/
theorem localChartEvolution [FiniteDimensional ℝ E]
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X E) (D : Set ℝ) (hD : IsOpen D)
    (F : ℝ × E → E) (hF : ContDiffOn ℝ ∞ F (D ×ˢ e.target))
    (p : ℝ) (hp : p ∈ D) (x : X) (hx : x ∈ e.source) :
    ∃ (I : Set ℝ) (B : Set E) (U : ℝ × ℝ × E → E),
      IsOpen I ∧ p ∈ I ∧ Convex ℝ I ∧ I ⊆ D ∧
      IsOpen B ∧ e x ∈ B ∧ ContDiffOn ℝ ∞ U (I ×ˢ (I ×ˢ B)) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ I →
        ∀ c : ℝ → X, ContinuousOn c J →
          (∀ r ∈ J, c r ∈ e.source →
            HasDerivWithinAt (fun q => e (c q)) (F (r,e (c r))) J r) →
          ∀ s ∈ J, c s ∈ e.source → e (c s) ∈ B →
            ∀ t ∈ J, c t ∈ e.source ∧ e (c t) = U (s,t,e (c s)) := by
  classical
  obtain ⟨a,b,V,U,hpK,hV,hxV,hrect,hU,sol⟩ :=
    NzLean.HolomorphicConnections.smoothLocalOdeEvolution
      (D ×ˢ e.target) (hD.prod e.open_target) F hF p (e x) ⟨hp,e.map_source hx⟩
  let K := Ioo a b
  have hK : IsOpen K := isOpen_Ioo
  have hcv : Convex ℝ K := convex_Ioo _ _
  have htarget : V ⊆ e.target := by
    intro y hy
    exact (hrect (show (p,y) ∈ K ×ˢ V from ⟨hpK,hy⟩)).2
  have restart (s : ℝ) (hs : s ∈ K) (y : E) (hy : y ∈ V)
      (r : ℝ) (hr : r ∈ K) (hv : U (s,r,y) ∈ V)
      (t : ℝ) (ht : t ∈ K) : U (r,t,U (s,r,y)) = U (s,t,y) := by
    have he := (sol r hr _ hv).2.2 (fun q => U (s,q,y)) rfl (sol s hs y hy).2.1
    exact (he ht).symm
  -- With the terminal time fixed, transporting a moving solution to it
  -- has zero derivative. Restarting the open-interval solution proves
  -- this without a separate endpoint uniqueness theorem.
  have along (r t : ℝ) (hr : r ∈ K) (ht : t ∈ K) (z : ℝ → E)
      (hz : z r ∈ V) (L : Set ℝ)
      (dz : HasDerivWithinAt z (F (r,z r)) L r) :
      HasFDerivWithinAt (fun q => U (q,t,z q)) (0 : ℝ →L[ℝ] E) L r := by
    let w := fun q : ℝ => U (r,q,z r)
    have hw : w r = z r := (sol r hr _ hz).1
    have dw : HasDerivAt w (F (r,z r)) r := by
      have h := ((sol r hr _ hz).2.1 r hr).2
      change HasDerivAt w (F (r,w r)) r at h
      rw [hw] at h
      exact h
    have hwV : w r ∈ V := by rw [hw]; exact hz
    have near : ∀ᶠ q in 𝓝 r, w q ∈ V :=
      dw.continuousAt.preimage_mem_nhds (hV.mem_nhds hwV)
    let G := fun q : ℝ × E => U (q.1,t,q.2)
    have hc : (fun q => G (q,w q)) =ᶠ[𝓝 r] fun _ => U (r,t,z r) := by
      filter_upwards [hK.mem_nhds hr,near] with q hq hqw
      exact restart r hr _ hz q hq hqw t ht
    have hinner : ContDiffAt ℝ ∞ (fun q : ℝ × E => (q.1,t,q.2)) (r,z r) :=
      contDiff_fst.contDiffAt.prodMk
        (contDiff_const.contDiffAt.prodMk contDiff_snd.contDiffAt)
    have houter : ContDiffAt ℝ ∞ U (r,t,z r) :=
      hU.contDiffAt ((hK.prod (hK.prod hV)).mem_nhds ⟨hr,ht,hz⟩)
    have hG : DifferentiableAt ℝ G (r,z r) :=
      (houter.comp (r,z r) hinner).differentiableAt (by simp)
    exact substituteDerivative hG dz dw hw hc
  -- Shrink the three inputs together so the evolving point stays in V.
  have hU0 : ContinuousAt U (p,p,e x) :=
    (hU.contDiffAt ((hK.prod (hK.prod hV)).mem_nhds ⟨hpK,hpK,hxV⟩)).continuousAt
  have h0 : U (p,p,e x) ∈ V := by
    rw [(sol p hpK _ hxV).1]
    exact hxV
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (hU0.preimage_mem_nhds (hV.mem_nhds h0))
  let I := K ∩ Metric.ball p ε
  let B := V ∩ Metric.ball (e x) ε
  have hID : I ⊆ D := by
    intro t ht
    exact (hrect (show (t,e x) ∈ K ×ˢ V from ⟨ht.1,hxV⟩)).1
  have stay (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I)
      (y : E) (hy : y ∈ B) : U (s,t,y) ∈ V := by
    have hm : (s,t,y) ∈ Metric.ball (p,p,e x) ε := by
      change max (dist s p) (max (dist t p) (dist y (e x))) < ε
      exact max_lt_iff.mpr ⟨hs.2,max_lt_iff.mpr ⟨ht.2,hy.2⟩⟩
    exact hball hm
  refine ⟨I,B,U,hK.inter Metric.isOpen_ball,⟨hpK,Metric.mem_ball_self hε⟩,
    hcv.inter (convex_ball p ε),hID,hV.inter Metric.isOpen_ball,
    ⟨hxV,Metric.mem_ball_self hε⟩,hU.mono ?_,?_⟩
  · intro q hq
    exact ⟨hq.1.1,hq.2.1.1,hq.2.2.1⟩
  intro J hJ hJI c hc hder s hs hcs hbs
  let z := fun r => e (c r)
  let w := fun r => U (s,r,z s)
  let d := fun r => e.symm (w r)
  have hsK : s ∈ K := (hJI hs).1
  have hsV : z s ∈ V := hbs.1
  have hw (r : ℝ) (hr : r ∈ J) : w r ∈ V :=
    stay s (hJI hs) r (hJI hr) (z s) hbs
  have hd (r : ℝ) (hr : r ∈ J) : ContinuousAt d r := by
    have hc' : ContinuousAt w r :=
      ((sol s hsK (z s) hsV).2.1 r (hJI hr).1).2.continuousAt
    exact (e.symm.continuousAt (htarget (hw r hr))).comp hc'
  have recover (r : ℝ) (hr : r ∈ J) (he : c r = d r) :
      c r ∈ e.source ∧ e (c r) = w r := by
    rw [he]
    exact ⟨e.map_target (htarget (hw r hr)),e.right_inv (htarget (hw r hr))⟩
  have init : c s = d s := by
    change c s = e.symm (U (s,s,e (c s)))
    rw [(sol s hsK (e (c s)) hsV).1,e.left_inv hcs]
  have all : ∀ r ∈ J, c r = d r := by
    refine propagateOnInterval hJ.isPreconnected (fun r => c r = d r) ?_ hs init
    intro r hr
    have hcr : Tendsto c (𝓝[J] r) (𝓝 (c r)) := hc r hr
    by_cases he : c r = d r
    · obtain ⟨hsrc,hrw⟩ := recover r hr he
      have hzV : z r ∈ V := by
        change e (c r) ∈ V
        rw [hrw]
        exact hw r hr
      have hchart : Tendsto e (𝓝 (c r)) (𝓝 (e (c r))) := e.continuousAt hsrc
      have hzr : Tendsto z (𝓝[J] r) (𝓝 (z r)) := hchart.comp hcr
      have near : {q : ℝ | c q ∈ e.source ∧ z q ∈ V} ∈ 𝓝[J] r :=
        (hcr.eventually (e.open_source.eventually_mem hsrc)).and
          (hzr.eventually (hV.eventually_mem hzV))
      obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp near
      let L := Metric.ball r δ ∩ J
      have hL : Convex ℝ L := (convex_ball r δ).inter hJ
      have hrL : r ∈ L := ⟨Metric.mem_ball_self hδ,hr⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hδ),
        self_mem_nhdsWithin] with q hq hqJ
      have hqL : q ∈ L := ⟨hq,hqJ⟩
      have dh : ∀ u ∈ L, HasFDerivWithinAt (fun v => U (v,q,z v))
          (0 : ℝ →L[ℝ] E) L u := by
        intro u hu
        exact along u q (hJI hu.2).1 (hJI hqJ).1 z (hsub hu).2 L
          ((hder u hu.2 (hsub hu).1).mono inter_subset_right)
      have hzrw : z r = U (s,r,z s) := hrw
      have eq : z q = w q := calc
        z q = U (q,q,z q) := (sol q (hJI hqJ).1 _ (hsub hqL).2).1.symm
        _ = U (r,q,z r) := zeroDerivativeOnConvex hL dh hqL hrL
        _ = U (r,q,U (s,r,z s)) := by rw [hzrw]
        _ = w q := restart s hsK _ hsV r (hJI hr).1 (hw r hr) q (hJI hqJ).1
      have hmatch : c q = d q := by
        change c q = e.symm (w q)
        rw [← eq]
        exact (e.left_inv (hsub hqL).1).symm
      exact iff_of_true he hmatch
    · obtain ⟨O,W,hO,hW,hrO,hrW,hdis⟩ := t2_separation he
      have hdr : Tendsto d (𝓝[J] r) (𝓝 (d r)) := (hd r hr).continuousWithinAt
      filter_upwards [hcr.eventually (hO.eventually_mem hrO),
        hdr.eventually (hW.eventually_mem hrW)] with q hqO hqW
      refine iff_of_false he ?_
      intro hq
      rw [hq] at hqO
      exact Set.disjoint_left.mp hdis hqO hqW
  intro t ht
  exact recover t ht (all t ht)

end ComplexFiberBundle.Geometry.ParallelTransport
