import ComplexFiberBundle.Geometry.Mabuchi.StripDomain
import ComplexFiberBundle.Geometry.Mabuchi.StripMaximum
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximation
import ComplexFiberBundle.Geometry.Mabuchi.ShiftAxis
import ComplexFiberBundle.Geometry.Mabuchi.StripFactor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Filter Set Topology Metric
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

theorem stripDomain_compact (z : Coord n) (r p : ℝ) : IsCompact (stripDomain z r p) := by
  let Z := (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)) ×ˢ
    (Icc (-1:ℝ) 1 ×ˢ closedBall (0 : Coord n) r)
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine hZ.of_isClosed_subset ?_ ?_
  · have ht : IsClosed {q : SpaceTime n × SpaceTime n | p = 1 → q.2.1 = 0} := by
      by_cases hp : p = 1
      · simp [hp]
        exact isClosed_eq continuous_snd.fst continuous_const
      · simp [hp]
    exact (isClosed_closedBall.preimage continuous_fst.snd).inter
      ((isClosed_Icc.preimage continuous_snd.fst).inter
        ((isClosed_le continuous_snd.snd.norm continuous_const).inter
          ((isClosed_Icc.preimage (continuous_fst.fst.add continuous_snd.fst)).inter
            ((isClosed_Icc.preimage (continuous_fst.fst.sub continuous_snd.fst)).inter ht))))
  · rintro ⟨x,d⟩ h
    exact ⟨⟨stripDomain_time h,h.1⟩,h.2.1,by simpa only [mem_closedBall,dist_zero_right] using h.2.2.1⟩

theorem stripDomain_images {c : Patch n Y} {z : Coord n} {r p : ℝ}
    (hr : 0 < r) (hc : closedBall z (3*r) ⊆ c.dom)
    {x d : SpaceTime n} (hx : (x,d) ∈ stripDomain z r p) :
    x ∈ Icc (0:ℝ) 1 ×ˢ c.dom ∧ (x+d) ∈ Icc (0:ℝ) 1 ×ˢ c.dom ∧
      (x-d) ∈ Icc (0:ℝ) 1 ×ˢ c.dom := by
  have hz : dist x.2 z ≤ 2*r := hx.1
  have hd : ‖d.2‖ ≤ r := hx.2.2.1
  refine ⟨⟨stripDomain_time hx,hc (mem_closedBall.mpr (by linarith))⟩,
    ⟨hx.2.2.2.1,hc ?_⟩,hx.2.2.2.2.1,hc ?_⟩
  · change dist (x.2+d.2) z ≤ 3*r
    have ht := dist_triangle (x.2+d.2) x.2 z
    rw [dist_eq_norm (x.2+d.2) x.2,add_sub_cancel_left] at ht
    linarith
  · change dist (x.2-d.2) z ≤ 3*r
    have ht := dist_triangle (x.2-d.2) x.2 z
    rw [dist_eq_norm (x.2-d.2) x.2,sub_eq_add_neg x.2 d.2,add_sub_cancel_left,norm_neg] at ht
    rw [sub_eq_add_neg]
    linarith

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {M p L K : ℝ} {f g : ℝ → Y → ℝ}

theorem Controlled.localPath_continuousOn (hf : Controlled Ω u v M f)
    (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y) :
    ContinuousOn (localPath c f) (Icc (0:ℝ) 1 ×ˢ c.dom) := by
  let T := fun x : SpaceTime n => (x.1,c.param x.2)
  have hT : ContinuousOn T (Icc (0:ℝ) 1 ×ˢ c.dom) :=
    fun x hx => (continuousAt_fst.prodMk ((c.hol _ hx.2).continuousAt.comp
      continuousAt_snd)).continuousWithinAt
  exact (hf.continuousOn hu hv).comp hT (fun _ hx => ⟨hx.1,mem_univ _⟩)

variable [CompactSpace Y]

/-- A strict violation of the weighted comparison is maximal at an
admissible pair in one chart, even if the cover has redundant charts. -/
theorem exists_strip_maximum {I : Type*} [Finite I] (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ) (β : I → Coord n → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, closedBall (z i) (3*r i) ⊆ (c i).dom)
    (hβ : ∀ i, ∀ w ∈ closedBall (z i) (2*r i), ContinuousAt (β i) w)
    (hf : Controlled Ω u v M f) (hg : Controlled Ω u v M g)
    (a b : ℝ) (hp : 0 < p) (hL : 0 < L) (hK : 0 < K)
    (h : ∃ i, ∃ q ∈ stripDomain (z i) (r i) p,
      localPath (c i) (envelope Ω u v) q.1 +
        stripFactor Ω (c i) (β i) p L q.1 q.2 *
          Real.exp (K * localPath (c i) (envelope Ω u v) q.1) <
        pairedValue a b (localPath (c i) f) (localPath (c i) g) q.1 q.2) :
    ∃ i, ∃ q ∈ stripDomain (z i) (r i) p,
      localPath (c i) (envelope Ω u v) q.1 +
        stripFactor Ω (c i) (β i) p L q.1 q.2 *
          Real.exp (K * localPath (c i) (envelope Ω u v) q.1) <
        pairedValue a b (localPath (c i) f) (localPath (c i) g) q.1 q.2 ∧
      ∀ j, ∀ y ∈ stripDomain (z j) (r j) p,
        weightRoot K (stripFactor Ω (c j) (β j) p L y.1 y.2)
          (pairedValue a b (localPath (c j) f) (localPath (c j) g) y.1 y.2) -
            localPath (c j) (envelope Ω u v) y.1 ≤
        weightRoot K (stripFactor Ω (c i) (β i) p L q.1 q.2)
          (pairedValue a b (localPath (c i) f) (localPath (c i) g) q.1 q.2) -
            localPath (c i) (envelope Ω u v) q.1 := by
  let U := fun i (q : SpaceTime n × SpaceTime n) => localPath (c i) (envelope Ω u v) q.1
  let H := fun i (q : SpaceTime n × SpaceTime n) => stripFactor Ω (c i) (β i) p L q.1 q.2
  let F := fun i (q : SpaceTime n × SpaceTime n) =>
    pairedValue a b (localPath (c i) f) (localPath (c i) g) q.1 q.2
  let D := fun i => stripDomain (z i) (r i) p
  have him (i) (q) (hq : q ∈ D i) := stripDomain_images (hr i) (hc i) (x := q.1) (d := q.2) hq
  refine exists_weight_maximum (D := D) (U := U) (H := H) (F := F) hK
    (fun i => stripDomain_compact _ _ _) ?_ ?_ ?_ ?_ h
  · intro i q hq t ht
    have htend : Tendsto Prod.fst (𝓝[D i] q) (𝓝[Icc (0:ℝ) 1 ×ˢ (c i).dom] q.1) :=
      continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun q hq => (him i q hq).1)
    exact htend.eventually
        (envelope_joint_lowerSemicontinuous hu hv (c i) _ (him i q hq).1 t ht)
  · intro i
    have h₁ := (hf.localPath_continuousOn hu hv (c i)).comp
      (s := D i) (continuous_fst.add continuous_snd).continuousOn (fun q hq => (him i q hq).2.1)
    have h₂ := (hg.localPath_continuousOn hu hv (c i)).comp
      (s := D i) (continuous_fst.sub continuous_snd).continuousOn (fun q hq => (him i q hq).2.2)
    have hF : ContinuousOn (F i) (D i) :=
      (continuousOn_const.mul h₁).add (continuousOn_const.mul h₂)
    exact hF.upperSemicontinuousOn
  · intro i q hq
    have hm : ContinuousAt (fun x : SpaceTime n × SpaceTime n =>
        stripMetric Ω (c i) x.1.2 x.2.1 x.2.2) q :=
      ((stripMetric_joint hu.base (c i) (him i q hq).1.2 q.2.1 q.2.2).comp q
        (f := fun x : SpaceTime n × SpaceTime n => (x.2,x.1.2))
        (contDiffAt_snd.prodMk contDiffAt_fst.snd)).continuousAt
    have hb : ContinuousAt (fun x : SpaceTime n × SpaceTime n => β i x.1.2 - x.1.1^2) q :=
      ((hβ i q.1.2 hq.1).comp (f := fun x : SpaceTime n × SpaceTime n => x.1.2)
        (x := q) continuousAt_fst.snd).sub (continuousAt_fst.fst.pow 2)
    have he := Real.continuous_exp.continuousAt.comp hb
    exact (((continuousAt_const (y := L)).mul he).mul
      (hm.sqrt.rpow_const (Or.inr hp.le))).continuousWithinAt
  · exact fun i q _ =>
      mul_nonneg (mul_nonneg hL.le (Real.exp_pos _).le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
