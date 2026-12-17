import ComplexFiberBundle.Geometry.Mabuchi.StripWeight
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {K h : ℝ}

theorem weightRoot_lt_iff (hK : 0 < K) (hh : 0 ≤ h) (a b : ℝ) :
    weightRoot K h a < b ↔ a < b + h * Real.exp (K*b) := by
  have he := weightRoot_unique hK hh (a := b + h * Real.exp (K*b)) (g := b) rfl
  simpa only [he] using
    ((weightRoot_mono hK hh).lt_iff_lt (a := a) (b := b + h * Real.exp (K*b)))

variable {X : Type*} [TopologicalSpace X]

/-- Only upper semicontinuity of the trial value is needed. -/
theorem weightRoot_upperSemicontinuousOn {D : Set X} {F H : X → ℝ}
    (hK : 0 < K) (hf : UpperSemicontinuousOn F D) (hh : ContinuousOn H D)
    (hn : ∀ x ∈ D, 0 ≤ H x) :
    UpperSemicontinuousOn (fun x => weightRoot K (H x) (F x)) D := by
  intro x hx b hb
  have h₁ := (weightRoot_lt_iff hK (hn _ hx) _ _).mp hb
  obtain ⟨a,ha,ha'⟩ := exists_between h₁
  have hc : ContinuousWithinAt (fun y => b + H y * Real.exp (K*b)) D x :=
    continuousWithinAt_const.add ((hh x hx).mul continuousWithinAt_const)
  filter_upwards [self_mem_nhdsWithin, hf x hx a ha,
    hc.eventually (lt_mem_nhds ha')] with y hy hy' hy''
  exact (weightRoot_lt_iff hK (hn y hy) _ _).mpr (hy'.trans hy'')

theorem weight_gap_upperSemicontinuousOn {D : Set X} {U F H : X → ℝ}
    (hK : 0 < K) (hu : LowerSemicontinuousOn U D) (hf : UpperSemicontinuousOn F D)
    (hh : ContinuousOn H D) (hn : ∀ x ∈ D, 0 ≤ H x) :
    UpperSemicontinuousOn (fun x => weightRoot K (H x) (F x) - U x) D := by
  have hneg : UpperSemicontinuousOn (fun x => -U x) D := by
    intro x hx b hb
    exact (hu x hx (-b) (by linarith)).mono fun y hy => by linarith
  simpa only [sub_eq_add_neg] using (weightRoot_upperSemicontinuousOn hK hf hh hn).add hneg

/-- A positive violation in any chart gives a maximal positive weighted gap
across all charts. Empty compact chart sets are allowed. -/
theorem exists_weight_maximum {I : Type*} [Finite I] {D : I → Set X} {U F H : I → X → ℝ}
    (hK : 0 < K) (hd : ∀ i, IsCompact (D i))
    (hu : ∀ i, LowerSemicontinuousOn (U i) (D i))
    (hf : ∀ i, UpperSemicontinuousOn (F i) (D i)) (hh : ∀ i, ContinuousOn (H i) (D i))
    (hn : ∀ i, ∀ x ∈ D i, 0 ≤ H i x)
    (hp : ∃ i, ∃ x ∈ D i, U i x + H i x * Real.exp (K * U i x) < F i x) :
    ∃ i, ∃ x ∈ D i, U i x + H i x * Real.exp (K * U i x) < F i x ∧
      ∀ j, ∀ y ∈ D j, weightRoot K (H j y) (F j y) - U j y ≤
        weightRoot K (H i x) (F i x) - U i x := by
  classical
  let V := fun i y => weightRoot K (H i y) (F i y) - U i y
  have hV (i) : UpperSemicontinuousOn (V i) (D i) :=
    weight_gap_upperSemicontinuousOn hK (hu i) (hf i) (hh i) (hn i)
  obtain ⟨i₀,x₀,hx₀,h₀⟩ := hp
  let J := {i // (D i).Nonempty}
  let _ := Fintype.ofFinite J
  choose z hz hmax using fun j : J => (hV j.val).exists_isMaxOn j.property (hd j.val)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j : J => V j.val (z j))
    ⟨⟨i₀,x₀,hx₀⟩,Finset.mem_univ _⟩
  have hle (i) (y) (hy : y ∈ D i) : V i y ≤ V j.val (z j) := by
    let k : J := ⟨i,y,hy⟩
    exact (hmax k hy).trans (hj k (Finset.mem_univ _))
  refine ⟨j.val,z j,hz j,?_,hle⟩
  have hp₀ : 0 < V i₀ x₀ := sub_pos.mpr (lt_of_not_ge fun h =>
    h₀.not_ge ((weightRoot_le_iff hK (hn _ _ hx₀) _ _).mp h))
  have hp' := sub_pos.mp (hp₀.trans_le (hle _ _ hx₀))
  exact lt_of_not_ge fun h => hp'.not_ge ((weightRoot_le_iff hK (hn _ _ (hz j)) _ _).mpr h)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [CompactSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

/-- Joint lower semicontinuity on the closed strip uses affine barriers
at the temporal endpoints and smooth competitors in the interior. -/
theorem envelope_joint_lowerSemicontinuous (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) :
    LowerSemicontinuousOn (localPath c (envelope Ω u v)) (Icc (0 : ℝ) 1 ×ˢ c.dom) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩ b hb
  change t ∈ Icc (0:ℝ) 1 at ht
  change z ∈ c.dom at hz
  change b < envelope Ω u v t (c.param z) at hb
  obtain ⟨M,_,hM⟩ := endpoint_bound hu hv
  suffices h : ∃ a, Subgeodesic Ω u v a ∧ ContinuousAt (localPath c a) (t,z) ∧
      b < localPath c a (t,z) by
    obtain ⟨a,ha,hc,hgt⟩ := h
    filter_upwards [self_mem_nhdsWithin,
      hc.continuousWithinAt.eventually (lt_mem_nhds hgt)] with q hq hq'
    exact lt_of_lt_of_le hq' (ha.le_envelope hq.1 (c.param q.2))
  rcases ht.1.eq_or_lt with he|h₀
  · subst t
    rw [envelope_start hu hv] at hb
    refine ⟨_,left_barrier hu hM,?_,by simpa [localPath] using hb⟩
    have hc := (hu.smooth.2 c).continuousOn.continuousAt (c.openDom.mem_nhds hz)
    change ContinuousAt (fun p : ℝ × Coord n => (u ∘ c.param) p.2 + (-M * p.1 + 0)) (0,z)
    apply ContinuousAt.add
    · have hc' := hc.comp (show ContinuousAt Prod.snd ((0:ℝ),z) from continuousAt_snd)
      exact hc'
    · exact (continuousAt_const.mul continuousAt_fst).add continuousAt_const
  rcases ht.2.eq_or_lt with he|h₁
  · subst t
    rw [envelope_finish hu hv] at hb
    refine ⟨_,right_barrier hv hM,?_,by simpa [localPath] using hb⟩
    have hc := (hv.smooth.2 c).continuousOn.continuousAt (c.openDom.mem_nhds hz)
    change ContinuousAt (fun p : ℝ × Coord n => (v ∘ c.param) p.2 + (M * p.1 + -M)) (1,z)
    apply ContinuousAt.add
    · have hc' := hc.comp (show ContinuousAt Prod.snd ((1:ℝ),z) from continuousAt_snd)
      exact hc'
    · exact (continuousAt_const.mul continuousAt_fst).add continuousAt_const
  obtain ⟨_,⟨a,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup (values_nonempty hu hv t (c.param z)) hb
  exact ⟨a,ha,(ha.smooth c).continuousOn.continuousAt
    ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨⟨h₀,h₁⟩,hz⟩),h⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
