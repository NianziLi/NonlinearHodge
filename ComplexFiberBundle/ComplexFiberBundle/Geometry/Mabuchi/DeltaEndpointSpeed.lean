import ComplexFiberBundle.Geometry.Mabuchi.DeltaContact
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection WeakGeodesic OrbitMinimum
namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

omit [CompactSpace Y] [T2Space Y] in
theorem alongContinuous (hU : SmoothAlong (n := n) univ U) :
    Continuous (fun p : ℝ × Y => U p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨c,hc⟩ := patchCover (n := n) p.2
  let f := fun q : ℝ × Y => (q.1,reader c q.2)
  have hf : ContinuousAt f p :=
    continuousAt_fst.prodMk_nhds ((readSpec c hc).2.2.continuousAt.comp continuousAt_snd)
  have hu : ContinuousAt (localPath c U) (f p) :=
    ((hU c).contDiffAt (prod_mem_nhds univ_mem (c.openDom.mem_nhds (readSpec c hc).1))).continuousAt
  apply (hu.comp hf).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (c.openImage.mem_nhds hc)] with q hq
  exact congrArg (U q.1) (readSpec c hq).2.1.symm

/-- Comparison with an endpoint potential plus a quadratic polynomial.
The smallness requirement concerns only the fixed endpoint density. -/
theorem delta_barrier (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {δ e m b : ℝ} (hs : ∀ y, δ < 2 * volumeRatio Ω (ρ e) y)
    (hδ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, stripSpeed ρ U t y * volumeRatio Ω (ρ t) y = δ)
    (h₀ : ∀ y, 0 ≤ lowerDifference U e m b 0 y)
    (h₁ : ∀ y, 0 ≤ lowerDifference U e m b 1 y) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ lowerDifference U e m b s x := by
  intro s hs' x
  let F := fun q : ℝ × Y => lowerDifference U e m b q.1 q.2
  have hc : Continuous F :=
    ((alongContinuous hU).sub ((smoothSlice hU (t := e) univ_mem).1.comp continuous_snd)).sub
      (((continuous_const.mul continuous_fst).add continuous_const).add
        (continuous_fst.mul continuous_fst))
  let S := Icc (0:ℝ) 1 ×ˢ (univ : Set Y)
  have hk : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hmem : (s,x) ∈ S := ⟨hs',mem_univ x⟩
  obtain ⟨⟨t,y⟩,ht,hm⟩ := hk.exists_isMinOn ⟨_,hmem⟩ hc.continuousOn
  apply le_trans _ (hm hmem)
  change 0 ≤ lowerDifference U e m b t y
  rcases (show 0 ≤ t from ht.1.1).eq_or_lt with h|hl
  · rw [← h]
    exact h₀ y
  rcases (show t ≤ 1 from ht.1.2).eq_or_lt with h|hr
  · rw [h]
    exact h₁ y
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨hl,hr⟩
  obtain ⟨hacc,hvol⟩ := contact_volume hΩ hU hρ he hi (e := e) (m := m) (b := b) y
    (fun r hr' z => hm (show (r,z) ∈ S from ⟨hr',mem_univ z⟩))
  have hpos := (volumeRatio_volumeOf hΩ (hρ e)).2.1 y
  have hle : 2 * volumeRatio Ω (ρ e) y ≤ δ :=
    (mul_le_mul hacc hvol hpos.le (le_trans (by norm_num) hacc)).trans_eq (hδ t hi y)
  exact False.elim ((hs y).not_ge hle)

open private directionRegular timeDirection from ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem alongVelocity (hU : SmoothAlong (n := n) univ U) :
    SmoothAlong (n := n) univ (timePotential U) := by
  intro c
  have he := (show IsOpen (univ : Set ℝ) from isOpen_univ).prod c.openDom
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n => fderiv ℝ (localPath c U) p (1,0))
  · intro p hp
    exact (directionRegular (F := localPath c U)
      ((hU c).contDiffAt (he.mem_nhds hp)) (1,0)).contDiffWithinAt
  · intro p hp
    exact (timeDirection (F := localPath c U)
      ((hU c).contDiffAt (he.mem_nhds hp))).deriv

theorem delta_subgeodesic (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {δ : ℝ} (hd : 0 < δ)
    (hδ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, stripSpeed ρ U t y * volumeRatio Ω (ρ t) y = δ) :
    Subgeodesic Ω (U 0) (U 1) U := by
  have hp (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (y : Y) : 0 ≤ stripSpeed ρ U t y := by
    exact (nonneg_of_mul_nonneg_left (hd.le.trans_eq (hδ t ht y).symm)
      ((volumeRatio_volumeOf hΩ (hρ t)).2.1 y))
  refine ⟨fun _ => le_rfl,fun _ => le_rfl,?_,fun c =>
    (hU c).mono (Set.prod_mono (subset_univ _) (Subset.refl _)),?_⟩
  · intro y
    have hd' : Differentiable ℝ (fun t => U t y) :=
      fun t => (timeAt hU (t := t) univ_mem y).differentiableAt
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hd'.continuous.continuousOn
      hd'.differentiableOn
    · exact fun t _ => (timeAt (alongVelocity hU) (t := t) univ_mem y).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
    have h := stripSpeed_lower hU hρ c hz t 1 0 0
    change 0 ≤ timePotential (timePotential U) t (c.param z)
    exact (hp t ht _).trans (by simpa using h)
  · rintro c ⟨t,z⟩ ⟨ht,hz⟩ r s w
    have hm := (mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg s)) (hp t ht (c.param z))).trans
      (stripSpeed_lower hU hρ c hz t r s w)
    rw [← stripPair hU he c hz] at hm
    exact hm


/-- A positive allowed size independent of the intermediate metrics. -/
theorem delta_threshold {A B : Forms n Y} (hΩ : Kahler Ω) (hA : Kahler A) (hB : Kahler B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, ε ≤ 2 * volumeRatio Ω A y ∧ ε ≤ 2 * volumeRatio Ω B y := by
  by_cases hn : Nonempty Y
  · let f := fun y => min (2 * volumeRatio Ω A y) (2 * volumeRatio Ω B y)
    have ha := volumeRatio_volumeOf hΩ hA
    have hb := volumeRatio_volumeOf hΩ hB
    have hc : Continuous f :=
      (continuous_const.mul ha.1.1).min (continuous_const.mul hb.1.1)
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn
      (show (univ : Set Y).Nonempty from ⟨hn.some,mem_univ _⟩) hc.continuousOn
    refine ⟨f x,lt_min (mul_pos (by norm_num) (ha.2.1 x))
      (mul_pos (by norm_num) (hb.2.1 x)),fun y => ?_⟩
    exact le_min_iff.mp (hx (mem_univ y))
  · exact ⟨1,zero_lt_one,fun y => (hn ⟨y⟩).elim⟩

private theorem boundary_deriv (hU : SmoothAlong (n := n) univ U) (y : Y) {e s m b : ℝ}
    (he : e ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hmin : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ lowerDifference U e m b r y)
    (hzero : lowerDifference U e m b e y = 0) :
    0 ≤ (s-e) * (timePotential U e y - (m + (1*e+e*1))) := by
  let F := fun t => lowerDifference U e m b t y
  have hf : IsLocalMinOn F (Icc 0 1) e :=
    (show IsMinOn F (Icc 0 1) e from fun r hr => hzero.trans_le (hmin r hr)).isLocalMinOn
  have hd := hasDerivAt_id' e
  have hp : HasDerivAt F (timePotential U e y - (m + (1*e+e*1))) e := by
    have hd' := ((timeAt hU (t := e) univ_mem y).sub_const (U e y)).sub
      (((hd.const_mul m).add_const b).add (hd.mul hd))
    simp only [mul_one] at hd' ⊢
    exact hd'
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (0:ℝ) 1).segment_subset he hs)
  exact hf.hasFDerivWithinAt_nonneg hp.hasFDerivAt.hasFDerivWithinAt hc

/-- Endpoint bounds for the actual time derivatives. The two lower
barriers are the endpoint potentials plus quadratic functions of time. -/
theorem delta_speed (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {M δ : ℝ} (hM : ∀ y, |U 1 y - U 0 y| ≤ M) (hd : 0 < δ)
    (hs : ∀ y, δ < 2 * volumeRatio Ω (ρ 0) y ∧ δ < 2 * volumeRatio Ω (ρ 1) y)
    (hδ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, (timePotential (timePotential U) t y -
        (1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (timePotential U t) y) *
        volumeRatio Ω (ρ t) y = δ) :
    Subgeodesic Ω (U 0) (U 1) U ∧
      ∀ y, |timePotential U 0 y| ≤ M+1 ∧ |timePotential U 1 y| ≤ M+1 := by
  have hsub := delta_subgeodesic hΩ hU hρ he hd hδ
  have hlo := delta_barrier hΩ hU hρ he (δ := δ) (e := 0) (m := -M-1) (b := 0)
    (fun y => (hs y).1) hδ (fun y => by simp [lowerDifference])
    (fun y => by unfold lowerDifference; linarith only [(abs_le.mp (hM y)).1])
  have hhi := delta_barrier hΩ hU hρ he (δ := δ) (e := 1) (m := M-1) (b := -M)
    (fun y => (hs y).2) hδ (fun y => by unfold lowerDifference; linarith only [(abs_le.mp (hM y)).2])
    (fun y => by unfold lowerDifference; linarith)
  refine ⟨hsub,fun y => ?_⟩
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have h₀ := boundary_deriv hU y (m := -M-1) (b := 0) h0 h1
    (fun t ht => hlo t ht y) (by simp [lowerDifference])
  have h₁ := boundary_deriv hU y (m := M-1) (b := -M) h1 h0
    (fun t ht => hhi t ht y) (by unfold lowerDifference; ring)
  have h₂ := (hsub.convex y).deriv_le_slope h0 h1 zero_lt_one
    (timeAt hU (t := 0) univ_mem y).differentiableAt
  have h₃ := (hsub.convex y).slope_le_deriv h0 h1 zero_lt_one
    (timeAt hU (t := 1) univ_mem y).differentiableAt
  rw [slope_def_field,(timeAt hU (t := 0) univ_mem y).deriv] at h₂
  rw [slope_def_field,(timeAt hU (t := 1) univ_mem y).deriv] at h₃
  simp only [sub_zero,div_one] at h₂ h₃
  obtain ⟨hb,hc⟩ := abs_le.mp (hM y)
  exact ⟨abs_le.mpr ⟨by linarith only [h₀],by linarith only [h₂,hc]⟩,
    abs_le.mpr ⟨by linarith only [h₃,hb],by linarith only [h₁]⟩⟩

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
