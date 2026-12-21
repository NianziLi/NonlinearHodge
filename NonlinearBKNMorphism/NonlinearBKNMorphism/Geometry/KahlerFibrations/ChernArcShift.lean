import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernArcVariation
noncomputable section
open Filter Set MeasureTheory
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {om : Forms n Y} {H : LineAtlas n Y ι}
  {F : HolFlow n Y} {f : ι → Y → ℝ}

def Arc.Valid (p : Arc H) (F : HolFlow n Y) (t : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, (F.φ t).e (p.point s) ∈ chartSet p.c ∩ H.U p.i

theorem Arc.valid_near (p : Arc H) (F : HolFlow n Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), p.Valid F t := by
  let G : ℝ × ℝ → Y := fun q => (F.φ q.1).e (p.point q.2)
  let U := G ⁻¹' (chartSet p.c ∩ H.U p.i)
  have hh : ({(0:ℝ)} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ interior U := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    change t = 0 at ht
    subst t
    have hx : ContinuousAt p.point s :=
      (p.c.hol _ (p.inside _ hs)).continuousAt.comp (p.smooth _ hs).continuousAt
    have hp : ContinuousAt (fun u : ℝ × ℝ => (u.1,p.point u.2)) (0,s) := by
      apply ContinuousAt.prodMk continuousAt_fst
      exact hx.comp (x := ((0:ℝ),s)) (f := Prod.snd) continuousAt_snd
    have hc : ContinuousAt G (0,s) := F.continuous.continuousAt.comp
      (f := fun u : ℝ × ℝ => (u.1,p.point u.2)) hp
    have hu : G (0,s) ∈ chartSet p.c ∩ H.U p.i := by
      simp only [G,F.zero]
      exact ⟨⟨_,p.inside _ hs,rfl⟩,p.frame _ hs⟩
    exact mem_interior_iff_mem_nhds.mpr
      (hc ((p.c.openImage.inter (H.isOpen _)).mem_nhds hu))
  obtain ⟨V,W,hv,_,hv',hw,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hh
  filter_upwards [hv.mem_nhds (hv' (mem_singleton (0:ℝ)))] with t ht s hs
  change (t,s) ∈ U
  exact interior_subset (hsub (show (t,s) ∈ V ×ˢ W from ⟨ht,hw hs⟩))

theorem Arc.moved_smooth (p : Arc H) {t : ℝ} (ht : p.Valid F t)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ (p.moved F t) s := by
  have h := F.smooth p.c p.c t (p.z s) (p.inside s hs) (ht s hs).1
  have h₁ := h.comp s ((contDiffAt_const (c := t)).prodMk (p.smooth _ hs))
  exact h₁

theorem Arc.moved_position (p : Arc H) {t : ℝ} (ht : p.Valid F t)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.moved F t s ∈ p.c.dom ∧ p.c.param (p.moved F t s) ∈ H.U p.i := by
  have h := readSpec p.c (ht s hs).1
  exact ⟨h.1,h.2.1.symm ▸ (ht s hs).2⟩

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
variable {L : ℝ → ι → ι → Y → ℂ}

theorem Arc.phase_local (p : Arc H) (hf : Metric H f)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) {t : ℝ} (ht : p.Valid F t)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ b : ℝ → ℝ, HasDerivAt b
      (along (f p.i ∘ p.c.param) p.z s - along (f p.i ∘ p.c.param) (p.moved F t) s) s ∧
      (fun r => relative F L f p.i (p.point r) t) =ᶠ[𝓝 s] rot ∘ b := by
  have hx := p.inside s hs
  obtain ⟨b,hb,hv,hd⟩ := (hL t).2.2 p.i p.i p.c _ hx (p.frame s hs) (ht s hs).2
  have hz := (p.smooth s hs).differentiableAt (by simp)
  have he := connection_base_change hf p.i (move (F.φ t) p.c) p.c
    (p.z s) hx (ht s hs).2 (ht s hs).1 (deriv p.z s) 0
  have hh : DifferentiableAt ℝ (motion F p.c t) (p.z s) :=
    (transition_data (move (F.φ t) p.c) p.c (z := p.z s) hx
      (ht s hs).1).2.1.restrictScalars ℝ
  have hg : deriv (p.moved F t) s = fderiv ℝ (motion F p.c t) (p.z s) (deriv p.z s) :=
    (hh.hasFDerivAt.comp_hasDerivAt s hz.hasDerivAt).deriv
  have he' : connection (f p.i ∘ p.c.param) (p.moved F t s) (deriv (p.moved F t) s) 0 =
      connection (f p.i ∘ (move (F.φ t) p.c).param) (p.z s) (deriv p.z s) 0 := by
    rw [hg]
    exact he
  refine ⟨b ∘ p.z,?_,?_⟩
  · refine ((hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      hz.hasDerivAt).congr_deriv ?_
    unfold along
    rw [he']
    have hv' := hd (deriv p.z s) 0
    unfold connection at hv' ⊢
    linarith only [hv']
  · filter_upwards [hz.continuousAt.tendsto.eventually hv] with r hr
    exact angular_ratio _ _ _ _ (hr 0)


theorem Arc.phase_change (p : Arc H) (hf : Metric H f)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) {t : ℝ} (ht : p.Valid F t) :
    relative F L f p.i (p.point 1) t =
      relative F L f p.i (p.point 0) t * rot (p.line f F 0 - p.line f F t) := by
  let g := f p.i ∘ p.c.param
  let A := along g p.z
  let B := along g (p.moved F t)
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ A s :=
    along_smooth (hf.1 p.i p.c _ (p.inside _ hs) (p.frame _ hs)) (p.smooth _ hs)
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ B s :=
    along_smooth (hf.1 p.i p.c _ (p.moved_position ht hs).1 (p.moved_position ht hs).2)
      (p.moved_smooth ht hs)
  have hi : IntervalIntegrable A volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => (ha s hs).continuousAt.continuousWithinAt
  have hj : IntervalIntegrable B volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => (hb s hs).continuousAt.continuousWithinAt
  have h := integrate_phase (R := fun r => relative F L f p.i (p.point r) t)
    (D := fun s => A s - B s) (fun s hs => (ha s hs).sub (hb s hs))
    (p.phase_local hf hL ht)
  rw [intervalIntegral.integral_sub hi hj] at h
  rw [p.still]
  exact h

theorem Arc.phase_velocity (p : Arc H) (hf : Metric H f) (hω : ChernEquals H om f)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) :
    Shift (corrected H F f L (p.point 0)) (corrected H F f L (p.point 1))
      (-p.period om F) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h : Shift (relative F L f p.i (p.point 0)) (relative F L f p.i (p.point 1))
      (-(p.period om F + speed F f p.i p.c (p.z 1) - speed F f p.i p.c (p.z 0))) :=
    ⟨fun t => p.line f F 0 - p.line f F t,sub_self _,(p.variation F hf hω).const_sub _,
      (p.valid_near F).mono fun _ ht => p.phase_change hf hL ht⟩
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    corrected_shift hf hL p.c (p.inside s hs) p.i (p.frame s hs)
  have hg := ((hh 0 h₀).symm.trans h).trans (hh 1 h₁)
  rw [show -speed F f p.i p.c (p.z 0) +
      -(p.period om F + speed F f p.i p.c (p.z 1) - speed F f p.i p.c (p.z 0)) +
        speed F f p.i p.c (p.z 1) = -p.period om F by ring] at hg
  exact hg
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
