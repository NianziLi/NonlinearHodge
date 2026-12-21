import NonlinearBKNMorphism.Analysis.Schwarz.CorrectedEnergy
import NonlinearBKNMorphism.Analysis.Schwarz.ParallelVariation
import NonlinearBKNMorphism.Analysis.Schwarz.VariationEnds
import NonlinearBKNMorphism.Analysis.Schwarz.RawPathEnergy
import NonlinearBKNMorphism.Analysis.Schwarz.VariationBound

/-!
# Holomorphic variations of a constant-speed chart segment

The parallel frame starts at the prescribed terminal frame. Multiplying
it by time gives a variation field whose covariant derivative is precisely
that parallel frame. The endpoint correction changes no first variations.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff Manifold Interval

namespace NonlinearBKNMorphism.Schwarz

open ChernLu.Normal Bochner NonlinearHodge.PaperGeometry Sections

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)


def ricciTraceBound (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] (μ : ℝ) : ℝ :=
  (4 * (Module.finrank ℂ B : ℝ) + 2 * |μ|) * 2

variable {μ a b D : ℝ} {c : ℝ → Model B} {Z : (Index B) → ℂ → Model B} (s : S)

private theorem corrected_estimate
    (hb : cotangentBound Ω hΩ μ) (hd : Subfibrations.ClosedTwo Ω)
    (ha : 0 ≤ a) (hab : a < b) (hb' : b ≤ 1) (hd₀ : 0 ≤ D) (hd₁ : D ≤ 1)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t)
    (ht : ∀ t ∈ Icc a b, (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target)
    (hv : ∀ t ∈ Icc a b, density (rawMetric Ω hΩ s) c t = D^2)
    (hz : ∀ i, ContDiffAt ℂ ∞ (Z i) 0) (he : ∀ i, Z i 0 = c b)
    (P : (Index B) → ℝ → Model B)
    (hw : ∀ i j t, t ∈ Icc a b →
      inner ℂ (rawMetric Ω hΩ s (c t) (P i t)) (P j t) = if i = j then 1 else 0)
    (hP : ∀ i t, t ∈ Icc a b → ContDiffAt ℝ ∞ (P i) t ∧
      HasDerivAt (P i) (-(chernSymbol (rawMetric Ω hΩ s) (c t) (deriv c t) (P i t))) t)
    (hZ : ∀ i, deriv (Z i) 0 = (b:ℂ) • P i b) :
    let W := fun i (t : ℝ) => (t:ℂ) • P i t
    let F := fun (i : (Index B) × Bool) (r : ℝ) =>
      variedEnergy (rawMetric Ω hΩ s) a b c (W i.1) (Z i.1) (parameter i.2 r)
    (∀ i, ContDiffAt ℝ 2 (F i) 0) ∧
      (∑ i, deriv (deriv (F i)) 0) ≤ (b-a) * ricciTraceBound B μ := by
  let W := fun i (t : ℝ) => (t:ℂ) • P i t
  have hW (i t) (ht' : t ∈ Icc a b) := parallel_variation
    (hP i t ht').1 (hP i t ht').2
  refine variedEnergy_trace (W := W) hab.le hc (fun i t h => (hW i t h).1)
    (fun t h => rawMetric_smooth Ω hΩ s (ht t h)) hz he ?_
  intro t h
  let γ := fun i z => variedPath a b c (W i) (Z i) z t
  let u := fun i z => variedSpeed a b c (W i) (Z i) z t
  have hγ i := variedPath_hol (W := W i) a c (hz i) (hZ i) t
  have hu i := variedSpeed_hol (W := W i) a c (hz i) (hZ i) t
  have hn : Fintype.card (Index B) = Module.finrank ℂ B := Fintype.card_fin _
  have hh := variation_bound Ω hΩ hb hd s (ht t h) hn (fun i => P i t)
    (fun i j => hw i j t h) (show t ∈ Icc (0:ℝ) 1 from ⟨ha.trans h.1,h.2.trans hb'⟩)
    (deriv c t) γ u
    (fun i => (hγ i).1.of_le (by simp)) (fun i => (hu i).1.of_le (by simp))
    (fun i => variedPath_zero _ _ (he i) _) (fun i => variedSpeed_zero _ _ (he i) _)
    (fun i => (hγ i).2)
    (fun i => by
      change deriv (fun z => variedSpeed a b c (W i) (Z i) z t) 0 + _ = _
      rw [(hu i).2]
      exact (hW i t h).2)
  refine hh.trans ?_
  unfold ricciTraceBound
  rw [hn,← show density (rawMetric Ω hΩ s) c t =
    (inner ℂ (rawMetric Ω hΩ s (c t) (deriv c t)) (deriv c t)).re from rfl,hv t h]
  exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ hd₀ hd₁ 2]) (by positivity)

variable [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℂ,B) ∞ S]
  [T3Space S] [ConnectedSpace S]

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

private theorem corrected_bound {Z : ℂ → S} {q : S} (hq : q ∈ (chartAt B s).source)
    (hab : a < b) (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t)
    (ht : ∀ t ∈ Icc a b, (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target)
    (W : ℝ → Model B) (hw : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ W t)
    (hz : ContDiffAt ℂ ∞ (position Ω hΩ s ∘ Z) 0)
    (he : (position Ω hΩ s ∘ Z) 0 = c b) (he₀ : Z 0 = q) (hZ : ContinuousAt Z 0) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    ∀ᶠ z in 𝓝 (0:ℂ), dist ((chartAt B s).symm ((unitary Ω hΩ s).symm (c a + z • W a))) (Z z) ^ 2 ≤
      (b-a) * variedEnergy (rawMetric Ω hΩ s) a b c W (position Ω hΩ s ∘ Z) z := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  let e := chartAt B s
  let f := position Ω hΩ s ∘ Z
  let u := variedPath a b c W f
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), ∀ t ∈ Icc a b, (unitary Ω hΩ s).symm (u z t) ∈ e.target := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht'
    have hv : ContinuousAt (fun p : ℂ × ℝ => (unitary Ω hΩ s).symm (u p.1 p.2)) (0,t) :=
      (unitary Ω hΩ s).symm.continuous.continuousAt.comp
        (variedPath_joint a b (hc t ht') (hw t ht') hz).continuousAt
    exact hv.eventually (e.open_target.eventually_mem (by
      change (unitary Ω hΩ s).symm (variedPath a b c W f 0 t) ∈ e.target
      rw [variedPath_zero _ _ he]
      exact ht _ ht'))
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), Z z ∈ e.source := by
    apply hZ.eventually
    exact e.open_source.eventually_mem (by rw [he₀]; exact hq)
  filter_upwards [hu,hs] with z h₁ h₂
  let x := e.symm ((unitary Ω hΩ s).symm (u z a))
  have hx : x ∈ e.source := e.map_target (h₁ _ (left_mem_Icc.mpr hab.le))
  have hl : u z a = position Ω hΩ s x := by
    change u z a = unitary Ω hΩ s (e (e.symm ((unitary Ω hΩ s).symm (u z a))))
    rw [e.right_inv (h₁ _ (left_mem_Icc.mpr hab.le)),ContinuousLinearEquiv.apply_symm_apply]
  have hr : u z b = position Ω hΩ s (Z z) := variedPath_final hab _ _ _ _
  have hh := raw_path_energy_bound Ω hΩ s hx h₂ hab hl hr
    (fun t h => ⟨variedPath_smooth _ _ (hc t h) (hw t h) _ _,h₁ _ h⟩)
  have hxo : x = e.symm ((unitary Ω hΩ s).symm (c a + z • W a)) := by
    unfold x u
    rw [variedPath_initial]
  have hi : EqOn (density (rawMetric Ω hΩ s) (u z)) (variedDensity (rawMetric Ω hΩ s) a b c W f z) [[a,b]] := by
    rw [uIcc_of_le hab.le]
    intro t h
    unfold density u variedDensity
    rw [variedPath_deriv a b (hc t h |>.differentiableAt (by simp))
      (hw t h |>.differentiableAt (by simp))]
  rw [hxo,intervalIntegral.integral_congr hi] at hh
  exact hh

/-- On one regular chart segment the parallel fields and the corrected
endpoint variation give a comparison that can be composed at every join. -/
theorem raw_variation_step
    (hb : cotangentBound Ω hΩ μ) (hd : Subfibrations.ClosedTwo Ω)
    {p q : S} (hp : p ∈ (chartAt B s).source) (hq : q ∈ (chartAt B s).source)
    (ha : 0 ≤ a) (hab : a < b) (hb' : b ≤ 1) (hd₀ : 0 ≤ D) (hd₁ : D ≤ 1)
    (h₀ : c a = position Ω hΩ s p) (h₁ : c b = position Ω hΩ s q)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t ∧
      (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target ∧ density (rawMetric Ω hΩ s) c t = D^2) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    VariationStep (VariationEnds Ω hΩ) D (ricciTraceBound B μ) a b p q := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  intro Z hZ
  let f := fun i => position Ω hΩ s ∘ Z i
  have hz (i) : ContDiffAt ℂ ∞ (f i) 0 := hZ.smooth s hq i
  obtain ⟨hz₀,hz₁,_,w,hw,hw'⟩ := (variationEnds_iff Ω hΩ s hq).mp hZ
  have he (i) : f i 0 = c b := by rw [h₁]; exact congrArg (position Ω hΩ s) (hz₀ i)
  have hs (t) (h : t ∈ Icc a b) := (hc t h).1
  have ht (t) (h : t ∈ Icc a b) := (hc t h).2.1
  have hv (t) (h : t ∈ Icc a b) := (hc t h).2.2
  obtain ⟨P,hP,hP',hP''⟩ := raw_parallel_frame Ω hΩ s hs ht hab.le w
    (by rw [h₁]; exact hw)
  let W := fun i (t : ℝ) => (t:ℂ) • P i t
  have hW (i t) (h : t ∈ Icc a b) : ContDiffAt ℝ ∞ (W i) t :=
    (parallel_variation (hP' i t h).1 (hP' i t h).2).1
  have hw₀ : ∀ i j, inner ℂ (rawMetric Ω hΩ s (position Ω hΩ s p) (P i a)) (P j a) =
      if i = j then 1 else 0 := by
    rw [← h₀]
    exact fun i j => hP'' i j a (left_mem_Icc.mpr hab.le)
  have hY := linear_variationEnds Ω hΩ s hp a (fun i => P i a) hw₀
  rw [← h₀] at hY
  have hu := corrected_estimate Ω hΩ s hb hd ha hab hb' hd₀ hd₁ hs ht hv hz he P hP'' hP'
    (fun i => by rw [hP]; exact hw' i)
  refine ⟨_,hY,fun i r => variedEnergy (rawMetric Ω hΩ s) a b c (W i.1) (f i.1) (parameter i.2 r),
    fun i => ⟨?_,hu.1 i,?_⟩,hu.2⟩
  · simp only [parameter_zero]
    exact variedEnergy_zero hab.le _ (he _) hv
  · have hl : Tendsto (parameter i.2) (𝓝 0) (𝓝 0) := by
      simpa only [parameter_zero] using (parameter_continuous i.2).tendsto 0
    exact hl.eventually (corrected_bound Ω hΩ s hq hab hs ht (W i.1) (hW i.1)
      (hz i.1) (he i.1) (hz₀ i.1) (hz₁ i.1).self_of_nhds.continuousAt)

end NonlinearBKNMorphism.Schwarz

