import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere

namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {u v : Y → ℝ}

/-- The factor one half converts the real ddᶜ in the deformation
operator to the convention i∂∂̄ used in PotentialClass. -/
def AM (Ω : Forms n Y) (u : Y → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ y, u y ∂volumeOf (deformed Ω (s / 2) u)

lemma smooth_mul {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X}
    {u : X → ℝ} {f : X → E} (hu : ContDiffOn ℝ ∞ u s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => u z • f z) s := hu.smul hf

lemma smooth_mul_at {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : X}
    {u : X → ℝ} {f : X → E} (hu : ContDiffAt ℝ ∞ u z) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun z => u z • f z) z := hu.smul hf

def blend (Ω A : Forms n Y) (s : ℝ) : Forms n Y := fun c z => (1 - s) • Ω c z + s • A c z

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_apply (Ω A : Forms n Y) (s : ℝ) (c : Patch n Y) (z a b : Coord n) :
    blend Ω A s c z a b = (1 - s) * Ω c z a b + s * A c z a b := rfl

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_eq (hΩ : Kahler Ω) (hA : Kahler A)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (s : ℝ) : blend Ω A s = deformed Ω (s/2) u := by
  funext c z
  by_cases hz : z ∈ c.dom
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rw [blend_apply,he c z hz,deformed,indicator_of_mem hz]
    change _ = Ω c z a b + s / 2 * delta (u ∘ c.param) z a b
    rw [delta_apply,ddc]
    ring
  · rw [deformed,indicator_of_notMem hz,blend,(hΩ.1 c).2.1 z hz,(hA.1 c).2.1 z hz]
    ext a b
    change (1-s)*0+s*0=(0:ℝ)
    ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem blend_kahler (hΩ : Kahler Ω) (hA : Kahler A)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Kahler (blend Ω A s) := by
  constructor
  · intro c
    obtain ⟨hΩc,hΩz,hΩp⟩ := hΩ.1 c
    obtain ⟨hAc,hAz,hAp⟩ := hA.1 c
    refine ⟨(smooth_mul (contDiffOn_const (c := 1-s)) hΩc).add
      (smooth_mul (contDiffOn_const (c := s)) hAc),?_,?_⟩
    · intro z hz
      ext a b
      rw [blend_apply,hΩz z hz,hAz z hz]
      change (1-s)*0+s*0=(0:ℝ)
      ring
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hΩp z hz
    obtain ⟨k₁,k₂,k₃,k₄⟩ := hAp z hz
    refine ⟨fun a => by rw [blend_apply,h₁,k₁];ring,
      fun a b => by rw [blend_apply,blend_apply,h₂,k₂],?_,?_⟩
    · intro a ha
      rw [blend_apply]
      rcases eq_or_lt_of_le hs.1 with e|e
      · rw [← e];simpa using h₃ a ha
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (h₃ a ha).le)
        (mul_pos e (k₃ a ha))
    · intro a b d
      have dp := ((hΩc.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
      have dq := ((hAc.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
      have dh : fderiv ℝ (blend Ω A s c) z =
          (1-s) • fderiv ℝ (Ω c) z + s • fderiv ℝ (A c) z :=
        ((dp.const_smul (1-s)).add (dq.const_smul s)).fderiv
      rw [dh]
      simp only [add_apply,smul_apply,smul_eq_mul]
      linear_combination (1-s) * h₄ a b d + s * k₄ a b d
  · intro c d z g hz hw hdiff he a b
    rw [blend_apply,blend_apply,hΩ.2 c d z g hz hw hdiff he,hA.2 c d z g hz hw hdiff he]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_zero (Ω A : Forms n Y) : blend Ω A 0 = Ω := by
  funext c z
  ext a b
  rw [blend_apply]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_one (Ω A : Forms n Y) : blend Ω A 1 = A := by
  funext c z
  ext a b
  rw [blend_apply]
  ring

open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport familyIntegral
  family_inCharts family_slice family_fixed_smooth from
  ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

/-- Polynomial continuation of the density ratio, also at parameters
where the straight interpolant may cease to be positive. -/
def weight (Ω A : Forms n Y) (s : ℝ) (y : Y) := family_ratio Ω (blend Ω A s) y

omit [CompactSpace Y] [T2Space Y] in
lemma weight_chart (hΩ : Kahler Ω) (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (s : ℝ) :
    weight Ω A s (c.param z) = volumeCoefficient (blend Ω A s c z) / volumeCoefficient (Ω c z) := by
  let d := Classical.choose (patchCover (n := n) (c.param z))
  have hd : c.param z ∈ chartSet d := Classical.choose_spec (patchCover (n := n) (c.param z))
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hg,hg',he⟩ := transition_data c d hz hd
  have h₀ : Ω c z = frameForm (Ω d (g z)) P := by
    ext a b
    exact hΩ.2 c d z g hz hg hg' he a b
  have h₁ : blend Ω A s c z = frameForm (blend Ω A s d (g z)) P := by
    ext a b
    change blend Ω A s c z a b = blend Ω A s d (g z) (P a) (P b)
    rw [blend_apply,blend_apply,hΩ.2 c d z g hz hg hg' he,hA.2 c d z g hz hg hg' he]
  change volumeCoefficient (blend Ω A s d (g z)) / volumeCoefficient (Ω d (g z)) = _
  apply (div_eq_div_iff (family_coeff_pos hΩ d hg).ne' (family_coeff_pos hΩ c hz).ne').mpr
  rw [h₀,h₁,volumeInFrame,volumeInFrame]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
