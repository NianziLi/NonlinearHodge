import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.KEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A R : Forms n Y} {u v : Y → ℝ}

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport
  family_fixed_smooth from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

/-- Tensor compatibility with coordinate changes, independent of positivity. -/
def Compatible (A : Forms n Y) : Prop :=
  ∀ (c d : Patch n Y) (z : Coord n) (g : Coord n → Coord n),
    z ∈ c.dom → g z ∈ d.dom → DifferentiableAt ℂ g z →
    (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) →
    ∀ a b, A c z a b = A d (g z) (fderiv ℝ g z a) (fderiv ℝ g z b)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma compatible_blend (hA : Compatible A) (hR : Compatible R) (s : ℝ) :
    Compatible (blend A R s) := by
  intro c d z g hz hw hg he a b
  rw [blend_apply,blend_apply,hA c d z g hz hw hg he,hR c d z g hz hw hg he]

omit [CompactSpace Y] [T2Space Y] in
lemma ratio_chart (hΩ : Kahler Ω) (hA : Compatible A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    family_ratio Ω A (c.param z) = volumeCoefficient (A c z) / volumeCoefficient (Ω c z) := by
  let d := Classical.choose (patchCover (n := n) (c.param z))
  have hd : c.param z ∈ chartSet d := Classical.choose_spec (patchCover (n := n) (c.param z))
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hg,hg',he⟩ := transition_data c d hz hd
  have h₀ : Ω c z = frameForm (Ω d (g z)) P := by
    ext a b
    exact hΩ.2 c d z g hz hg hg' he a b
  have h₁ : A c z = frameForm (A d (g z)) P := by
    ext a b
    exact hA c d z g hz hg hg' he a b
  change volumeCoefficient (A d (g z)) / volumeCoefficient (Ω d (g z)) = _
  apply (div_eq_div_iff (family_coeff_pos hΩ d hg).ne' (family_coeff_pos hΩ c hz).ne').mpr
  rw [h₀,h₁,volumeInFrame,volumeInFrame]
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def SmoothForms (F : X → Forms n Y) : Prop :=
  ∀ c : Patch n Y, ContDiffOn ℝ ∞ (fun p : X × Coord n => F p.1 c p.2) (univ ×ˢ c.dom)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma smooth_comp {F : ℝ → Forms n Y} (hF : Regular F) {s : X → ℝ}
    (hs : ContDiff ℝ ∞ s) : SmoothForms (F ∘ s) := by
  intro c
  exact (hF c).comp (((hs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun _ h => ⟨mem_univ _,h.2⟩)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma forms_const (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (hA : Kahler A) :
    SmoothForms (fun _ : X => A) := by
  intro c
  exact (hA.1 c).1.comp contDiffOn_snd (fun _ h => h.2)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma smooth_blend {F G : X → Forms n Y} (hF : SmoothForms F)
    (hG : SmoothForms G) {s : X → ℝ} (hs : ContDiff ℝ ∞ s) :
    SmoothForms (fun x => blend (F x) (G x) (s x)) := by
  intro c
  have h : ContDiffOn ℝ ∞ (fun p : X × Coord n => s p.1) (univ ×ˢ c.dom) :=
    (hs.comp contDiff_fst).contDiffOn
  exact (smooth_mul ((contDiffOn_const (c := 1)).sub h) (hF c)).add (smooth_mul h (hG c))

omit [CompactSpace Y] [T2Space Y] in
lemma smooth_ratio (hΩ : Kahler Ω) {F : X → Forms n Y}
    (hF : SmoothForms F) (hc : ∀ x, Compatible (F x)) :
    SmoothFamily n (fun x => family_ratio Ω (F x)) := by
  intro c
  apply ContDiffOn.congr (f := fun p : X × Coord n =>
    volumeCoefficient (F p.1 c p.2) / volumeCoefficient (Ω c p.2))
  · intro p hp
    have h := (hF c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp)
    have hd := (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hp.2)
    exact (((coeffSmooth _).comp p h).div ((coeffSmooth _).comp p
      (hd.comp p contDiffAt_snd)) (family_coeff_pos hΩ c hp.2).ne').contDiffWithinAt
  · intro p hp
    exact ratio_chart hΩ (hc p.1) c hp.2

def test (Ω A : Forms n Y) (u : Y → ℝ) := ∫ y, family_ratio Ω A y * u y ∂dV Ω

lemma test_smooth (hΩ : Kahler Ω) {F : X → Forms n Y} {f : X → Y → ℝ}
    (hF : SmoothForms F) (hc : ∀ x, Compatible (F x)) (hf : SmoothFamily n f) :
    ContDiff ℝ ∞ (fun x => test Ω (F x) (f x)) :=
  contDiffOn_univ.mp (family_fixed_smooth hΩ isOpen_univ (f := fun x y =>
    family_ratio Ω (F x) y * f x y) (fun c => (smooth_ratio hΩ hF hc c).mul (hf c)))

lemma ratio_cont (hΩ : Kahler Ω) (hA : Kahler A) :
    Continuous (family_ratio Ω A) := by
  have h := weight_cont hΩ hA 1
  unfold weight at h
  rw [blend_one] at h
  exact h

lemma test_eq (hΩ : Kahler Ω) (hA : Kahler A) (hu : Continuous u) :
    test Ω A u = ∫ y, u y ∂volumeOf A := by
  rw [volumeOf_eq_dV hA]
  exact (family_volume_transport hA hΩ hu ((ratio_cont hΩ hA).mul hu) (fun _ => rfl)).symm

/-- Extend the integral defining the energy to a second real parameter
which moves both endpoints towards the same auxiliary form. -/
def deformation (Ω A R : Forms n Y) (u : Y → ℝ) (d : ℝ) :=
  ∫ s in (0:ℝ)..1, test Ω (blend (blend Ω A s) R d) u

theorem deformation_smooth (hΩ : Kahler Ω) (hR : Kahler R)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ) (hU : SmoothAlong (n := n) univ U) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deformation Ω (ρ p.1) R (U p.1) p.2) := by
  let X := (ℝ × ℝ) × ℝ
  let F := fun p : X => blend (blend Ω (ρ p.1.1) p.2) R p.1.2
  let f := fun p : X => U p.1.1
  have ht : ContDiff ℝ ∞ (fun p : X => p.1.1) := contDiff_fst.comp contDiff_fst
  have hF : SmoothForms F :=
    smooth_blend (smooth_blend (forms_const X hΩ) (smooth_comp hr ht) contDiff_snd)
      (forms_const X hR) (contDiff_snd.comp contDiff_fst)
  have hc (p : X) : Compatible (F p) :=
    compatible_blend (compatible_blend hΩ.2 (hρ p.1.1).2 p.2) hR.2 p.1.2
  have hf : SmoothFamily n f := by
    intro c
    exact (hU c).comp (((ht.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ h => ⟨mem_univ _,h.2⟩)
  exact contDiff_parameterIntervalIntegral (fun p : X => test Ω (F p) (f p))
    (test_smooth hΩ hF hc hf) 0 1

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
