import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open private deltaComposition complexLinearDerivative from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

/-- An overlap map differentiable at the base point agrees locally with the
composition of a parametrization and an inverse patch. -/
theorem overlap_holomorphic (c d : Patch n Y) {z : Coord n} {g : Coord n → Coord n}
    (hz : z ∈ c.dom) (hw : g z ∈ d.dom) (hg : DifferentiableAt ℂ g z)
    (he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) :
    ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x := by
  obtain ⟨r,hr⟩ := d.inverse
  have heq : g =ᶠ[𝓝 z] r ∘ c.param := by
    filter_upwards [he,hg.continuousAt.tendsto (d.openDom.mem_nhds hw)] with x hx hx'
    rw [Function.comp_apply,hx,(hr _ hx').1]
  filter_upwards [he,heq.eventually_nhds,c.openDom.mem_nhds hz,
    hg.continuousAt.tendsto (d.openDom.mem_nhds hw)] with x hx hxe hx' hx''
  have h₁ : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r (c.param x) := by
    rw [hx]
    exact (hr _ hx'').2
  have h₂ : DifferentiableAt ℂ (r ∘ c.param) x :=
    mdifferentiableAt_iff_differentiableAt.mp (h₁.comp x (c.hol x hx'))
  exact h₂.congr_of_eventuallyEq hxe

/-- Naturality of i∂∂̄ for every germ in the overlap law for forms. -/
theorem ddc_overlap (c d : Patch n Y) {z : Coord n} {g : Coord n → Coord n}
    (hz : z ∈ c.dom) (hw : g z ∈ d.dom) (hg : DifferentiableAt ℂ g z)
    (he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x))
    (hu : ContDiffAt ℝ ∞ (u ∘ d.param) (g z)) (a b : Coord n) :
    ddc u c z a b = ddc u d (g z) (fderiv ℝ g z a) (fderiv ℝ g z b) := by
  have hh := overlap_holomorphic c d hz hw hg he
  have hs : ContDiffAt ℝ ∞ g z := contDiffAt_of_eventually_differentiableAt hh
  have heu : u ∘ c.param =ᶠ[𝓝 z] (u ∘ d.param) ∘ g :=
    he.mono fun _ hx => congrArg u hx
  have hδ : delta (u ∘ c.param) z = delta ((u ∘ d.param) ∘ g) z := by
    unfold delta
    rw [heu.fderiv.fderiv_eq]
  change delta (u ∘ c.param) z a b / 2 =
    delta (u ∘ d.param) (g z) (fderiv ℝ g z a) (fderiv ℝ g z b) / 2
  rw [hδ,deltaComposition hs hh hu]

/-- Strict positivity in one coordinate germ implies strict positivity in
any other patch at the same point. -/
theorem positive_on_germ (hΩ : Kahler Ω) (c d : Patch n Y) {z w : Coord n}
    (hz : z ∈ c.dom) (hw : w ∈ d.dom) (he : c.param z = d.param w)
    (hu : ContDiffAt ℝ ∞ (u ∘ d.param) w)
    (hp : ∀ a : Coord n, a ≠ 0 →
      0 < Ω d w a (Complex.I • a) + ddc u d w a (Complex.I • a)) :
    ∀ a : Coord n, a ≠ 0 → 0 < Ω c z a (Complex.I • a) + ddc u c z a (Complex.I • a) := by
  obtain ⟨r,hr,hr'⟩ := patchInverse d
  let g := r ∘ c.param
  have he' : g z = w := by rw [show g z = r (c.param z) from rfl, he, hr w hw]
  have hy : c.param z ∈ d.param '' d.dom := ⟨w,hw,he.symm⟩
  have hg : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.mp
    ((hr' _ hy).2.2.comp z (c.hol z hz))
  have hg' : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) := by
    filter_upwards [(c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)] with x hx
    exact (hr' _ hx).2.1.symm
  subst w
  intro a ha
  have hΩ' := hΩ.2 c d z g hz hw hg hg' a (Complex.I • a)
  have hJ : fderiv ℝ g z (Complex.I • a) = Complex.I • fderiv ℝ g z a :=
    complexLinearDerivative hg a
  have hne : fderiv ℝ g z a ≠ 0 := by
    intro h
    have hpos := ((hΩ.1 c).2.2 z hz).2.2.1 a ha
    rw [hΩ',h,map_zero] at hpos
    exact lt_irrefl _ hpos
  rw [hΩ',ddc_overlap c d hz hw hg hg' hu,hJ]
  exact hp _ hne

theorem positive_on_patch (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (c d : Patch n Y) {z w : Coord n}
    (hz : z ∈ c.dom) (hw : w ∈ d.dom) (he : c.param z = d.param w)
    (hp : ∀ a : Coord n, a ≠ 0 →
      0 < Ω d w a (Complex.I • a) + ddc u d w a (Complex.I • a)) :
    ∀ a : Coord n, a ≠ 0 → 0 < Ω c z a (Complex.I • a) + ddc u c z a (Complex.I • a) :=
  positive_on_germ hΩ c d hz hw he ((hu.2 d).contDiffAt (d.openDom.mem_nhds hw)) hp

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
