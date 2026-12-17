import ComplexFiberBundle.Geometry.Mabuchi.StripCompactChoice
import ComplexFiberBundle.Geometry.Mabuchi.StripQuadratic
import ComplexFiberBundle.Geometry.Mabuchi.StripPaste

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

variable [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- A lower support with a second derivative at contact cannot have
strictly positive mixed form. No regularity of the envelope is used. -/
theorem envelope_lower_jet (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {p : ℝ × Coord n} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) {F : ℝ × Coord n → ℝ}
    (hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q)
    (hx : DifferentiableAt ℝ (fderiv ℝ F) p)
    (htest : IsLocalMax (F - localPath c (envelope Ω u v)) p) :
    ¬ StrictMixed Ω c F p := by
  intro hstrict
  obtain ⟨r,Q,hr,hdom,hQ,he,hm,hbd⟩ :=
    strip_quadratic hu.base hp hd hx htest hstrict
  obtain ⟨a,δ,ha,hδ,hgap⟩ := subgeodesic_sphere_gap hu hv c hr hdom hQ.continuous hbd
  obtain ⟨b,hb,hb'⟩ := paste_strip_test hu.base ha c hr hδ hdom hQ hm hgap
  have hle : localPath c b p ≤ localPath c (envelope Ω u v) p :=
    hb.le_envelope (Ioo_subset_Icc_self hp.1) _
  exact (lt_add_of_pos_right _ hδ).not_ge (hb'.trans (hle.trans he.ge))

/-- In particular every smooth lower test for the strip envelope fails
strict mixed positivity at its point of contact. -/
theorem envelope_lower_test (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {p : ℝ × Coord n} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) {F : ℝ × Coord n → ℝ}
    (hF : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q)
    (htest : IsLocalMax (F - localPath c (envelope Ω u v)) p) :
    ¬ StrictMixed Ω c F p := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) p := hF.self_of_nhds.fderiv_right (by simp)
  exact envelope_lower_jet hu hv c hp (hF.mono fun _ h => h.differentiableAt (by simp))
    (h₁.differentiableAt (by simp)) htest

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
