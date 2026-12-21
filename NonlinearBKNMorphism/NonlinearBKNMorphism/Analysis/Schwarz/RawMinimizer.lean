import NonlinearBKNMorphism.Analysis.Schwarz.LocalExponential
import NonlinearBKNMorphism.Analysis.Schwarz.ReparametrizeMinimizer
import NonlinearBKNMorphism.Analysis.Schwarz.RawPathEnergy

/-!
# Short minimizing segments in unitary chart coordinates

The real geodesic chart gives a constant-speed curve from the centre
to every sufficiently close point. Reparametrization gives the two
orientations, and the unitary identification transports the speed
identity to the Hermitian energy density used by the variation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz

open ComplexFiberBundle.Analysis.HarmonicMaps
open ChernLu.Normal Filter Set Bochner NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

def RawSegment (s : S) (a b D : ℝ) (p q : S) : Prop :=
  ∃ c : ℝ → Model B, c a = position Ω hΩ s p ∧ c b = position Ω hΩ s q ∧
    ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t ∧
      (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target ∧
      density (rawMetric Ω hΩ s) c t = D^2

variable [IsManifold 𝓘(ℝ,B) ∞ S]

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

private theorem rawSegment_of_chart (s : S) {p q : S} {a b D : ℝ}
    (hc : ∃ c : ℝ → B, c a = chartAt B s p ∧ c b = chartAt B s q ∧
      ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t ∧ c t ∈ (chartAt B s).target ∧
        metricInChart ((baseComplex B S).realForm Ω) s (c t) (deriv c t) (deriv c t) = D^2) :
    RawSegment Ω hΩ s a b D p q := by
  obtain ⟨c,h₀,h₁,hc'⟩ := hc
  let U := unitary Ω hΩ s
  let L := U.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨L ∘ c,congrArg U h₀,congrArg U h₁,fun t ht => ?_⟩
  obtain ⟨hd,hx,he⟩ := hc' t ht
  refine ⟨L.contDiff.contDiffAt.comp t hd,?_,?_⟩
  · change U.symm (U (c t)) ∈ _
    rwa [U.symm_apply_apply]
  · have hv : deriv (L ∘ c) t = U (deriv c t) :=
      (L.hasFDerivAt.comp_hasDerivAt t (hd.differentiableAt (by simp)).hasDerivAt).deriv
    rw [density,hv]
    exact (metricInChart_raw Ω hΩ s hx _ _).symm.trans he

variable [IsManifold 𝓘(ℂ,B) ∞ S] [T3Space S] [ConnectedSpace S]

theorem raw_minimizers (s : S) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    ∀ᶠ q in 𝓝 s, q ∈ (chartAt B s).source ∧
      ∀ a b D : ℝ, a < b → dist s q = (b-a)*D →
        RawSegment Ω hΩ s a b D s q ∧ RawSegment Ω hΩ s a b D q s := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  let g := (baseComplex B S).realForm Ω
  have hs (p : S) (v w : B) : g p v w = g p w v := hΩ.symmetric p v w
  have hp (p : S) (v : B) (hv : v ≠ 0) : 0 < g p v v := hΩ.2.2 ⟨p,v⟩ hv
  have hg (p r : S) (hr : r ∈ (chartAt B p).source) :
      ContDiffAt ℝ ∞ (metricInChart g p) (chartAt B p r) :=
    metricInChart_raw_smooth Ω hΩ p ((chartAt B p).map_source hr)
  have hm := eventually_minimizing_chart g hs hp hg
    (hermitian_edist hΩ (Subfibrations.continuous_complexJ B S)) s
  filter_upwards [hm,(chartAt B s).open_source.mem_nhds (mem_chart_source B s)]
    with q hq hq'
  obtain ⟨c,h₀,h₁,hc⟩ := hq
  refine ⟨hq',fun a b D hab hD => ?_⟩
  rw [hD] at hc
  obtain ⟨h₁₂,h₂₁⟩ := reparametrize_minimizer (metricInChart g s) (chartAt B s).target
    (D := D) hab h₀ h₁ hc
  exact ⟨rawSegment_of_chart Ω hΩ s h₁₂,rawSegment_of_chart Ω hΩ s h₂₁⟩

end NonlinearBKNMorphism.Schwarz

