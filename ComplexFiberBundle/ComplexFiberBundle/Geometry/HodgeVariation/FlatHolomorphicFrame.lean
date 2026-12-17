import ComplexFiberBundle.Geometry.HodgeVariation.FlatBarSmooth
import ComplexFiberBundle.Geometry.HodgeVariation.FieldCoordinateChange
import ComplexFiberBundle.Geometry.HodgeVariation.LocalSemilinearDolbeault

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [SMul Δ D]

open NonlinearHodge.PaperGeometry.LocalDolbeault

/-- Solve in the actual horizontal presentation. The gauge is normalized at
the chosen point. Changes to any second solution are holomorphic. -/
theorem flat_bar_frame (L : LieCharts G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} {M : Δ → G} {u : Field B Y D}, IsHiggsField B Y π M u →
      ∀ (p : B.carrier) (x : B.model), x ∈ (chartAt B.model p).target →
        ∀ τ, Siu.LiftGerm π p x τ →
          let β := fun z : ℂ => bar B Y (u p τ) z (1 : ℂ) 0
          ∃ g : ℂ → G, g x = 1 ∧
            (∀ᶠ w in 𝓝 x, g w ∈ (L.coord 1).source ∧
              ContDiffAt ℝ ∞ (L.coord 1 ∘ g) w ∧ L.BarFrameAt β g w) ∧
            ∀ᶠ w in 𝓝 x, ∀ h : ℂ → G, (∀ᶠ z in 𝓝 w, L.BarFrameAt β h z) →
              AnalyticAt ℂ (fun z => L.coord ((g w)⁻¹ * h w) ((g z)⁻¹ * h z)) w := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u hu p x hx τ hτ β
  have hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ β z := flat_bar_smooth L A genus s hu p x hx τ hτ
  obtain ⟨g,h1,hg⟩ := L.bar_frame_of_local_dbar DiskParametrix.local_dbar hs
  refine ⟨g,h1,hg,?_⟩
  filter_upwards [hg.eventually_nhds] with w hw h hh
  exact LieCharts.frame_transition_analytic (hw.mono fun _ hz => hz.2.2) hh

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end


noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [SMul Δ D]

open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexConjugate

/-- In distinct flat sheets the transition between the new frames
uses the monodromy of the deck transformation relating those sheets. -/
theorem flat_frame_overlap (L : LieCharts G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} {M : Δ → G} {u : Field B Y D}, IsHiggsField B Y π M u →
      (∀ (γ : Δ) d, π (γ • d) = π d) →
      (∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b) →
      ∀ (p q : B.carrier) (x : B.model), x ∈ (chartAt B.model p).target →
        (chartAt B.model p).symm x ∈ (chartAt B.model q).source →
        ∀ τ σ, Siu.LiftGerm π p x τ → Siu.LiftGerm π q (transition p q x) σ →
          let β := fun z : ℂ => bar B Y (u p τ) z (1 : ℂ) 0
          let δ := fun z : ℂ => bar B Y (u q σ) z (1 : ℂ) 0
          ∀ g h : ℂ → G, (∀ᶠ z in 𝓝 x, L.BarFrameAt β g z) →
            (∀ᶠ z in 𝓝 (transition p q x), L.BarFrameAt δ h z) →
            ∃ γ : Δ, (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
              let t := fun z => (g z)⁻¹ * (M γ * h (transition p q z))
              AnalyticAt ℂ (fun z => L.coord (t x) (t z)) x := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u hu hπ hfree p q x hx hq τ σ hτ hσ β δ g h hg hh
  let φ : ℂ → ℂ := transition p q
  obtain ⟨γ,hγ,_⟩ := hu.2 p q x hx hq τ σ hτ hσ
  have hφ : AnalyticAt ℂ φ x := transition_analytic A genus s p q x hx hq
  have hc : ∀ᶠ w in 𝓝 x, L.BarFrameAt β (fun z => M γ * h (φ z)) w := by
    filter_upwards [hφ.eventually_analyticAt,hφ.continuousAt.eventually hh,hγ,
      hτ.eventually_nhds,hφ.continuousAt.eventually hσ.eventually_nhds,
      (chartAt B.model p).open_target.mem_nhds hx,
      ((chartAt B.model p).continuousAt_symm hx)
        ((chartAt B.model q).open_source.mem_nhds hq)] with w ha hb he hτw hσw hw hw'
    obtain ⟨a,ha',ht⟩ := hu.2 p q w hw hw' τ σ hτw hσw
    have hπ' : π (τ w) = π (σ (φ w)) := by rw [he]; exact hπ γ _
    have hsame := (hfree _ _ hπ').unique ha'.self_of_nhds.symm he.symm
    subst a
    apply hb.transport (φ := φ) ha (M γ)
    change -coeff01 (u p τ (w+0) 1) (u p τ (w+0) (Complex.I • (1:ℂ))) =
      L.frameAd (M γ) (conj (deriv φ w) •
        -coeff01 (u q σ (φ w+0) 1) (u q σ (φ w+0) (Complex.I • (1:ℂ))))
    simp only [add_zero]
    exact bar_change ha.differentiableAt ht
  exact ⟨γ,hγ,LieCharts.frame_transition_analytic hg hc⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
