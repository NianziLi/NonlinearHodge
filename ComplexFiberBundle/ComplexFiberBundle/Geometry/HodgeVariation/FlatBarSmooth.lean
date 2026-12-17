import ComplexFiberBundle.Geometry.HodgeVariation.FrameTransitions
import ComplexFiberBundle.Geometry.HodgeVariation.CurveHeatManifold
import ComplexFiberBundle.Geometry.HodgeVariation.GroupAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsField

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

private theorem bar_smooth {d : ℕ} {A : ℂ → ℂ →L[ℝ] Coord d} {x : ℂ}
    (h : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun z => -coeff01 (A (z+0) 1) (A (z+0) (Complex.I • (1:ℂ)))) x := by
  simp only [add_zero,coeff01]
  have h1 : ContDiffAt ℝ ∞ (fun _ : ℂ => (2:ℂ)⁻¹) x := contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) x := contDiffAt_const
  exact (h1.smul ((h.clm_apply contDiffAt_const).add
    (h2.smul (h.clm_apply contDiffAt_const)))).neg

/-- The actual (0,1) coefficient in a flat sheet is smooth throughout
a neighborhood. Here one needs the equations at all the nearby lift germs. -/
theorem flat_bar_smooth (L : LieCharts G)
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
          ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ (fun z => bar B Y (u p τ) z (1 : ℂ) 0) w := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u hu p x hx τ hτ
  filter_upwards [(chartAt B.model p).open_target.mem_nhds hx,hτ.eventually_nhds] with w hw ht
  have h := (hu.1 p w hw).2 τ ht
  exact bar_smooth (A := u p τ) h.1

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
