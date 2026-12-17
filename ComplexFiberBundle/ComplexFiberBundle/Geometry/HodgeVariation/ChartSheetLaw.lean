import ComplexFiberBundle.Geometry.HodgeVariation.CompareHiggsPresentations

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common LocalDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [Group Δ] [MulAction Δ D]


theorem chart_sheet_law (L : LieCharts G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} (M : Δ →* G) {u : Field B Y D}, IsHiggsField B Y π M u →
      SheetLaw (L := L) π M u := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u hu p z hz t r ht hr
  let c := chartAt B.model p
  have hv : transition p p =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact c.right_inv hw
  have ht' : Siu.LiftGerm π p (transition p p z) t := by
    rw [hv.self_of_nhds]
    exact ht
  obtain ⟨γ,hγ,he⟩ := hu.2 p p z hz (c.map_target hz) r t hr ht'
  refine ⟨γ,?_,fun v => ?_⟩
  · filter_upwards [hv,hγ] with w hw hew
    exact hew.trans (congrArg (fun v => γ • t v) hw)
  have h := he v
  rw [hv.self_of_nhds,hv.fderiv_eq,fderiv_id] at h
  exact h

theorem chart_atlas_presents (L : LieCharts G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} (M : Δ →* G) {u : Field B Y D},
      ∀ (P : HolomorphicHiggsAtlas (chartAt ℂ : B.carrier → _) L)
        (τ : B.carrier → ℂ → D) (g : B.carrier → ℂ → G),
        FromSheets P π M τ g →
        (∀ p x, x ∈ P.U p → Siu.LiftGerm π p (chartAt ℂ p x) (τ p) ∧
          ∀ᶠ z in 𝓝 (chartAt ℂ p x), L.BarFrameAt
            (fun w : ℂ => bar B Y (u p (τ p)) w (1:ℂ) 0) (g p) z) →
        (∀ p z, P.Φ p z = localAd Y (g p z)⁻¹ (theta B Y (u p (τ p)) z (1:ℂ) 0)) →
        Presents P π M u τ g := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u P τ g hp hg he
  refine ⟨hp,fun p x hx => ⟨(hg p x hx).1,?_,?_⟩⟩
  · have hb : (fun w : ℂ => bar B Y (u p (τ p)) w (1:ℂ) 0) = bCoeff (L := L) u p (τ p) := by
      funext z
      unfold bar bCoeff
      rw [add_zero]
    rw [← hb]
    exact (hg p x hx).2
  · rw [he]
    unfold theta tCoeff
    rw [add_zero]
    rfl

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
