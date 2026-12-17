import ComplexFiberBundle.Geometry.KahlerFibrations.TranslatedGroupLaws

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : OpenPartialHomeomorph G V) (h1 : 1 ∈ e.source) (h0 : e 1 = 0)

open IdentityCoordinates

include h1 h0 in
/-- A complex parameter chart around the identity of a topological
group determines a global complex Lie atlas as soon as multiplication,
inversion and each fixed conjugation are holomorphic near the origin.
The chart domains may shrink, but the formulas for the coordinates
and their inverses are preserved. -/
theorem localComplexLieAtlas
    (hm : ∀ᶠ p : V × V in 𝓝 (0,0),
      DifferentiableAt ℂ (fun t : V × V => e (e.symm t.1 * e.symm t.2)) p)
    (hi : ∀ᶠ z in 𝓝 (0 : V), DifferentiableAt ℂ (fun t => e (e.symm t)⁻¹) z)
    (hc : ∀ g : G, ∀ᶠ z in 𝓝 (0 : V),
      DifferentiableAt ℂ (fun t => e (g * e.symm t * g⁻¹)) z) :
    ∃ c : ChartedSpace V G,
      letI := c
      LieGroup 𝓘(ℂ,V) ⊤ G ∧
      (∀ g y : G, chartAt V g y = e (g⁻¹ * y)) ∧
      (∀ (g : G) (z : V), (chartAt V g).symm z = g * e.symm z) ∧
      (∀ g : G, chartAt V g g = 0) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hm' : AnalyticAt ℂ (productCoord e) (0,0) := analytic_of_diff_near hm
  have hi' : AnalyticAt ℂ (inverseCoord e) 0 := analytic_of_diff_near hi
  have hc' (g : G) : AnalyticAt ℂ (conjugateCoord e g) 0 :=
    analytic_of_diff_near (hc g)
  obtain ⟨U,hU,ho,hu⟩ := _root_.eventually_nhds_iff.mp (good_near_one e h1 h0 hm')
  let c := atlasOfIdentity (e.restrOpen U ho) ⟨h1,hu⟩
  let : ChartedSpace V G := c
  let : IsManifold 𝓘(ℂ,V) ⊤ G := IdentityCoordinates.compatible e h1 h0 U ho hu hU
  have hcen (g : G) : chartAt V g g = 0 := by
    change e (g⁻¹ * g) = 0
    rw [inv_mul_cancel,h0]
  have hmul : ContMDiff (𝓘(ℂ,V).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) ⊤
      (fun p : G × G => p.1 * p.2) := by
    rintro ⟨a,b⟩
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt,?_⟩
    have h : ContDiffAt ℂ ⊤ (fun p : V × V =>
        e ((a * b)⁻¹ * (a * e.symm p.1 * (b * e.symm p.2))))
        (chartAt V a a,chartAt V b b) := by
      rw [hcen,hcen]
      exact (product_at e h1 h0 hm' hc' a b).contDiffAt
    exact h.contDiffWithinAt
  have hinv : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ⊤ (fun a : G => a⁻¹) := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt,?_⟩
    have h : ContDiffAt ℂ ⊤ (fun z : V => e ((a⁻¹)⁻¹ * (a * e.symm z)⁻¹))
        (chartAt V a a) := by
      rw [hcen]
      exact (inverse_at e h1 h0 hi' hc' a).contDiffAt
    exact h.contDiffWithinAt
  let : ContMDiffMul 𝓘(ℂ,V) ⊤ G := ⟨hmul⟩
  exact ⟨c,⟨hinv⟩,fun _ _ => rfl,fun _ _ => rfl,hcen⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
