import ComplexFiberBundle.Geometry.Mabuchi.TotallyGeodesicOrbitContraction

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.FullOrbit

open Orbit Orbit.LieChart Homogeneous

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {P : LieChart G E}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [IsScalarTower ℝ ℂ E] in
/-- Left translation centers an arbitrary lift in the distinguished
group chart, without changing its manifold regularity. -/
theorem smoothLiftComparison (hP : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (s : D → G) (x : D) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ s x ↔ P.SmoothLiftAt s x := by
  let g := fun y => (s x)⁻¹ * s y
  have hm : g x ∈ P.e.source := by
    simpa only [g,inv_mul_cancel] using P.one_mem
  constructor
  · intro hs
    have hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g x := contMDiffAt_const.mul hs
    exact ⟨hs.continuousAt,contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hP hm).comp x hg)⟩
  · rintro ⟨hs,hu⟩
    have hg : ContinuousAt g x := continuousAt_const.mul hs
    have h₁ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (P.e ∘ g) x := contMDiffAt_iff_contDiffAt.mpr hu
    have h₂ := (contMDiffAt_symm_of_mem_maximalAtlas hP (P.e.map_source hm)).comp x h₁
    have h₃ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞
        (fun y => s x * P.e.symm (P.e (g y))) x := contMDiffAt_const.mul h₂
    apply h₃.congr_of_eventuallyEq
    filter_upwards [hg (P.e.open_source.mem_nhds hm)] with y hy
    rw [P.e.left_inv hy]
    exact (mul_inv_cancel_left (s x) (s y)).symm

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {W : HolAction P n Y} {Ω : Forms n Y}

/-- Smoothness into the presented quotient is equivalent to the
centered local lifting condition used by the orbit geodesic equations. -/
theorem orbitPlotComparison (hP : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (p : OrbitPresentation W Ω) (f : D → G ⧸ W.stabilizer Ω) (x : D) :
    letI := p.charts
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,p.W) ∞ f x ↔ P.PlotAt f x := by
  let := p.charts
  let := p.manifold
  constructor
  · intro hf
    obtain ⟨s,hs,he⟩ := p.smooth.lift (f x)
    refine ⟨s ∘ f,(smoothLiftComparison hP _ x).mp (hs.comp x hf),?_⟩
    exact (hf.continuousAt.eventually he).mono fun _ hy => hy.symm
  · rintro ⟨s,hs,he⟩
    have h := (smoothLiftComparison hP s x).mpr hs
    exact ((p.smooth.proj (s x)).comp x h).congr_of_eventuallyEq he

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
