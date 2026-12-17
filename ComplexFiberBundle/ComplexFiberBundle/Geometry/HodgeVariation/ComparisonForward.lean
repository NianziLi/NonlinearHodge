import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonRestore

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)



variable (χ : ∀ b, Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s)
    (M : ComplexBase ↥N.domain) (T : ComplexBase B)
    (n : WithTop ℕ∞)


/-- Real smoothness in all de Rham quotient charts. Here the base plot
is the projection of the Dolbeault chart, given by the holomorphic
fibration. The only smooth character readout is in the universal family. -/
theorem localMap_smooth
    (hφ : ComplexBase.Hol M T φ) (hχ : ProductReadout J c K k χ T n)
    (C : GeometricChart (sourcePlots N J c K k φ α M))
    (hp : BasePlot A C.D (fun t => (C.c t).2.1.val))
    (x : C.D.Pts) (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts)
    (hy : chartPoint R y = (localMap N J c K k φ α χ (C.c x)).val) :
    ∃ F : Coord C.D.dim → Coord R.D.dim,
      F x.val = y.val ∧ ContDiffAt ℝ n F x.val ∧
      ∀ᶠ w in 𝓝 x.val, ∃ (a : C.D.Pts) (b : R.D.Pts),
        a.val = w ∧ b.val = F w ∧
          chartPoint R b = (localMap N J c K k φ α χ (C.c a)).val := by
  obtain ⟨D,z,hz,g,hg,dg,eg⟩ := character_smooth N J c K k φ α χ M T n hφ hχ C x
  exact restore_character (flatProduct N L) n C.openD (fun t => (C.c t).2.1)
    hp (fun a => character J c K k χ (toJoint N J c K k φ α (C.c a)))
    x D z hz g hg dg eg R y hy

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
