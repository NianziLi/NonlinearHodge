import ComplexFiberBundle.Geometry.HodgeVariation.SurfaceDeck
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothCurveAtlas
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeDiskCohomology

noncomputable section
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.Submersion
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}

/-- Chart transitions between complex line charts are analytic on their open domains. -/
theorem analyticCurveAtlas {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ,ℂ) ∞ Y] : IsManifold 𝓘(ℂ,ℂ) ⊤ Y := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  let u := a.symm.trans b
  have hc := (contDiffGroupoid ∞ 𝓘(ℂ,ℂ)).compatible ha hb
  have hh : ContDiffOn ℂ ∞ u u.source := by
    apply hc.1.mono
    exact fun z hz => ⟨hz, z, rfl⟩
  have ht : ContDiffOn ℂ ⊤ u u.source :=
    ((hh.differentiableOn (by simp)).analyticOnNhd u.open_source).contDiffOn
      u.open_source.uniqueDiffOn
  exact ht.mono Set.inter_subset_left

theorem localPath (family : SmoothProjectiveCurves f) (s : S) :
    LocallyPathConnectedSpace (CurveFiber f s) := by
  obtain ⟨c,_⟩ := FlatPeriods.FiberChart.manifold (family.localChart s) (family.compatible s s)
  exact ChartedSpace.locallyPathConnectedSpace ℂ _

/-- A universal cover for the actual central fibre of the projective family. -/
theorem familyDeck [T2Space X] (family : SmoothProjectiveCurves f)
    {s : S} {g : ℕ} (hg : HasGenus (CurveFiber f s) g) :
    ∃ (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (P : DeckCover (CurveFiber f s) C Γ)
      (_ : Function.Surjective P.p),
      Nonempty ((FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ) := by
  let _ := (CompactFamilyCharts.compact_regular family s).1
  obtain ⟨c,hc⟩ := FlatPeriods.FiberChart.manifold (family.localChart s) (family.compatible s s)
  let _ : IsManifold 𝓘(ℂ,ℂ) ⊤ (CurveFiber f s) := analyticCurveAtlas
  exact surfaceDeck hg

/-- The analytic structure used for pulling back holomorphic germs comes from
the submersion coordinates on the original total space. -/
theorem fiberAtlas {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
    [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E) (s : S) :
    ∃ c : ChartedSpace (Coord 1) (CurveFiber f s), letI := c
      IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) ∧
      ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f s => x.val) := by
  obtain ⟨W,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) surj (by simpa [Coord] using dim)
  exact ⟨k.fiberChartedSpace s,k.fiber_isManifold_of_inverseHolomorphic s hk,MovingData.incl k hk s⟩

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
