import ComplexFiberBundle.Geometry.HodgeVariation.MarkedComparisonCoordinates
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative


variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)



/-- The normalized relative homeomorphism at every marked patch on
the original smooth locus. Each local character coordinate comes from
a holomorphic chart on the actual de Rham fiber and represents the
pulled-back connection class via the given marking. -/
theorem normalized_marked_pairs (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          ∀ t (N : MarkedNeighborhood A t) x, (R s).projection ss x ∈ N.domain →
            Nonempty (MarkedPair J ((R s).actualPlots ss) ((R s).projection ss) N x) := by
  intro R c legal H Y χ K σ hh hi hv bg
  obtain ⟨m,F,hb,hr,h⟩ := normalized_gauss_manin A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  refine ⟨m,F,hb,hr,?_⟩
  intro s J _
  obtain ⟨ho,he,hm⟩ := h s
  exact ⟨ho,he,fun t N x hx => marked_pair N genus ss hm x hx⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
