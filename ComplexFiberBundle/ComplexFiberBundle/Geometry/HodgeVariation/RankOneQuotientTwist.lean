import ComplexFiberBundle.Geometry.HodgeVariation.RankOneTwistedSimpson
/-!
Reconstruction on the actual quotient fibers. The residue descends
through Picard translations. The two Gauss–Manin quantities are
independent of the choice of a singular-period logarithm.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


open NzLean.HolomorphicConnections.PolygonEdgePresentation
variable [ConnectedSpace (CurveFiber f r)] (A₀ : HolomorphicComparison.{0,0,0} f) (Q : RealForm k)
local notation "C" => Coordinates (Fin k → ℝ)

/-- The vertical coefficient of the residual action on a Higgs class. -/
def dolResidue (ξ : E) : Quotient (dolSetoid (m.π r)) → C :=
  Quotient.lift (fun z => complexCotangentEquiv.symm
    (residue (m.chartPeriod r) (center E r) ξ z)) (by
      intro v w h
      obtain ⟨n,hn⟩ := h
      have e : v.2 - w.2 = 0 := congrArg Prod.snd hn
      rw [residue,residue,sub_eq_zero.mp e])

/-- The first pair of equations tests the fields against *every*
logarithm. The remaining identities are on the quotients themselves. -/
def QuotientLaw : Prop :=
  ∃ (anti : FlatFiber f r → E → Two k) (δ : FlatFiber f r → E → C),
    (∀ v ξ,
      let x := m.flatPoint r hr A₀ v
      let z := complexCotangentEquiv.symm v
      anti x ξ = cotangentAntiholomorphicGM (m.chartPeriod r) (center E r) ξ z ∧
      δ x ξ = difference (m.chartPeriod r) (center E r) ξ (m.imPart r) z ∧
      ∀ a, Orthogonal (m.chartPeriod r) (center E r) Q z ξ a ↔
        a = -(logCoord (m.rePart r) (m.imPart r) (δ x ξ))) ∧
    (∀ x ξ,
      let Y := m.imPart r
      let θ := m.dolResidue r ξ (m.flatDol r hr A₀ x)
      anti x ξ = complexCotangentEquiv (Polarized.B (A Y θ)) ∧
      δ x ξ = (2 * Real.sqrt 2) • (beta Y).symm θ ∧
      (2 * Real.sqrt 2)⁻¹ • beta Y (δ x ξ) = θ)

theorem quotient_law (h : m.FiberLaw r hr surj dim A₀ Q) :
    m.QuotientLaw r hr A₀ Q := by
  let Y := m.imPart r
  let θ := fun x ξ => m.dolResidue r ξ (m.flatDol r hr A₀ x)
  let anti := fun x ξ => complexCotangentEquiv (Polarized.B (A Y (θ x ξ)))
  let δ := fun x ξ => (2 * Real.sqrt 2) • (beta Y).symm (θ x ξ)
  refine ⟨anti,δ,?_,?_⟩
  · intro v ξ x z
    have hn := h.2.2.2.2.2.2.2 v
    let π := m.chartPeriod r
    let b := center E r
    let w := logToDol (m.π r) v
    let F := fun _ : ℂ => residue π b ξ w
    have hx : θ x ξ = complexCotangentEquiv.symm (F 0) := by
      unfold θ x
      rw [show m.flatDol r hr A₀ (m.flatPoint r hr A₀ v) = _ from hn.1]
      rfl
    have H := hn.2.2.2.2 ξ F continuousAt_const
      (fun t ht => (horizontal_iff π b ξ (m.chart_hol r hr) w ht (F t)).mpr rfl)
    have hδ : δ x ξ = difference π b ξ Y z := by
      unfold δ
      rw [hx]
      exact H.2.2.1.symm
    refine ⟨?_,hδ,?_⟩
    · unfold anti
      rw [hx]
      exact H.1.symm
    · rw [hδ]
      exact H.2.1
  · intro x ξ
    refine ⟨rfl,rfl,?_⟩
    change (2 * Real.sqrt 2)⁻¹ • beta Y ((2 * Real.sqrt 2) • (beta Y).symm (θ x ξ)) = θ x ξ
    rw [map_smul,LinearEquiv.apply_symm_apply,inv_smul_smul₀ (by positivity)]

end LocalGraph

/-- The rank-one twisted correspondence with both identities evaluated
directly on flat and Higgs classes, on the same charts as the analytic
Higgs and punctured and central comparison laws. -/
theorem rankOneQuotientTwist
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g) :
    ∃ A₀ : HolomorphicComparison.{0,0,0} f, ∀ s : S,
      ∃ (k : ℕ) (m : LocalGraph hf family k) (Q : RealForm k),
      s ∈ m.dom ∧
      IsFrame (kerReg E D hf (productsOfCurve family)) m.dom (fun t h => m.fieldFrame t h) ∧
      (∀ x y, Q x y = -Q y x) ∧
      ∀ᶠ r in 𝓝 s, ∃ (hr : r ∈ m.dom) (hc : ConnectedSpace (CurveFiber f r)),
        letI := hc
        m.FiberLaw r hr surj dim A₀ Q ∧ m.QuotientLaw r hr A₀ Q := by
  obtain ⟨A₀,H⟩ := rankOneTwistedSimpson (hf := hf) (family := family) surj dim genus
  refine ⟨A₀,fun s => ?_⟩
  obtain ⟨k,m,Q,hs,hf',hQ,h⟩ := H s
  refine ⟨k,m,Q,hs,hf',hQ,?_⟩
  filter_upwards [h] with r ht
  obtain ⟨hr,hc,hl⟩ := ht
  exact ⟨hr,hc,hl,LocalGraph.quotient_law surj dim m r hr A₀ Q hl⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
