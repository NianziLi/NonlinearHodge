import ComplexFiberBundle.Geometry.HodgeVariation.GraphGenus
/-! The alternating form used for the metric is obtained from the
periods of one fixed surface presentation throughout a neighborhood. -/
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

open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
open scoped ComplexConjugate

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


def SurfacePeriods (C Γ : Type) [TopologicalSpace C] [Group Γ] [MulAction Γ C]
    [SimplyConnectedSpace C] (u : Fin (k+k) → Γ → ℝ) : Prop :=
  letI := Automorphic.localPath family r
  ∃ (P : Automorphic.DeckCover (CurveFiber f r) C Γ) (_ : Function.Surjective P.p),
    ∀ v : holomorphic E (productsOfCurve family) r,
      P.period (specialization E (productsOfCurve family) r v) =
        ∑ j, entries (m.m.v r (m.sub hr) v) r j • (fun γ => (u j γ : ℂ))

def IsCupForm {Γ : Type} [Group Γ]
    (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
    (u : Fin (k+k) → Γ → ℝ) (Q : RealForm k) : Prop :=
  let S := realPair (CupPairing.edgeGen M) (realSum m.e u)
  Q = S ∨ Q = -S

include surj dim hr in
theorem surface_metric [∀ t, ConnectedSpace (CurveFiber f t)]
    (hg : HasGenus (CurveFiber f r) k) :
    ∃ (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
      (u : Fin (k+k) → Γ → ℝ) (Q : RealForm k),
      m.IsCupForm M u Q ∧ (∀ x y, Q x y = -Q y x) ∧
      ∀ᶠ t in 𝓝 r, Polarized.Compatible Q (m.rePart t) (m.imPart t) ∧
        ∀ ht : t ∈ m.dom, m.SurfacePeriods t ht C Γ u := by
  let _ : ∀ t, LocallyPathConnectedSpace (CurveFiber f t) := Automorphic.localPath family
  obtain ⟨C,Γ,tc,a,h,sc,M,u,hu⟩ := m.fixed_deck hr hg
  let e := CupPairing.edgeGen M
  have rel : ∀ᶠ t in 𝓝 r,
      (∀ x y, symplecticSum e (m.periodSum t u x) (m.periodSum t u y) = 0) ∧
      (∀ x, symplecticSum e (fun b => conj (m.periodSum t u x b)) (m.periodSum t u x) = 0 →
        x = 0) := by
    filter_upwards [m.dom.isOpen.eventually_mem hr,hu] with t ht hh
    obtain ⟨P,onto,H⟩ := hh ht
    obtain ⟨c,hc⟩ := Automorphic.fiberAtlas hf surj dim t
    let _ := c
    let _ := hc.1
    let _ : CompactSpace (CurveFiber f t) := (CompactFamilyCharts.compact_regular family t).1
    exact m.bilinear_relations t ht P u H hc.2 M onto
  obtain ⟨Q,hp,skew,hq⟩ := polarize_columns m.e u e m.rePart m.imPart
    (m.re_cont r hr) (m.im_cont r hr)
    (rel.mono fun _ h' => h'.1) rel.self_of_nhds.2
  exact ⟨C,Γ,tc,a,h,sc,M,u,Q,hp,skew,hq.and hu⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
