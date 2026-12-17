import ComplexFiberBundle.Geometry.HodgeVariation.DescendHiggsTransport
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredRadialComparison

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open DiskParametrix
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.BundleTypes.AllModels
open OrbitDefect.JointReal
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁


variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    (A : SmoothProjectiveCurves f)

/-- The very same open set, smooth marking and marked curve
isomorphisms serve the global classifier and every smooth bundle type. -/
theorem markedDolbeaultPullback (s : S)
    (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let a := atlas A hn s
    let o := orientation a
    ∃ (N : MarkedNeighborhood A s) (g : ℕ) (_ : 2 ≤ g) (_ : HasGenus (CurveFiber f s) g)
      (D : UnifiedDiskPatch.{u,u} o g) (M : ComplexBase ↥N.domain)
      (φ : ↥N.domain → D.R.base)
      (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val),
      let T := manifoldBase D.R.base (3*g-3)
      let c := D.R.familyCharts D.m
      let d := fun t : ↥N.domain => Common.chart (curveCoordinates A) hn t.val
      SmoothProduct A s N ∧
      φ ⟨s,N.mem⟩ = D.R.origin ∧
      ComplexBase.Hol M (Common.base A) Subtype.val ∧
      (∀ (P : DeRhamCharts.Parameter) (p : P.Pts → ↥N.domain),
        (Common.base A).plots P (fun t => (p t).val) → M.plots P p) ∧
      ComplexBase.Hol M T φ ∧
      OrbitDefect.Oriented (surfaceAtlas a) ∧
      OrbitDefect.ProductChart.MarkedCoordinates T (surfaceAtlas a) c ∧
      OrbitDefect.BundleTypes.SurfaceCharts (surfaceAtlas a) c ∧
      (∀ t : ↥N.domain, (⟨N.marking.between ⟨s,N.mem⟩ t,
        (N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
        C(CurveFiber f s,CurveFiber f t.val)).Homotopic ⟨α t,(α t).continuous⟩) ∧
      (∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x) ∧
      (∃ k : ∀ t : ↥N.domain, CurveFiber f t.val ≃ₜ Fiber D.R.projection (φ t),
        ∀ t, HolomorphicMap (k t) ∧ HolomorphicMap (k t).symm ∧
          MarkedMaps.Respects o (N.marking.fiber t) (D.R.marking D.m (φ t)) (k t) ∧
          (D.R.marking D.m (φ t)).trans (k t).symm = α t) ∧
      (∀ ψ : ↥N.domain → D.R.base,
        (∀ t, ∃ k : CurveFiber f t.val ≃ₜ Fiber D.R.projection (ψ t),
          HolomorphicMap k ∧ HolomorphicMap k.symm ∧
          MarkedMaps.Respects o (N.marking.fiber t) (D.R.marking D.m (ψ t)) k) → ψ = φ) ∧
      (∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,u} o))
        (_cb : ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,u} o))
        (_ht : T2Space ↥(smoothClasses.{u,u} o))
        (_hm : IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{u,u} o)),
        TeichAtlas.{u,u} o g ∧
        ComplexBase.Hol M (manifoldBase _ (3*g-3)) (diskClass D ∘ φ) ∧
        (∀ t, RealizesClass (N.marking.fiber t) (diskClass D (φ t))) ∧
        ∀ ψ : ↥N.domain → ↥(smoothClasses.{u,u} o),
          (∀ t, RealizesClass (N.marking.fiber t) (ψ t)) → ψ = diskClass D ∘ φ) ∧
      ∃ h : Marked.Rechart.Change (X := fun t : ↥N.domain => CurveFiber f t.val) M d
        (fun t => markedCurveCharts (α t).symm (c (φ t))),
        ∀ {G : Type l₄} {Z : Type l₅} {η : Type l₆} [Group G] [TopologicalSpace G]
          [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
          {H : OrbitDefect.Charts G Z η} {e : η} (hg : ComplexSemisimple H e)
          (O : ∀ δ : Model.Index.{l₁,l₂,l₃} (surfaceAtlas a) hg,
            FiniteSlices.{l₇} (ambient hg c δ)),
          (∀ δ : Model.Index.{l₁,l₂,l₃} (surfaceAtlas a) hg,
            OriginalFibration hg (fun t => (α t).symm) d δ M) →
          (∀ δ, JointAtlas.{l₁,l₂,l₃,l₇,u,l₈,l₉,l₁₀,l₁₁} D a hg δ (O δ)) →
          CenteredPullback hg c φ (fun t => (α t).symm) d O T h := by
  intro hn _ _ a o
  obtain ⟨N,g,h2,hg,D,M,φ,α,hs,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,hk,hu,hψ,h,_⟩ :=
    centered_radial_comparison.{u,v,l₁,l₂,l₃,l₄,l₅,l₆,l₇,l₈,l₉,l₁₀,l₁₁} A s genus
  refine ⟨N,g,h2,hg,D,M,φ,α,hs,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,hk,hu,hψ,h,?_⟩
  intro G Z η _ _ _ _ _ _ H e hG O hf hO
  let _ := D.m.symm.t2Space
  let _ := D.m.symm.compactSpace
  exact disk_transport D a hG M hg h2 hφ (Y := fun t : ↥N.domain => CurveFiber f t.val)
    (fun t => (α t).symm) (fun t => Common.chart (curveCoordinates A) hn t.val) h O hf hO

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
