import ComplexFiberBundle.Geometry.HodgeVariation.MarkedOriginalComparison
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterUnique
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalRadialComparison

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open DiskParametrix
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.BundleTypes.AllModels
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v l₁ l₂ l₃ l₄ l₅ l₆ l₇
open OrbitDefect.JointReal

def InMarkedCharts {U B Q κ ι μ : Type*} [TopologicalSpace U] [TopologicalSpace B]
    [TopologicalSpace Q] {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    (D : OrbitDefect.Charts Q (Fin 2 → ℝ) κ) (M : ComplexBase U) (N : ComplexBase B)
    (c : B → ι → OpenPartialHomeomorph Q ℂ) (φ : U → B)
    (a : ∀ t, Y t ≃ₜ Q) (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Marked.Rechart.Change (X := Y) M d
      (fun t => markedCurveCharts (a t) (c (φ t)))) : Prop :=
  ∀ {G : Type l₄} {Z : Type l₅} {η : Type l₆} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {H : OrbitDefect.Charts G Z η} {e : η} (hg : ComplexSemisimple H e),

    ∀ O : ∀ δ : Model.Index.{l₁,l₂,l₃} D hg, FiniteSlices.{l₇} (ambient hg c δ),
    (∀ δ : Model.Index.{l₁,l₂,l₃} D hg, RelativeCharts hg c φ a δ M) →
    (∀ δ, MarkedCharts hg c δ N (O δ)) → (∀ δ, SliceFamilies hg c δ (O δ) N) →
    markedProduct hg c φ M O = descendedPlots.{l₁,l₂,l₃} (D := D) hg c φ M N ∧
    let J := namedPullback.{l₁,l₂,l₃} (D := D) hg c φ a d h
    let b := compare hg c φ a ∘ rechartAll.{l₁,l₂,l₃} (D := D) hg c φ a d h
    (∀ x, (J x).1 = x.1 ∧ (J x).2.val.2 = x.2.1 ∧
      (J x).2.val.1.1 = φ x.2.1 ∧ b x = ⟨x.1,(J x).2.val.1⟩) ∧
    (∀ δ : Model.Index.{l₁,l₂,l₃} D hg, PlotOpen (originalPlots hg a d M) {x | x.1 = δ} ∧
      PlotOpen (jointPlots hg c (fun δ => (O δ).maps)) {x | x.1 = δ} ∧
      PlotOpen (markedProduct hg c φ M O) {x | x.1 = δ}) ∧
    (∀ T q, originalPlots hg a d M T q → markedProduct hg c φ M O T (fun z => J (q z))) ∧
    (∀ T q, markedProduct hg c φ M O T q → originalPlots hg a d M T (fun z => J.symm (q z))) ∧
    (∀ T q, originalPlots hg a d M T q →
      jointPlots hg c (fun δ => (O δ).maps) T (fun z => b (q z))) ∧
    QuotientHol (originalPlots hg a d M) (jointPlots hg c (fun δ => (O δ).maps)) b

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

/-- A single marked neighborhood and its unique classifying parameter
work for every smooth bundle type. With compatible analytic charts on
the smooth quotients the named comparison is holomorphic in both directions. -/
theorem marked_radial_comparison (s : S)
    (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let a := atlas A hn s
    let o := orientation a
    ∃ (N : MarkedNeighborhood A s) (g : ℕ) (_ : 2 ≤ g)
      (D : UnifiedDiskPatch.{u,u} o g) (M : ComplexBase ↥N.domain)
      (φ : ↥N.domain → D.R.base)
      (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val),
      let T := manifoldBase D.R.base (3*g-3)
      let c := D.R.familyCharts D.m
      let d := fun t : ↥N.domain => Common.chart (curveCoordinates A) hn t.val
      φ ⟨s,N.mem⟩ = D.R.origin ∧
      ComplexBase.Hol M (Common.base A) Subtype.val ∧
      (∀ (P : Parameter) (p : P.Pts → ↥N.domain),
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
      ∃ h : Marked.Rechart.Change (X := fun t : ↥N.domain => CurveFiber f t.val) M d
        (fun t => markedCurveCharts (α t).symm (c (φ t))),
        InOriginalCharts.{l₁,l₂,l₃,l₄,l₅,l₆} (surfaceAtlas a) M T c φ
          (Y := fun t : ↥N.domain => CurveFiber f t.val) (fun t => (α t).symm) d h ∧
        InMarkedCharts.{l₁,l₂,l₃,l₄,l₅,l₆,l₇} (surfaceAtlas a) M T c φ
          (Y := fun t : ↥N.domain => CurveFiber f t.val) (fun t => (α t).symm) d h := by
  intro hn _ _ a o
  obtain ⟨N,g,hg,D,M,φ,α,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,hk,h,h₀⟩ :=
    original_radial_comparison.{u,v,l₁,l₂,l₃,l₄,l₅,l₆} A s genus
  refine ⟨N,g,hg,D,M,φ,α,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,hk,?_,h,h₀,?_⟩
  · intro ψ hψ
    obtain ⟨k,hk⟩ := hk
    funext t
    obtain ⟨b,hb,hb',hmb⟩ := hψ t
    obtain ⟨ha,ha',hma,_⟩ := hk t
    exact marked_parameter_unique hg D b (k t) hb hb' hmb ha ha' hma
  · intro G Z η _ _ _ _ _ _ H e hG O hs hO hw
    let c := D.R.familyCharts D.m
    let d := fun t : ↥N.domain => Common.chart (curveCoordinates A) hn t.val
    let β := fun t => (α t).symm
    exact ⟨markedProduct_eq_descended hG c φ β O hφ hs hO hw,
      original_chart_bihol hG c φ β d h O hφ hs hO hw⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
