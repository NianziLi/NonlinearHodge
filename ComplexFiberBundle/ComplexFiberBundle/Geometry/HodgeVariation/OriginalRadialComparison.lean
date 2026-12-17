import ComplexFiberBundle.Geometry.HodgeVariation.RechartedAllModels
import ComplexFiberBundle.Geometry.HodgeVariation.RadialPatchRestriction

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
universe u v l₁ l₂ l₃ l₄ l₅ l₆

def InOriginalCharts {U B Q κ ι μ : Type*} [TopologicalSpace U] [TopologicalSpace B]
    [TopologicalSpace Q] {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    (D : OrbitDefect.Charts Q (Fin 2 → ℝ) κ) (M : ComplexBase U) (N : ComplexBase B)
    (c : B → ι → OpenPartialHomeomorph Q ℂ) (φ : U → B)
    (a : ∀ t, Y t ≃ₜ Q) (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Marked.Rechart.Change (X := Y) M d
      (fun t => markedCurveCharts (a t) (c (φ t)))) : Prop :=
  ∀ {G : Type l₄} {Z : Type l₅} {η : Type l₆} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {H : OrbitDefect.Charts G Z η} {e : η} (hg : ComplexSemisimple H e),
    let e₀ := namedPullback.{l₁,l₂,l₃} (D := D) hg c φ a d h
    (∀ t : U, ∀ P : Model.{l₁,l₂,l₃} (markedSurface (a t) D) H,
      ∃! δ : Model.Index.{l₁,l₂,l₃} D hg, SmoothIsom P.A (moved hg a δ t).A) ∧
    (∀ δ : Model.Index.{l₁,l₂,l₃} D hg, PlotOpen (originalPlots hg a d M) {x | x.1 = δ} ∧
      PlotOpen (targetPlots hg c N) {x | x.1 = δ}) ∧
    (∀ x, (e₀ x).1 = x.1 ∧ (e₀ x).2.val.2 = x.2.1 ∧
      (e₀ x).2.val.1.1 = φ x.2.1) ∧
    (∀ T q, originalPlots hg a d M T q → productPlots hg c φ M N T (fun z => e₀ (q z))) ∧
    (∀ T q, originalPlots hg a d M T q →
      descendedPlots hg c φ M N T (fun z => e₀ (q z))) ∧
    (∀ T q, descendedPlots hg c φ M N T q →
      originalPlots hg a d M T (fun z => e₀.symm (q z))) ∧
    ((∀ T q, productPlots hg c φ M N T q →
      originalPlots hg a d M T (fun z => e₀.symm (q z))) ↔
      productPlots.{l₁,l₂,l₃} (D := D) hg c φ M N = descendedPlots hg c φ M N) ∧
    ∀ t : U, let J := (rechartFixed.{l₁,l₂,l₃} (D := D) hg c φ a d h t).trans (atEquiv hg c φ a t)
      (∀ T q, originalFiberPlots hg a d t T q →
        targetFiberPlots hg c (φ t) T (fun z => J (q z))) ∧
      (∀ T q, targetFiberPlots hg c (φ t) T q →
        originalFiberPlots hg a d t T (fun z => J.symm (q z)))

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

/-- The source coordinates are precisely those of the original projective
family. Marked isomorphisms to the actual disk fibers are retained, and
the same neighborhood and classifying map work for every bundle type. -/
theorem original_radial_comparison (s : S)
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
      ∃ h : Marked.Rechart.Change (X := fun t : ↥N.domain => CurveFiber f t.val) M d
        (fun t => markedCurveCharts (α t).symm (c (φ t))),
        InOriginalCharts.{l₁,l₂,l₃,l₄,l₅,l₆} (surfaceAtlas a) M T c φ
          (Y := fun t : ↥N.domain => CurveFiber f t.val) (fun t => (α t).symm) d h := by
  intro hn _ _ a o
  obtain ⟨N,g,hg,D,M,φ,α,hc,hv,hp,hφ,ho,hM,hS,hh,hR,hfix,hk⟩ :=
    shrunk_patch A s genus
  let d := fun t : ↥N.domain => Common.chart (curveCoordinates A) hn t.val
  let c := D.R.familyCharts D.m
  let β := fun t => (α t).symm
  have hd : RelativeCoordinates (X := fun t : ↥N.domain => CurveFiber f t.val) M d :=
    common_restriction A hn (U := N.domain) (fun t => t) hv
  have ht := hM.hol.pullback (Y := fun t : ↥N.domain => CurveFiber f t.val) hφ β
  let h := Marked.Rechart.compatible hd ht hR
  refine ⟨N,g,hg,D,M,φ,α,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,hk,h,?_⟩
  intro G Z η _ _ _ _ _ _ H e hG
  exact original_pullback (D := surfaceAtlas a) hG c φ β d h hφ

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
