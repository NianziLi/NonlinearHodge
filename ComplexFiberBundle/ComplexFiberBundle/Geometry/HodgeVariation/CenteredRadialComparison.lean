import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRadialComparison
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCenteredComparison
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothRadialRestriction
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDiskRestriction
import ComplexFiberBundle.Geometry.HodgeVariation.GlobalClassifyingMap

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


def InCenteredCharts {U B Q κ ι μ : Type*} [TopologicalSpace U] [TopologicalSpace B]
    [TopologicalSpace Q] {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    (D : OrbitDefect.Charts Q (Fin 2 → ℝ) κ) (M : ComplexBase U) (N : ComplexBase B)
    (c : B → ι → OpenPartialHomeomorph Q ℂ) (φ : U → B)
    (a : ∀ t, Y t ≃ₜ Q) (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Marked.Rechart.Change (X := Y) M d
      (fun t => markedCurveCharts (a t) (c (φ t)))) : Prop :=
  ∀ {G : Type l₄} {Z : Type l₅} {η : Type l₆} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {H : OrbitDefect.Charts G Z η} {e : η} (hg : ComplexSemisimple H e)
    (O : ∀ δ : Model.Index.{l₁,l₂,l₃} D hg, FiniteSlices.{l₇} (ambient hg c δ)),
    (∀ δ : Model.Index.{l₁,l₂,l₃} D hg, OriginalFibration hg a d δ M) →
    (∀ δ, CenterCharts.{l₁,l₂,l₃,l₈,l₉,l₁₀,l₁₁} hg c δ (O δ) N) →
    CenteredPullback hg c φ a d O N h

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    (A : SmoothProjectiveCurves f)

/-- The very same open set, smooth marking and marked curve
isomorphisms serve the global classifier and every smooth bundle type. -/
theorem centered_radial_comparison (s : S)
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
        InCenteredCharts.{l₁,l₂,l₃,l₄,l₅,l₆,l₇,l₈,l₉,l₁₀,l₁₁} (surfaceAtlas a) M T c φ
          (Y := fun t : ↥N.domain => CurveFiber f t.val) (fun t => (α t).symm) d h := by
  intro hn _ _ a o
  obtain ⟨N,g,hg,D,M,φ,α,hs,hc,hv,hp,hφ,ho,hM,hS,hh,hR,hfix,k,hk⟩ :=
    smooth_shrunk_patch A s genus
  let d := fun t : ↥N.domain => Common.chart (curveCoordinates A) hn t.val
  let c := D.R.familyCharts D.m
  let β := fun t => (α t).symm
  have hd : RelativeCoordinates (X := fun t : ↥N.domain => CurveFiber f t.val) M d :=
    common_restriction A hn (U := N.domain) (fun t => t) hv
  have ht := hM.hol.pullback (Y := fun t : ↥N.domain => CurveFiber f t.val) hφ β
  let h := Marked.Rechart.compatible hd ht hR
  refine ⟨N,g,hg,periodsThroughMarking D.m.symm D.hg,D,M,φ,α,hs,hc,hv,hp,hφ,ho,hM,hS,hh,hfix,⟨k,hk⟩,?_,?_,h,?_⟩
  · intro ψ hψ
    funext t
    obtain ⟨b,hb,hb',hmb⟩ := hψ t
    obtain ⟨ha,ha',hma,_⟩ := hk t
    exact marked_parameter_unique hg D b (k t) hb hb' hmb ha ha' hma
  · exact global_classification D hg (Y := fun t : ↥N.domain => CurveFiber f t.val)
      N.marking.fiber hφ (fun t => ⟨k t,(hk t).1,(hk t).2.1,(hk t).2.2.1⟩)
  · intro G Z η _ _ _ _ _ _ H e hG O hA hO
    exact original_centered_bihol hG c φ β d O hφ hA hO h

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
