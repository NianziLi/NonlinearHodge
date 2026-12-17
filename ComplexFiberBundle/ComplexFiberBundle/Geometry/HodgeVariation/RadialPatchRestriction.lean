import ComplexFiberBundle.Geometry.HodgeVariation.RadialRestriction
import ComplexFiberBundle.Geometry.HodgeVariation.JointRadialPatch

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open DiskParametrix
open MarkedPatch
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    (A : SmoothProjectiveCurves f)

/-- Re-express the open comparison on one marked neighborhood of the
original base. The chart restriction detects every analytic plot. The
comparison respects the marking and is biholomorphic in both directions. -/
theorem shrunk_patch (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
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
      RelativeCoordinates (X := fun t : ↥N.domain => CurveFiber f t.val) M (fun t => Sum.elim
        (Common.chart (curveCoordinates A) hn t.val)
        (OrbitDefect.markedCurveCharts (α t).symm (c (φ t)))) ∧
      (∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x) ∧
      ∃ k : ∀ t : ↥N.domain, CurveFiber f t.val ≃ₜ Fiber D.R.projection (φ t),
        ∀ t, HolomorphicMap (k t) ∧ HolomorphicMap (k t).symm ∧
          MarkedMaps.Respects o (N.marking.fiber t) (D.R.marking D.m (φ t)) (k t) ∧
          (D.R.marking D.m (φ t)).trans (k t).symm = α t := by
  intro hn _ _ a o
  obtain ⟨N,g,hg,D,W,hs,φ,k,hfix,hc,hv,hφ,ho,hM,hS,hk,hR⟩ := radial_patch A s genus
  let R := Shrink.restrictMark N W hs
  let e := Shrink.toW N W
  let M := Common.base (openFamily (openFamily A hn N.domain N.isOpen)
      (open_nonempty f hn N.domain) W W.isOpen)
  let α : ∀ t : ↥R.domain, CurveFiber f s ≃ₜ CurveFiber f t.val :=
    fun t => (D.R.marking D.m (φ (e t))).trans (k (e t)).symm
  refine ⟨R,g,hg,D,Shrink.base e M,fun t => φ (e t),α,hc,?_,?_,?_,ho,hM,hS,?_,?_,hfix,
    fun t => k (e t),?_⟩
  · exact Shrink.rebase_hol e M hv
  · intro P p hp
    exact Shrink.rebase_plots e M P p (Shrink.double_plots N W hn P (fun t => e (p t)) hp)
  · exact Shrink.rebase_hol e M hφ
  · intro t
    exact Shrink.homotopy N W hs t (D.R.marking D.m (φ (e t))) (k (e t)) hfix (hk (e t)).2.2
  · exact Shrink.rebase_relative e M _ hR
  · intro t
    obtain ⟨h1,h2,h3⟩ := hk (e t)
    exact ⟨h1,h2,h3,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
