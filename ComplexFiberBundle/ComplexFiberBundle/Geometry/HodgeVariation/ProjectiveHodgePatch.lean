import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCurveCharts
import ComplexFiberBundle.Geometry.HodgeVariation.RadialPatchRestriction

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open DiskParametrix.ProductComparison DiskParametrix

/-- The parameter space is an actual Teichmüller patch. The marked
curve charts come from its universal family and overlap the original
projective charts in a jointly holomorphic atlas. -/
structure ProjectivePatch where
  R : RadialCoordinates A genus L s
  Index : Type
  c : R.Base → Index → OpenPartialHomeomorph (CurveFiber f s) ℂ
  legal : R.Compatible c
  fixed : ∀ x, R.N.marking.fiber ⟨s,R.N.mem⟩ x = x
  identified :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let _ := R.top
    let o := orientation (atlas A hn s)
    ∃ (g : ℕ) (_ : 2 ≤ g) (D : UnifiedDiskPatch.{u,u} o g)
      (i : R.Base ≃ₜ D.R.base),
      i (R.φ ⟨s,R.N.mem⟩) = D.R.origin ∧
      (∀ P p, R.T.plots P p ↔ (manifoldBase D.R.base (3*g-3)).plots P (i ∘ p)) ∧
      (∀ b, range (c b) = range (D.R.familyCharts D.m (i b))) ∧
      ∃ k : ∀ t : ↥R.N.domain, CurveFiber f t.val ≃ₜ
        MarkedGluing.Fiber D.R.projection (i (R.φ t)),
        ∀ t, HolomorphicMap (k t) ∧ HolomorphicMap (k t).symm ∧
          MarkedMaps.Respects o (R.N.marking.fiber t) (D.R.marking D.m (i (R.φ t))) (k t) ∧
          (D.R.marking D.m (i (R.φ t))).trans (k t).symm = R.α t

theorem projective_patch : Nonempty (ProjectivePatch A genus L s) := by
  let hn := Common.fiber_nonempty genus
  let _ := charts A hn
  let _ := smoothCharts (CurveFiber f s)
  obtain ⟨N,g,hg,D,M,φ,α,hc,hM,hM',hφ,ho,hd,hs,ht,hx,hf,hk⟩ :=
    shrunk_patch A s genus
  let _ : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let R : RadialCoordinates A genus L s :=
    { N := N
      Base := D.R.base
      M := M
      T := manifoldBase D.R.base (3*g-3)
      φ := φ
      α := α
      hol := hM
      classified := hφ
      oriented := ho
      basePlots := hM'
      homotopy := ht
      formula := fun t => marked_naturality N t _ (ht t) }
  exact ⟨⟨R,_,D.R.familyCharts D.m,⟨hd,hs,hx⟩,hf,g,hg,D,
    Homeomorph.refl D.R.base,hc,fun _ _ => Iff.rfl,fun _ => rfl,hk⟩⟩

def projectivePatch := Classical.choice (projective_patch A genus L s)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end