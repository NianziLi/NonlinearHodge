import ComplexFiberBundle.Geometry.HodgeVariation.ProductActions

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPatch SurfaceMarking.MarkedAtlas

universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {M : Cover D B κ} {E : M.Embeddings}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

/-- Remaining data for a marked patch on a specified disk family. -/
structure PatchStructure (E : M.Embeddings) (o : SurfaceOrientation S) (m : S ≃ₜ X) where
  [paths : PathConnectedSpace E.base]
  direct : ∀ b, DirectMark o (E.marking m b)
  [onBase : MulAction ↥(automorphisms X) E.base]
  [onTotal : MulAction ↥(automorphisms X) (E.base × X)]
  [contAction : @ContinuousConstSMul ↥(automorphisms X) (E.base × X) _ onTotal.toSMul]
  orbit : OrbitData E.projection ↥(automorphisms X) E.origin

def PatchStructure.toPatch [CompleteSpace B] (P : PatchStructure E o m) : Patch B o where
  D := E.base
  center := E.origin
  paths := P.paths
  X := E.base × X
  p := E.projection
  charts := E.fiberCharts
  analytic := E.fiber_analytic
  m := E.marking m
  direct := P.direct
  cont := E.continuous_marking m
  ρ := fun q => m.symm q.2
  continuous := m.symm.continuous.comp continuous_snd
  inverse := E.marking_inverse m
  G := ↥(automorphisms X)
  base := P.onBase
  total := P.onTotal
  contAction := P.contAction
  orbit := P.orbit

namespace ActionGerm
variable (H : ActionGerm E)

/-- Transport a comparison back to the original family before shrinking.
The underlying disk coordinates on each fiber are unchanged. -/
def compare {b c : H.model.base}
    (f : Fiber H.model.projection b ≃ₜ Fiber H.model.projection c) :=
  liftMap E E (H.incl b) (H.incl c)
    (((H.model.includeFiber b).trans f).trans (H.model.includeFiber c).symm)

theorem compare_hol {b c : H.model.base}
    (f : Fiber H.model.projection b ≃ₜ Fiber H.model.projection c) (hf : HolomorphicMap f) :
    HolomorphicMap (H.compare f) := by
  intro x
  exact hf (H.model.includeFiber b x.val.2)

theorem center_hol (k : ↥(automorphisms X)) :
    HolomorphicMap (liftMap H.model H.model H.model.origin H.model.origin k.val) :=
  MarkedMaps.hol_trans (MarkedMaps.hol_trans H.model.central_inverse k.property.1)
    H.model.central_forward

theorem orbit_data :
    letI := H.baseAction
    letI := H.totalAction
    letI := H.continuous_action
    OrbitData H.model.projection ↥(automorphisms X) H.model.origin := by
  let _ := H.baseAction
  let _ := H.totalAction
  let _ := H.continuous_action
  have hover : ∀ k : ↥(automorphisms X), ∀ q,
      H.model.projection (k • q) = k • H.model.projection q := fun _ _ => rfl
  have hfix : ∀ k : ↥(automorphisms X), k • H.model.origin = H.model.origin :=
    fun k => H.incl_inj (H.fix k).1
  refine ⟨hover,hfix,?_,?_,?_⟩
  · intro k
    have he : central hover hfix k =
        liftMap H.model H.model H.model.origin H.model.origin k.val := by
      apply Homeomorph.ext
      intro y
      apply Subtype.ext
      apply Prod.ext
      · exact (central hover hfix k y).property
      · change H.p k (H.incl y.val.1) y.val.2 = k.val y.val.2
        rw [show y.val.1 = H.model.origin from y.property]
        change H.p k E.origin y.val.2 = _
        rw [(H.fix k).2]
    rw [he]
    exact H.center_hol k
  · intro k hk
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    have he := congrArg Prod.snd (hk (H.model.includeFiber H.model.origin x))
    change H.p k E.origin x = x at he
    rw [(H.fix k).2] at he
    exact he
  · intro b c f hf hi
    obtain ⟨k,hk,hf'⟩ := H.orbit _ (H.incl_mem b) _ (H.incl_mem c) (H.compare f)
      (H.compare_hol f hf) (H.compare_hol f.symm hi)
    have he : k • b = c := H.incl_inj hk
    refine ⟨k,he,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := (H.model.includeFiber b).surjective y
    exact Prod.ext ((f (H.model.includeFiber b x)).property.trans he.symm) (hf' x)

def patchStructure [CompleteSpace B] (hm : DirectMark o m)
    (ha : ∀ b : E.base, M.PreservesAreaSign b.val) : PatchStructure H.model o m where
  paths := H.paths
  direct := fun b => H.model.direct_marking hm b (ha (H.incl b))
  onBase := H.baseAction
  onTotal := H.totalAction
  contAction := H.continuous_action
  orbit := H.orbit_data

end ActionGerm

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
