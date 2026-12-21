import NonlinearBKNMorphism.Geometry.HodgeVariation.ContinuousConvergenceOfCurveMaps
import NonlinearBKNMorphism.Geometry.HodgeVariation.ConstructMarkedFamily
import NonlinearBKNMorphism.Geometry.HodgeVariation.FinitenessOfCentralOrbitGroups
import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingDiskCompactness
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace IsomSpace

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S]
  [CompactSpace S] [T2Space S] {g : ℕ}
  {A B : Type*} [MetricSpace A] [MetricSpace B]
  (C : A → Curve.{u,v} S) (D : B → Curve.{u,v} S)

/-- All unmarked fiber comparisons, in the two fixed reference surfaces. -/
def locus : Set (ComparisonSpace A B S) :=
  {z | Continuous z.2.1 ∧ Continuous z.2.2 ∧
    HolomorphicMap ((D z.1.2).mark ∘ z.2.1 ∘ (C z.1.1).mark.symm) ∧
    HolomorphicMap ((C z.1.1).mark ∘ z.2.2 ∘ (D z.1.2).mark.symm) ∧
    Function.LeftInverse z.2.1 z.2.2 ∧ Function.LeftInverse z.2.2 z.2.1}

abbrev Envelope := ↥(closure (locus C D))

theorem joint (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : MovingCharts C) (hd : MovingCharts D) :
    (Continuous fun w : Envelope C D × S => w.1.val.2.1 w.2) ∧
    (Continuous fun w : Envelope C D × S => w.1.val.2.2 w.2) ∧
    ∀ z ∈ closure (locus C D), Function.LeftInverse z.2.1 z.2.2 ∧
      Function.LeftInverse z.2.2 z.2.1 := by
  let a := fun w : ComparisonSpace A B S => w.1.1
  let b := fun w : ComparisonSpace A B S => w.1.2
  have ha : Continuous a := continuous_fst.fst
  have hb : Continuous b := continuous_fst.snd
  refine comparison_envelope _ ?_ ?_ (fun _ hz => hz.2.2.2.2)
  · intro z hz s
    let _ := mem_closure_iff_nhdsWithin_neBot.mp hz
    refine moving_convergence hg h2 hc hd
      (ha.continuousWithinAt (s := locus C D) (x := z))
      (hb.continuousWithinAt (s := locus C D) (x := z)) (fun w => w.2.1) ?_ s _ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ⟨hw.1,hw.2.2.1⟩
    · exact ((continuous_apply s).comp continuous_snd.fst).continuousWithinAt
  · intro z hz s
    let _ := mem_closure_iff_nhdsWithin_neBot.mp hz
    refine moving_convergence hg h2 hd hc
      (hb.continuousWithinAt (s := locus C D) (x := z))
      (ha.continuousWithinAt (s := locus C D) (x := z)) (fun w => w.2.2) ?_ s _ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ⟨hw.2.1,hw.2.2.2.1⟩
    · exact ((continuous_apply s).comp continuous_snd.snd).continuousWithinAt

omit [MetricSpace A] [MetricSpace B] [ChartedSpace Plane S] [CompactSpace S] [T2Space S] in
theorem encode (x : A) (y : B) (f : (C x).X ≃ₜ (D y).X)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    ((x,y),(fun s => (D y).mark.symm (f ((C x).mark s))),
      (fun s => (C x).mark.symm (f.symm ((D y).mark s)))) ∈ locus C D := by
  refine ⟨(D y).mark.symm.continuous.comp (f.continuous.comp (C x).mark.continuous),
    (C x).mark.symm.continuous.comp (f.symm.continuous.comp (D y).mark.continuous),?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using hf
  · simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using hi
  · intro s
    simp only [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]
  · intro s
    simp only [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]

def point (x : A) (y : B) (f : (C x).X ≃ₜ (D y).X)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) : Envelope C D :=
  ⟨_,subset_closure (encode C D x y f hf hi)⟩

omit [ChartedSpace Plane S] [T2Space S] in
theorem closed_projection : IsClosedMap (fun z : Envelope C D => z.val.1) :=
  isClosedMap_fst_of_compactSpace.comp isClosed_closure.isClosedMap_subtype_val

end IsomSpace
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
