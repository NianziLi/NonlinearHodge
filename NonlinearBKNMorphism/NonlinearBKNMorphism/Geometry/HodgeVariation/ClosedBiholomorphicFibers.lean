import NonlinearBKNMorphism.Geometry.HodgeVariation.FiniteFiberAutomorphisms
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

variable (hg : HasGenus S g) (h2 : 2 ≤ g)
  (hc : MovingCharts C) (hd : MovingCharts D)

def fst (z : Envelope C D) := z.val.1.1
def snd (z : Envelope C D) := z.val.1.2

def induced (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : MovingCharts C) (hd : MovingCharts D)
    (z : Envelope C D) : S ≃ₜ S where
  toFun := z.val.2.1
  invFun := z.val.2.2
  left_inv := ((joint C D hg h2 hc hd).2.2 _ z.property).2
  right_inv := ((joint C D hg h2 hc hd).2.2 _ z.property).1
  continuous_toFun := (joint C D hg h2 hc hd).1.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (joint C D hg h2 hc hd).2.1.comp (continuous_const.prodMk continuous_id)

def lift (hg : HasGenus S g) (h2 : 2 ≤ g) (hc : MovingCharts C) (hd : MovingCharts D)
    (z : Envelope C D) : (C (fst C D z)).X ≃ₜ (D (snd C D z)).X :=
  ((C _).mark.symm.trans (induced C D hg h2 hc hd z)).trans (D _).mark

theorem forward_closed :
    IsClosed {z | HolomorphicMap (lift C D hg h2 hc hd z)} := by
  apply holomorphic_closed (a := fst C D) (b := snd C D)
    (lift C D hg h2 hc hd) hc hd continuous_subtype_val.fst.fst continuous_subtype_val.fst.snd
  simp only [lift,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  exact (joint C D hg h2 hc hd).1

theorem backward_closed :
    IsClosed {z | HolomorphicMap (lift C D hg h2 hc hd z).symm} := by
  apply holomorphic_closed (a := snd C D) (b := fst C D)
    (fun z => (lift C D hg h2 hc hd z).symm) hd hc continuous_subtype_val.fst.snd
      continuous_subtype_val.fst.fst
  simp only [lift,Homeomorph.symm_trans_apply,Homeomorph.symm_symm,Homeomorph.symm_apply_apply]
  exact (joint C D hg h2 hc hd).2.1

theorem decode (x : A) (y : B)
    (f : (C x).X ≃ₜ (D y).X) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    (lift C D hg h2 hc hd (point C D x y f hf hi) : (C x).X ≃ₜ (D y).X) = f := by
  ext w
  change (D y).mark ((D y).mark.symm (f ((C x).mark ((C x).mark.symm w)))) = f w
  exact ((D y).mark.apply_symm_apply _).trans (congrArg f ((C x).mark.apply_symm_apply w))

include hg h2 hc hd in
theorem unmarked_isomorphisms_closed :
    IsClosed {z : A × B | ∃ f : (C z.1).X ≃ₜ (D z.2).X,
      HolomorphicMap f ∧ HolomorphicMap f.symm} := by
  convert closed_projection C D _
    ((forward_closed C D hg h2 hc hd).inter (backward_closed C D hg h2 hc hd)) using 1
  ext z
  constructor
  · rintro ⟨f,hf,hi⟩
    refine ⟨point C D z.1 z.2 f hf hi,?_,rfl⟩
    change HolomorphicMap (lift C D hg h2 hc hd _) ∧ HolomorphicMap (lift C D hg h2 hc hd _).symm
    rw [decode]
    exact ⟨hf,hi⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨lift C D hg h2 hc hd w,hw⟩

end IsomSpace
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
