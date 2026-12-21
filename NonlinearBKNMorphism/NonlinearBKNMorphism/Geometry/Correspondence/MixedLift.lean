import NonlinearBKNMorphism.Geometry.Correspondence.MixedCartan
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Smoothness of the orthogonal lift in a product chart

Represent a constant chart vector by a section of the tangent bundle.
Push it back to the total space, apply the smooth vertical projector,
and push both vectors forward. Their difference is the chart lift.
-/

noncomputable section
namespace NonlinearBKNMorphism.Sections.RealConnection

open Coupling.Global NzLean.DifferentialGeometry.Bundle214
open scoped ContDiff Manifold

universe u v w

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]
    {S : Type w} [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} (H : RealConnection B V f) (c : OpenPartialHomeomorph X (B × V))
    (hc : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)
    (p : B × V) (hp : p ∈ c.target) (u : B × V)

include hc hi hp in
theorem mixed_lift_smooth :
    ContDiffAt ℝ ∞ (fun y =>
      D (B × V) (B × V) c (c.symm y) (H.lift (c.symm y)
        (D (B × V) B f (c.symm y) (D (B × V) (B × V) c.symm y u)))) p := by
  let I := 𝓘(ℝ,B × V)
  let s : B × V → TangentBundle I (B × V) := fun y => ⟨y,u⟩
  let t := tangentMap I I c.symm ∘ s
  let P : TangentBundle I X → TangentBundle I X := fun q =>
    ⟨q.1, q.2 - H.lift q.1 (D (B × V) B f q.1 q.2)⟩
  let push : TangentBundle I X → B × V := fun q => (tangentMap I I c q).2
  have hs : ContMDiffAt I I.tangent ∞ s p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (V := fun _ : B × V => u)).mpr contDiffAt_const
  have ht : ContMDiffAt I I.tangent ∞ t p :=
    ((hi.contMDiffAt (c.open_target.mem_nhds hp)).contMDiffAt_tangentMap
      (X := s p) (m := ∞) (by simp)).comp p hs
  have hP : ContMDiffAt I I.tangent ∞ (P ∘ t) p := (H.smooth (t p)).comp p ht
  have hpush (q : TangentBundle I X) (hq : q.1 ∈ c.source) :
      ContMDiffAt I.tangent I ∞ push q := by
    have hd := (hc.contMDiffAt (c.open_source.mem_nhds hq)).contMDiffAt_tangentMap
      (X := q) (m := ∞) (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace (B × V) I
      (n := ∞) (tangentMap I I c q)).comp q hd
  have a := ((hpush (t p) (c.map_target hp)).comp p ht).contDiffAt
  have b := ((hpush (P (t p)) (c.map_target hp)).comp p hP).contDiffAt
  refine (a.sub b).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  let v := D (B × V) (B × V) c.symm y u
  let z : B × V := H.lift (c.symm y) (D (B × V) B f (c.symm y) v)
  let L := D (B × V) (B × V) c (c.symm y)
  change L z = L v - L (v - z)
  rw [map_sub, sub_sub_cancel]

include hc hi hp in
theorem mixed_lift_differentiable :
    DifferentiableAt ℝ (fun y =>
      D (B × V) (B × V) c (c.symm y) (H.lift (c.symm y)
        (D (B × V) B f (c.symm y) (D (B × V) (B × V) c.symm y u)))) p :=
  (H.mixed_lift_smooth c hc hi p hp u).differentiableAt (by simp)

end NonlinearBKNMorphism.Sections.RealConnection
