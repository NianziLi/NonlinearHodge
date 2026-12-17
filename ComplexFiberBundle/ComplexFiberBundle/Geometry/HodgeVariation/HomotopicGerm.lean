import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
open Filter Set
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L : LieCharts G}

/-- Pullback along two homotopic markings gives the same horizontal germ
class. The gauge is the actual parallel transport along the tracks of
the homotopy, so no base point or chosen lift is involved. -/
theorem homotopic_pull [LocallyPathConnectedSpace X] {f g : X ≃ₜ Y}
    (H : ContinuousMap.Homotopy (⟨f,f.continuous⟩ : C(X,Y)) (⟨g,g.continuous⟩ : C(X,Y)))
    (q : FlatClass L Y) :
    pullClass L f q = pullClass L g q := by
  refine Quot.inductionOn q ?_
  intro a
  change Quot.mk _ (pullConnection L f a) = Quot.mk _ (pullConnection L g a)
  apply Quot.sound
  let k := fun x => transport a (.mk (H.evalAt x))
  refine ⟨k,fun x => ?_⟩
  have hf : f ⁻¹' patch a (f x) ∈ 𝓝 x :=
    f.continuous.continuousAt (isOpen_interior.mem_nhds (patch_mem a _))
  have hg : g ⁻¹' patch a (g x) ∈ 𝓝 x :=
    g.continuous.continuousAt (isOpen_interior.mem_nhds (patch_mem a _))
  obtain ⟨U,⟨hu,hc⟩,hs⟩ := (path_connected_basis x).mem_iff.mp (inter_mem hf hg)
  filter_upwards [hu] with y hy
  obtain ⟨p,hp⟩ := hc.joinedIn x (mem_of_mem_nhds hu) y hy
  let u := p.map f.continuous
  let v := p.map g.continuous
  have h₁ : transport a (.mk u) = a.val (f x) (f y) :=
    transport_patch a u (fun t => (hs (hp t)).1)
  have h₂ : transport a (.mk v) = a.val (g x) (g y) :=
    transport_patch a v (fun t => (hs (hp t)).2)
  have h : (Path.Homotopic.Quotient.mk u).trans (.mk (H.evalAt y)) =
      (Path.Homotopic.Quotient.mk (H.evalAt x)).trans (.mk v) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
  change transport a (.mk (H.evalAt y)) * a.val (f x) (f y) =
    a.val (g x) (g y) * transport a (.mk (H.evalAt x))
  rw [← h₁,← h₂,← transport_trans,← transport_trans,h]

/-- Pulling back a marked class and then returning by any marking
in the same isotopy class recovers that class. -/
theorem recover_marked [LocallyPathConnectedSpace X] {f g : X ≃ₜ Y}
    (H : ContinuousMap.Homotopy (⟨f,f.continuous⟩ : C(X,Y)) (⟨g,g.continuous⟩ : C(X,Y)))
    (q : FlatClass L X) :
    pullClass L f (pullClass L g.symm q) = q := by
  rw [homotopic_pull H]
  exact pullClass_cancel L g.symm g g.symm_apply_apply q

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation
end
