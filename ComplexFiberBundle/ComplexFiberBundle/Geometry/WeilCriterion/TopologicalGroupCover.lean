import ComplexFiberBundle.Geometry.FlatBundles.UniversalCoverFromPaths
import ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel

/-! # The simply connected covering group of a connected topological group -/

noncomputable section
open ComplexFiberBundle.Geometry.FlatBundles
open NonlinearHodge.PaperGeometry.Suspension

namespace ComplexFiberBundle.Algebra.LieGroups

universe u

private theorem squareSimplyConnected (V : Type u) [TopologicalSpace V]
    [SimplyConnectedSpace V] : SimplyConnectedSpace (V × V) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance,?_⟩
  intro a b γ δ
  have h {x y : V} (p q : Path x y) : p.Homotopic q :=
    (simply_connected_iff_paths_homotopic'.mp (inferInstance : SimplyConnectedSpace V)).2 p q
  obtain ⟨F⟩ := h (γ.map continuous_fst) (δ.map continuous_fst)
  obtain ⟨G⟩ := h (γ.map continuous_snd) (δ.map continuous_snd)
  exact ⟨{
    toFun := fun z => (F z, G z)
    continuous_toFun := F.continuous.prodMk G.continuous
    map_zero_left := fun t => Prod.ext (F.map_zero_left t) (G.map_zero_left t)
    map_one_left := fun t => Prod.ext (F.map_one_left t) (G.map_one_left t)
    prop' := fun t s hs => Prod.ext (F.prop' t s hs) (G.prop' t s hs) }⟩

/-- Lift the two operations through a based simply connected covering.
Uniqueness of lifts on the total space and its third power proves the group laws. -/
private theorem groupOnBasedCover {D V : Type u} [TopologicalSpace D] [Group D]
    [IsTopologicalGroup D] [LocallyPathConnectedSpace D] [TopologicalSpace V]
    [SimplyConnectedSpace V] (p : V → D) (hp : IsCoveringMap p)
    (e : V) (he : p e = 1) :
    ∃ (_ : Group V) (_ : IsTopologicalGroup V) (q : V →* D), IsCoveringMap q := by
  let : LocallyPathConnectedSpace V := locPathConnected_of_covering hp
  let : SimplyConnectedSpace (V × V) := squareSimplyConnected V
  let M : ContinuousMap (V × V) D := ⟨fun z => p z.1 * p z.2,
    (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
  let I : ContinuousMap V D := ⟨fun x => (p x)⁻¹, hp.continuous.inv⟩
  have hM : p e = M (e,e) := by change p e = p e * p e; rw [he, one_mul]
  have hI : p e = I e := by change p e = (p e)⁻¹; rw [he, inv_one]
  obtain ⟨m, ⟨me, pm⟩, _⟩ := hp.existsUnique_continuousMap_lifts M (e,e) e hM
  obtain ⟨i, ⟨ie, pi⟩, _⟩ := hp.existsUnique_continuousMap_lifts I e e hI
  have hm (a b : V) : p (m (a,b)) = p a * p b := congrFun pm (a,b)
  have hi (a : V) : p (i a) = (p a)⁻¹ := congrFun pi a
  have left : (fun a => m (e,a)) = id := by
    apply hp.eq_of_comp_eq (m.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_id _ e me
    funext a
    change p (m (e,a)) = p a
    rw [hm, he, one_mul]
  have right : (fun a => m (a,e)) = id := by
    apply hp.eq_of_comp_eq (m.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_id _ e me
    funext a
    change p (m (a,e)) = p a
    rw [hm, he, mul_one]
  have inverse : (fun a => m (i a,a)) = fun _ => e := by
    refine hp.eq_of_comp_eq (m.continuous.comp (i.continuous.prodMk continuous_id))
      continuous_const ?_ e (by rw [ie, me])
    funext a
    change p (m (i a,a)) = p e
    rw [hm, hi, inv_mul_cancel, he]
  have assoc : (fun z : V × V × V => m (m (z.1,z.2.1),z.2.2)) =
      (fun z => m (z.1,m z.2)) := by
    have hl : Continuous (fun z : V × V × V => m (m (z.1,z.2.1),z.2.2)) :=
      m.continuous.comp ((m.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
    have hr : Continuous (fun z : V × V × V => m (z.1,m z.2)) :=
      m.continuous.comp (continuous_fst.prodMk (m.continuous.comp continuous_snd))
    refine hp.eq_of_comp_eq hl hr ?_ (e,e,e) ?_
    · funext z
      change p (m (m (z.1,z.2.1),z.2.2)) = p (m (z.1,m (z.2.1,z.2.2)))
      rw [hm, hm, hm, hm, mul_assoc]
    · change m (m (e,e),e) = m (e,m (e,e))
      rw [me]
  let : Group V := {
    one := e
    mul := fun a b => m (a,b)
    inv := i
    one_mul := fun a => congrFun left a
    mul_one := fun a => congrFun right a
    mul_assoc := fun a b c => congrFun assoc (a,b,c)
    inv_mul_cancel := fun a => congrFun inverse a }
  let : IsTopologicalGroup V := {
    continuous_mul := m.continuous
    continuous_inv := i.continuous }
  let q : V →* D := { toFun := p, map_one' := he, map_mul' := hm }
  exact ⟨inferInstance, inferInstance, q, hp⟩

/-- Every connected, locally path-connected topological group with simply
connected open neighborhoods admits a simply connected covering group
in the same universe. -/
theorem topologicalGroupCover (D : Type u) [TopologicalSpace D] [Group D]
    [IsTopologicalGroup D] [ConnectedSpace D] [LocallyPathConnectedSpace D]
    (hsc : ∀ x : D, ∃ U : Set D, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U) :
    ∃ (V : Type u) (_ : TopologicalSpace V) (_ : Group V) (_ : IsTopologicalGroup V)
      (_ : SimplyConnectedSpace V) (q : V →* D), IsCoveringMap q := by
  let : PathConnectedSpace D := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨C⟩ := PathCover.universal D inferInstance inferInstance hsc
  obtain ⟨e,he⟩ := surjective_of_pointedCover C.covering 1
  obtain ⟨g,t,q,hq⟩ := groupOnBasedCover C.projection C.covering e he
  exact ⟨C.total,C.topology,g,t,C.simplyConnected,q,hq⟩

end ComplexFiberBundle.Algebra.LieGroups
end
