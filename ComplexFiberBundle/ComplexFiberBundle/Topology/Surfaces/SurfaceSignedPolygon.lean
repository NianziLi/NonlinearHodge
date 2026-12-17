import ComplexFiberBundle.Topology.Surfaces.SurfaceFreeSides
import ComplexFiberBundle.Topology.Surfaces.CircularOrientation

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A finite cyclic word of actual disk boundary arcs. The mate and the
two signs encode a common parametrization of each pair. -/
structure SignedPolygon (n : ℕ) where
  positive : 0 < n
  arc : Fin n → I → RoundDisk
  pieces : CirclePieces (fun i t => (arc i t).val)
  consecutive : ∀ i j : Fin n, j.val = (i.val + 1) % n → arc i 1 = arc j 0
  mate : Fin n → Fin n
  twice : Function.Involutive mate
  distinct : ∀ i, mate i ≠ i
  sign : Fin n → Bool

namespace SignedPolygon
variable {n : ℕ} (w : SignedPolygon n)

/-- The relation is independent of the ambient Riemann surface and its
tile partition. Signs on the two copies of an edge are read separately. -/
def wordStep (x y : RoundDisk) : Prop :=
  ∃ i t, w.arc i (turn (w.sign i) t) = x ∧ w.arc (w.mate i) (turn (w.sign (w.mate i)) t) = y

abbrev realization := Quotient (Relation.EqvGen.setoid w.wordStep)

lemma wordStep_iff (x y : RoundDisk) :
    w.wordStep x y ↔ ∃ (i : Fin n) (s : I), w.arc i s = x ∧
      w.arc (w.mate i) (if w.sign i = w.sign (w.mate i) then s else σ s) = y := by
  have eq (a b : Bool) (t : I) :
      turn b (turn a t) = if a = b then t else σ t := by
    cases a <;> cases b <;> simp [turn]
  constructor
  · rintro ⟨i,t,rfl,rfl⟩
    exact ⟨i,turn (w.sign i) t,rfl,by rw [← eq,turn_twice]⟩
  · rintro ⟨i,t,rfl,rfl⟩
    exact ⟨i,turn (w.sign i) t,by rw [turn_twice],by rw [eq]⟩
end SignedPolygon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {o : PatchTile S} {B : Set (Set S)} {f : TilePoints R → RoundDisk}
variable [T2Space S]

theorem FreeSide.orient (h : EdgePartition F R V) (d : OneDisk R V o B f) :
    ∃ bit : FreeSide R V B → Bool,
      CirclePieces (fun (i : FreeSide R V B) t => (i.raw h f (turn (bit i) t)).val) := by
  have ht (i : FreeSide R V B) := choose_direction (a := fun t => (i.raw h f t).val)
    (continuous_subtype_val.comp (i.raw_continuous h d))
    (Subtype.val_injective.comp (i.raw_injective h d)) (i.raw_circle h d)
  choose bit hb using ht
  refine ⟨bit,fun i => continuous_subtype_val.comp
    ((i.raw_continuous h d).comp (turn_continuous _)),
    fun i => Subtype.val_injective.comp ((i.raw_injective h d).comp
      (Function.LeftInverse.injective (turn_twice (bit i)))),fun i _ => i.raw_circle h d _,?_,?_,hb⟩
  · intro z hz
    obtain ⟨i,t,e⟩ := FreeSide.cover h d hz
    exact ⟨i,turn (bit i) t,by rw [turn_twice,e]⟩
  · intro i j s t hs e
    exact i.raw_unique h d (turn_inside _ hs) (Subtype.ext e)

theorem OneDisk.to_polygon (h : EdgePartition F R V) (d : OneDisk R V o B f) :
    ∃ n : ℕ, ∃ w : SignedPolygon n, w.wordStep = Remainder V B f ∧
      ∃ e : Fin n ≃ FreeSide R V B,
        (∀ i, e (w.mate i) = (e i).mate h) ∧
        (∀ i t, w.arc i (turn (w.sign i) t) = (e i).raw h f t) := by
  have := FreeSide.finite (B := B) h
  obtain ⟨bit,hp⟩ := FreeSide.orient h d
  obtain ⟨n,hn,e,he⟩ := hp.cyclic
  let a : Fin n → I → RoundDisk := fun i t => (e i).raw h f (turn (bit (e i)) t)
  let p : Fin n → Fin n := fun i => e.symm ((e i).mate h)
  have pm (i) : e (p i) = (e i).mate h := e.apply_symm_apply _
  have hp₁ : Function.Involutive p := by
    intro i
    apply e.injective
    rw [pm,pm,FreeSide.mate_twice]
  have hp₂ (i) : p i ≠ i := fun hh => (e i).mate_ne h ((pm i).symm.trans (congrArg e hh))
  have ha : CirclePieces (fun i t => (a i t).val) := by
    refine ⟨fun i => hp.continuous (e i),fun i => hp.injective (e i),
      fun i => hp.on_circle (e i),?_,?_,fun i => hp.positive (e i)⟩
    · intro z hz
      obtain ⟨j,t,hj⟩ := hp.cover z hz
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,t,hj⟩
    · intro i j s t hs hst
      exact e.injective (hp.separate (e i) (e j) s t hs hst)
  let w : SignedPolygon n := ⟨hn,a,ha,fun i j hij => Subtype.ext (he i j hij),p,hp₁,hp₂,bit ∘ e⟩
  have hv (i : Fin n) (t : I) : w.arc i (turn (w.sign i) t) = (e i).raw h f t := by
    change (e i).raw h f (turn (bit (e i)) (turn (bit (e i)) t)) = _
    rw [turn_twice]
  refine ⟨n,w,?_,e,pm,hv⟩
  funext x y
  apply propext
  rw [FreeSide.remainder h]
  have hm (i) : e (w.mate i) = (e i).mate h := pm i
  constructor
  · rintro ⟨i,t,rfl,rfl⟩
    exact ⟨e i,t,(hv i t).symm,by rw [hv,hm]⟩
  · rintro ⟨j,t,rfl,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,t,hv i t,by rw [hv,hm]⟩

theorem compactSurfacePolygon [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [CompactSpace S] [ConnectedSpace S] :
    ∃ n : ℕ, ∃ w : SignedPolygon n, Nonempty (w.realization ≃ₜ S) := by
  obtain ⟨F,R,V,h,o,_,B,f,d⟩ := connectedSurfaceDisk (S := S)
  obtain ⟨n,w,he,_⟩ := d.to_polygon h
  obtain ⟨g,_⟩ := d.surface
  refine ⟨n,w,?_⟩
  unfold SignedPolygon.realization
  rw [he]
  exact ⟨g⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
