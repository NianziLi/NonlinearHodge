import ComplexFiberBundle.Topology.Surfaces.SurfaceNormalWord
import ComplexFiberBundle.Topology.Surfaces.PolygonSurfacePointMotion

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} {a b : α → I → RoundDisk}
  {w u v : List α} {x y : RoundDisk} {i j : α}

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {rev : α → α}
  {β : Type*} {r : β → β} {g : ℕ}

lemma Links.map_iff (a : α → I → RoundDisk) (f : β → α) (t : List β) :
    Links a (t.map f) x y ↔ Links (a ∘ f) t x y := by
  induction t generalizing x with
  | nil => rfl
  | cons k t ih => rw [List.map_cons, Links, Links, ih]; rfl

theorem Models.relabel (f : β → α) (t : List β) (hn : (t.map f).Nodup)
    (he : ∀ k, f (r k) = rev (f k)) (h : Models S rev (t.map f)) :
    Models S r t := by
  obtain ⟨a,q,ha,hq⟩ := h
  have mem (k : β) (hk : k ∈ t) : f k ∈ t.map f := List.mem_map.mpr ⟨k,hk,rfl⟩
  have hc : Frame t (a ∘ f) := by
    obtain ⟨z,hz⟩ := ha.closes
    refine ⟨fun i hi => ha.continuous _ (mem i hi),
      fun i hi => ha.injective _ (mem i hi),
      fun i hi => ha.on_circle _ (mem i hi),?_,
      fun i hi j hj s t hs e => List.inj_on_of_nodup_map hn hi hj
        (ha.separate _ (mem i hi) _ (mem j hj) s t hs e),
      fun i hi j hj e => List.inj_on_of_nodup_map hn hi hj
        (ha.starts _ (mem i hi) _ (mem j hj) e),
      z,(Links.map_iff a f t).mp hz⟩
    intro z hz
    obtain ⟨k,hk,u⟩ := ha.cover z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact ⟨i,hi,u⟩
  refine ⟨_,_,hc,hq.cont,hq.onto,?_,?_⟩
  · intro i hi s
    simp only [Function.comp_apply,he]
    exact hq.respects _ (mem i hi) s
  intro p hp
  refine hq.tests p ?_
  intro k hk s
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  rw [← he]
  exact hp i hi s

theorem Models.equiv [T2Space S] [T2Space T]
    (hw : PairedWord rev w) (h : Models S rev w) (k : Models T rev w) :
    Nonempty (S ≃ₜ T) := by
  obtain ⟨a,q,ha,hq⟩ := h
  obtain ⟨e⟩ := k.homeomorph hw ha
  exact ⟨hq.homeomorph.choose.symm.trans e⟩

/-- The ordered four occurrences of the two letters of each handle. -/
def blockSides (b : Block g) : List (Side g) := [(b,0),(b,1),(b,2),(b,3)]

def polygonWord (g : ℕ) : List (Side g) :=
  (List.finRange (max g 1)).flatMap (blockSides (g:=g))

lemma mem_polygonWord (i : Side g) : i ∈ polygonWord g := by
  rcases i with ⟨b,j⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,by simp,?_⟩
  fin_cases j <;> simp [blockSides]

def readPair (rev : α → α) (p : α × α) (j : Fin 4) : α :=
  match j.val with
  | 0 => p.1
  | 1 => p.2
  | 2 => rev p.1
  | _ => rev p.2

lemma readPair_paired (hi : Function.Involutive rev) (p : α × α)
    (b : Block g) (j : Fin 4) :
    readPair rev p (pairedSide (b,j)).2 = rev (readPair rev p j) := by
  fin_cases j
  · rfl
  · rfl
  · exact (hi p.1).symm
  · exact (hi p.2).symm

lemma polygonWord_label (hi : Function.Involutive rev) (l : List (α × α)) (hl : l ≠ []) :
    ∃ f : Side l.length → α,
      (polygonWord l.length).map f = l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2]) ∧
      ∀ k, f (pairedSide k) = rev (f k) := by
  have hpos : 0 < l.length := List.length_pos_iff.mpr hl
  have hmax : max l.length 1 = l.length := by omega
  let entry : Block l.length → α × α := fun b => l[b.val]'(by have := b.isLt; omega)
  have hlist : (List.finRange (max l.length 1)).map entry = l := by
    apply List.ext_getElem
    · simp [hmax]
    intro k hk hk'
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  let f : Side l.length → α := fun k => readPair rev (entry k.1) k.2
  refine ⟨f,?_,fun k => readPair_paired hi (entry k.1) k.1 k.2⟩
  let block : α × α → List α := fun p => [p.1,p.2,rev p.1,rev p.2]
  have hmap (l' : List (Block l.length)) :
      (l'.flatMap (blockSides (g:=l.length))).map f = (l'.map entry).flatMap block := by
    induction l' with
    | nil => rfl
    | cons b t ih =>
      rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.flatMap_cons]
      rfl
  exact (hmap _).trans (congrArg (fun t => t.flatMap block) hlist)

theorem Models.blocks (hi : Function.Involutive rev)
    (l : List (α × α)) (hl : l ≠ [])
    (hw : PairedWord rev (l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2])))
    (h : Models S rev (l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2]))) :
    PairedWord pairedSide (polygonWord l.length) ∧
      Models S pairedSide (polygonWord l.length) := by
  obtain ⟨f,he,hf⟩ := polygonWord_label hi l hl
  rw [← he] at hw h
  exact ⟨⟨List.Nodup.of_map f hw.1,fun _ _ => mem_polygonWord _⟩,
    Models.relabel f _ hw.1 hf h⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
