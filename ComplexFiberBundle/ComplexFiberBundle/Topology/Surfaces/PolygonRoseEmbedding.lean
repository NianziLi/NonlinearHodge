import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import ComplexFiberBundle.Topology.Surfaces.PolygonSurfacePointMotion

/-! The actual rose of the double mapping cylinder is the boundary skeleton
of the positive polygon. The two stalks of a letter run from the vertex
towards the same midpoint. -/
noncomputable section
open Set
open scoped unitInterval
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open NzLean.HolomorphicConnections.PolygonEdgePresentation
  (Isolated endA endB Rose half vtx halfEdge blend Letter)
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

set_option maxHeartbeats 2400000

variable {g : ℕ}

/-- Place a letter index in the block indexing the fan of the polygon. -/
def roseBlock (b : Fin g) : Block g := ⟨b.val,b.isLt.trans_le (le_max_left _ _)⟩

private def forwardSide (e : Letter g) : Side g :=
  (roseBlock e.1,if e.2 then 1 else 0)

private theorem forwardSide_inj : Function.Injective (forwardSide (g := g)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ : a = c := Fin.ext (congrArg (fun z : Side g => z.1.val) h)
  subst c
  have h₂ := congrArg Prod.snd h
  cases b <;> cases d <;> simp [forwardSide] at h₂ ⊢

private theorem forwardSide_ne (e f : Letter g) :
    forwardSide f ≠ pairedSide (forwardSide e) := by
  intro h
  have ht := congrArg Prod.snd h
  rcases e with ⟨b,u⟩
  rcases f with ⟨c,v⟩
  cases u <;> cases v <;> simp [forwardSide,pairedSide] at ht

private def stalkTime (j : Bool) : C(I,I) := blend (if j then 1 else 0) half

private theorem stalkTime_first (t : I) : (stalkTime false t : ℝ) = (t:ℝ) / 2 := by
  change (1 - (t:ℝ)) * 0 + (t:ℝ) * (1/2) = _
  ring

private theorem stalkTime_last (t : I) : (stalkTime true t : ℝ) = 1 - (t:ℝ) / 2 := by
  change (1 - (t:ℝ)) * 1 + (t:ℝ) * (1/2) = _
  ring

private def roseFn (g : ℕ) : Rose (Letter g) → Space g .polygon
  | .l _ => .rim (PolygonFace.vertex g)
  | .r e => followSide (forwardSide e.val) half
  | .m z t _ _ => followSide (forwardSide z.val.1) (stalkTime z.val.2 t)

private theorem roseBand (z : Isolated (Letter g × Bool)) (t : I) :
    roseFn g (PolygonEdgePresentation.Tube.band (endA (Letter g)) (endB (Letter g)) (z,t)) =
      followSide (forwardSide z.val.1) (stalkTime z.val.2 t) := by
  by_cases h₀ : t = 0
  · subst t
    rw [PolygonEdgePresentation.Tube.bandZero,stalkTime,PolygonEdgePresentation.blendStart]
    change Space.rim (PolygonFace.vertex g) = _
    split
    · exact (followSide_loop _).2.2.2.symm
    · exact (followSide_loop _).2.2.1.symm
  by_cases h₁ : t = 1
  · subst t
    rw [PolygonEdgePresentation.Tube.bandOne,stalkTime,PolygonEdgePresentation.blendEnd]
    rfl
  rw [PolygonEdgePresentation.Tube.bandMid _ _ _ _ h₀ h₁]
  rfl

/-- The continuous map identifies stalk midpoints and traverses each positive
side at unit speed in the edge parameter. -/
def polygonRose (g : ℕ) : C(Rose (Letter g), Space g .polygon) := by
  refine ⟨roseFn g,?_⟩
  apply PolygonEdgePresentation.Tube.test
  · exact continuous_of_discreteTopology
  · exact continuous_of_discreteTopology
  let d : C(Isolated (Letter g × Bool), C(I,Space g .polygon)) :=
    ⟨fun z => ⟨followSide (forwardSide z.val.1) ∘ stalkTime z.val.2,
      (followSide_continuous _).comp (stalkTime _).continuous⟩,continuous_of_discreteTopology⟩
  have he : (fun p => roseFn g (PolygonEdgePresentation.Tube.band (endA (Letter g)) (endB (Letter g)) p)) =
      ⇑d.uncurry := funext fun p => roseBand p.1 p.2
  rw [he]
  exact d.uncurry.continuous

theorem polygonRose_vertex (g : ℕ) :
    polygonRose g (vtx (Letter g)) = Space.rim (PolygonFace.vertex g) := rfl

private theorem roseHalfEdge (e : Letter g) (j : Bool) (t : I) :
    polygonRose g (halfEdge e j t) = followSide (forwardSide e) (stalkTime j t) :=
  roseBand ⟨(e,j)⟩ t

private theorem roseForward (e : Letter g) (t : I) :
    polygonRose g (PolygonEdgePresentation.edge e t) = followSide (forwardSide e) t := by
  rw [PolygonEdgePresentation.edge,Path.trans_apply]
  split
  · rw [roseHalfEdge]
    apply congrArg (followSide _)
    apply Subtype.ext
    rw [stalkTime_first]
    change 2 * (t:ℝ) / 2 = _
    ring
  · rw [Path.symm_apply,Function.comp_apply,roseHalfEdge]
    apply congrArg (followSide _)
    apply Subtype.ext
    rw [stalkTime_last]
    change 1 - (1 - (2 * (t:ℝ) - 1)) / 2 = _
    ring

private theorem edgeOnStalk {A : Type} (e : A) (j : Bool) (t : I) :
    PolygonEdgePresentation.edge e (stalkTime j t) = halfEdge e j t := by
  cases j
  · rw [PolygonEdgePresentation.edge,Path.trans_apply]
    split
    · apply congrArg (halfEdge e false)
      apply Subtype.ext
      change 2 * (stalkTime false t : ℝ) = (t:ℝ)
      rw [stalkTime_first]
      ring
    · rename_i h
      rw [stalkTime_first] at h
      exfalso
      linarith [t.property.2]
  · rw [PolygonEdgePresentation.edge,Path.trans_apply]
    split
    · rename_i h
      rw [stalkTime_last] at h
      have ht : t = 1 := by
        apply Subtype.ext
        change (t:ℝ) = 1
        linarith [t.property.2]
      refine Eq.trans ?_ (show (PolygonEdgePresentation.Tube.r ⟨e⟩ : Rose A) = halfEdge e true t by rw [ht,Path.target])
      refine Eq.trans ?_ (halfEdge e false).target
      apply congrArg (halfEdge e false)
      apply Subtype.ext
      change 2 * (stalkTime true t : ℝ) = 1
      rw [stalkTime_last,ht]
      change 2 * (1 - (1:ℝ) / 2) = 1
      ring
    · rw [Path.symm_apply]
      apply congrArg (halfEdge e true)
      apply Subtype.ext
      change 1 - (2 * (stalkTime true t : ℝ) - 1) = (t:ℝ)
      rw [stalkTime_last]
      ring

/-- Every point of the double mapping cylinder lies on the vertex or
in the interior of one of its parametrized edge loops. -/
theorem rosePointCases {A : Type} (x : Rose A) :
    x = vtx A ∨ ∃ e : A, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ x = PolygonEdgePresentation.edge e t := by
  suffices hx : x = vtx A ∨ ∃ e : A, ∃ t : I, x = PolygonEdgePresentation.edge e t by
    rcases hx with h|⟨e,t,rfl⟩
    · exact Or.inl h
    by_cases h₀ : t = 0
    · rw [h₀,Path.source]
      exact Or.inl rfl
    by_cases h₁ : t = 1
    · rw [h₁,Path.target]
      exact Or.inl rfl
    exact Or.inr ⟨e,t,h₀,h₁,rfl⟩
  cases x with
  | l a =>
    rcases a with ⟨⟨⟩⟩
    exact Or.inl rfl
  | r b =>
    refine Or.inr ⟨b.val,stalkTime false 1,?_⟩
    rw [edgeOnStalk,Path.target]
  | m z t h₀ h₁ =>
    refine Or.inr ⟨z.val.1,stalkTime z.val.2 t,?_⟩
    rw [edgeOnStalk]
    exact (PolygonEdgePresentation.Tube.bandMid (endA A) (endB A) z t h₀ h₁).symm

private theorem sidePointFan (i : Side g) (t : I) :
    (sidePoint i t).val = fanToDisk (edge i t) := by
  apply Subtype.ext
  funext k
  change alongSide i t k = tri i (1-(t:ℝ)) t k
  simp only [alongSide,corner,basisPoint,tri]
  split_ifs <;> ring

private theorem sectorFan (i : Side g) (t : I) :
    diskSector (i,t,1) = fanToDisk (edge i t) := by
  apply Subtype.ext
  funext k
  change (1 - (1:ℝ)) * (centre g).val k + (1:ℝ) * (fanToDisk (edge i t)).val k = _
  rw [sub_self,zero_mul,one_mul,zero_add]

private theorem followFan (i : Side g) (t : I) :
    followSide i t = PolygonFace.chart .polygon (fanToDisk (edge i t)) := by
  unfold followSide
  rw [q_chart,sidePointFan]

/-- The sector at radius one is precisely the positively oriented side. -/
theorem sector_followSide (i : Side g) (t : I) :
    PolygonFace.chart .polygon (diskSector (i,t,1)) = followSide i t := by
  rw [sectorFan,followFan]

private theorem forwardEqual (e f : Letter g) (s t : I)
    (hs : s ≠ 0) (hs' : s ≠ 1)
    (h : followSide (forwardSide e) s = followSide (forwardSide f) t) :
    e = f ∧ s = t := by
  have hg : 1 ≤ g := by have := e.1.isLt; omega
  obtain ⟨F,_,hF⟩ := polygonFanRealization hg
  rw [followFan,followFan,← F.injective.eq_iff,hF,hF] at h
  have h' := (glued_iff hg edge edge_next edge_inj (edge (forwardSide e) s)
    (edge (forwardSide f) t)).mp h
  rcases h' with he|⟨i,j,hi,hj⟩|⟨i,r,hi,hj⟩
  · obtain ⟨hef,hst⟩ := edge_inj _ _ _ _ hs hs' he
    exact ⟨forwardSide_inj hef,hst⟩
  · exact False.elim (hs (edge_inj _ _ _ _ hs hs' hi).2)
  · obtain ⟨h₁,h₂⟩ := edge_inj _ _ _ _ hs hs' hi
    subst i r
    have h₀ : unitInterval.symm s ≠ 0 := fun h₀ =>
      hs' (by simpa using congrArg unitInterval.symm h₀)
    have h₁ : unitInterval.symm s ≠ 1 := fun h₁ =>
      hs (by simpa using congrArg unitInterval.symm h₁)
    exact False.elim (forwardSide_ne e f (edge_inj _ _ _ _ h₀ h₁ hj.symm).1.symm)

private theorem roseNonvertex (e : Letter g) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    polygonRose g (PolygonEdgePresentation.edge e t) ≠ polygonRose g (vtx (Letter g)) := by
  rw [roseForward,polygonRose_vertex]
  intro h
  exact h₀ (forwardEqual e e t 0 h₀ h₁ (h.trans (followSide_loop _).2.2.1.symm)).2

theorem polygonRose_injective (g : ℕ) : Function.Injective (polygonRose g) := by
  intro x y h
  rcases rosePointCases x with rfl|⟨e,s,hs,hs',rfl⟩ <;>
    rcases rosePointCases y with rfl|⟨f,t,ht,ht',rfl⟩
  · rfl
  · exact False.elim (roseNonvertex _ _ ht ht' h.symm)
  · exact False.elim (roseNonvertex _ _ hs hs' h)
  rw [roseForward,roseForward] at h
  obtain ⟨rfl,rfl⟩ := forwardEqual e f s t hs hs' h
  rfl

/-- Compactness follows from the finite parametrized edge cover including
the isolated vertex in the empty-alphabet case. -/
theorem polygonRose_compact (g : ℕ) : CompactSpace (Rose (Letter g)) := by
  have he : (univ : Set (Rose (Letter g))) =
      {vtx (Letter g)} ∪ ⋃ e : Letter g, Set.range (PolygonEdgePresentation.edge e) := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    rcases rosePointCases x with h|⟨e,t,_,_,ht⟩
    · exact Or.inl h
    exact Or.inr (mem_iUnion.mpr ⟨e,t,ht.symm⟩)
  constructor
  rw [he]
  exact isCompact_singleton.union (isCompact_iUnion fun e =>
    isCompact_range (PolygonEdgePresentation.edge e).continuous)

theorem polygonRose_isClosedEmbedding (g : ℕ) :
    Topology.IsClosedEmbedding (polygonRose g) := by
  let := polygonRose_compact g
  let := (polygonTopology g).2.1
  exact (polygonRose g).continuous.isClosedEmbedding (polygonRose_injective g)

/-- Each block traverses the two loops and then their inverses, in that order. -/
theorem polygonRose_sides (b : Fin g) (t : I) :
    PolygonFace.chart .polygon (diskSector ((roseBlock b,0),t,1)) =
      polygonRose g (PolygonEdgePresentation.edge (b,false) t) ∧
    PolygonFace.chart .polygon (diskSector ((roseBlock b,1),t,1)) =
      polygonRose g (PolygonEdgePresentation.edge (b,true) t) ∧
    PolygonFace.chart .polygon (diskSector ((roseBlock b,2),t,1)) =
      polygonRose g (PolygonEdgePresentation.edge (b,false) (unitInterval.symm t)) ∧
    PolygonFace.chart .polygon (diskSector ((roseBlock b,3),t,1)) =
      polygonRose g (PolygonEdgePresentation.edge (b,true) (unitInterval.symm t)) := by
  have hg : 0 < g := by have := b.isLt; omega
  have he : reverseTime (unitInterval.symm t) = t := unitInterval.symm_symm t
  obtain ⟨h₀,h₁⟩ := attaching_sides (roseBlock b) hg (unitInterval.symm t)
  rw [he] at h₀ h₁
  simp only [sector_followSide,roseForward]
  exact ⟨rfl,rfl,h₀.symm,h₁.symm⟩

/-- In genus zero the entire boundary is attached to the vertex. -/
theorem polygonRose_zero (i : Side 0) (t : I) :
    PolygonFace.chart .polygon (diskSector (i,t,1)) = Space.rim (PolygonFace.vertex 0) :=
  (sector_followSide i t).trans (attaching_sides_zero i t)

theorem polygonRose_outer (i : Side g) (t : I) :
    PolygonFace.chart .polygon (diskSector (i,t,1)) ∈ Set.range (polygonRose g) := by
  by_cases hz : g = 0
  · subst g
    exact ⟨vtx (Letter 0),(polygonRose_vertex 0).trans (polygonRose_zero i t).symm⟩
  rcases i with ⟨b,j⟩
  let a : Fin g := ⟨b.val,by have := b.isLt; omega⟩
  have hb : roseBlock a = b := Fin.ext rfl
  obtain ⟨h₀,h₁,h₂,h₃⟩ := polygonRose_sides a t
  rw [hb] at h₀ h₁ h₂ h₃
  have hj : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hj j with rfl | rfl | rfl | rfl
  · exact ⟨_,h₀.symm⟩
  · exact ⟨_,h₁.symm⟩
  · exact ⟨_,h₂.symm⟩
  · exact ⟨_,h₃.symm⟩

theorem polygonRose_lift (y : Rose (Letter g)) :
    ∃ (i : Side g) (t : I), PolygonFace.chart .polygon (diskSector (i,t,1)) =
      polygonRose g y := by
  rcases rosePointCases y with rfl|⟨e,t,_,_,rfl⟩
  · refine ⟨(firstBlock g,0),0,?_⟩
    rw [sector_followSide,polygonRose_vertex]
    exact (followSide_loop _).2.2.1
  exact ⟨forwardSide e,t,(sector_followSide _ _).trans (roseForward e t).symm⟩

theorem polygonRose_range (g : ℕ) :
    Set.range (polygonRose g) = skeleton g .polygon := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨i,t,h⟩ := polygonRose_lift y
    rw [← h,sector_followSide]
    exact (followSide_loop i).2.1 ⟨t,rfl⟩
  · rintro _ ⟨r,rfl⟩
    change Quot (@seam g) at r
    obtain ⟨z,rfl⟩ := Quot.exists_rep r
    have h : PolygonFace.chart .polygon z.val = Space.rim (attach g .polygon z) := by
      unfold PolygonFace.chart
      rw [dite_eq_left z.property]
    obtain ⟨⟨i,t,r⟩,hp⟩ := diskSector_surjective g z.val
    change Space.rim (attach g .polygon z) ∈ _
    have hr : r = 1 := (diskSectorBoundary i t r).mp (by rw [hp]; exact z.property)
    subst r
    rw [← h,← hp]
    exact polygonRose_outer i t

/-- The rose of the edge presentation embeds as precisely the one-skeleton
of the characteristic polygon, with both parametrizations explicitly related. -/
theorem polygonRose_embedding (g : ℕ) :
    ∃ W : C(Rose (Letter g), Space g .polygon), Function.Injective W ∧
      W (vtx (Letter g)) = Space.rim (PolygonFace.vertex g) ∧
      (∀ (i : Side g) (t : I), PolygonFace.chart .polygon (diskSector (i,t,1)) ∈ Set.range W) ∧
      (∀ y, ∃ (i : Side g) (t : I), PolygonFace.chart .polygon (diskSector (i,t,1)) = W y) ∧
      Set.range W = skeleton g .polygon ∧
      ∀ (b : Fin g) (t : I),
        PolygonFace.chart .polygon (diskSector ((roseBlock b,0),t,1)) =
          W (PolygonEdgePresentation.edge (b,false) t) ∧
        PolygonFace.chart .polygon (diskSector ((roseBlock b,1),t,1)) =
          W (PolygonEdgePresentation.edge (b,true) t) ∧
        PolygonFace.chart .polygon (diskSector ((roseBlock b,2),t,1)) =
          W (PolygonEdgePresentation.edge (b,false) (unitInterval.symm t)) ∧
        PolygonFace.chart .polygon (diskSector ((roseBlock b,3),t,1)) =
          W (PolygonEdgePresentation.edge (b,true) (unitInterval.symm t)) :=
  ⟨polygonRose g,polygonRose_injective g,polygonRose_vertex g,polygonRose_outer,
    polygonRose_lift,polygonRose_range g,polygonRose_sides⟩

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
