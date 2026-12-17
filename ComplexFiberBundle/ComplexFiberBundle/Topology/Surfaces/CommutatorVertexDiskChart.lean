import ComplexFiberBundle.Topology.Surfaces.FanResult
import ComplexFiberBundle.Topology.Surfaces.FanExtrema
import ComplexFiberBundle.Topology.Surfaces.FanWedge
import ComplexFiberBundle.Topology.Surfaces.FanEdges
import ComplexFiberBundle.Topology.Surfaces.FanFiber
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/-- Model for the adjunction space obtained by eliminating the bouquet.
Each bouquet parameter has a representative on its positive side.
The occurrence on its negative side is identified by parameter reversal.
Consecutive sides already share their endpoints in the fan, and
`vertexImages` proves that all the vertices coalesce. -/
abbrev FanSurface (g : ℕ) := Quot (sideIdentification (edge (g:=g)))

def fanQ : Fan g → FanSurface g := Quot.mk _

def fanVertex (g : ℕ) : FanSurface g := fanQ (edge (firstBlock g,0) 0)

theorem wedge_out (i : Side g) (r : I) :
    wedge i 1 r = tri i (1-(r:ℝ)/4) ((r:ℝ)/4) := by
  unfold wedge
  rw [ite_eq_right (by norm_num : ¬ ((1:I):ℝ) ≤ 1/2)]
  norm_num

theorem wedge_in (i : Side g) (r : I) :
    wedge i 0 r = tri (prevSide i) ((r:ℝ)/4) (1-(r:ℝ)/4) := by
  unfold wedge
  rw [ite_eq_left (by norm_num : ((0:I):ℝ) ≤ 1/2)]
  simp

theorem wedge_zero (i : Side g) (s : I) : wedge i s 0 = (edge i 0).val := by
  unfold wedge
  split
  · funext k
    simp [tri, edge]
  · simp [edge]

theorem wedge_join (i : Side g) (r : I) (x y : Fan g) (hx:x.val = wedge i 1 r)
    (hy:y.val = wedge (cornerStep i) 0 r) : fanQ x = fanQ y := by
  have hr : (r:ℝ)/4 ≤ 1 := by linarith [r.2.2]
  let v : I := ⟨(r:ℝ)/4, by constructor <;> linarith [r.2.1]⟩
  apply Quot.sound
  refine ⟨i, v, unitInterval.symm v, rfl, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [hx, wedge_out]
    rfl
  · rw [hy, wedge_in, cornerStep, fan_prev_next]
    change _ = tri _ (1 - (1 - (r:ℝ)/4)) (1 - (r:ℝ)/4)
    rw [sub_sub_cancel]

theorem peak_edge (i : Side g) (t : I) :
    peak (edge i t) = max (1-(t:ℝ)) (t:ℝ) :=
  peak_tri _ i _ _ (sub_nonneg.mpr t.2.2) t.2.1 rfl

theorem peak_point (i : Side g) (s r : I) :
    peak (point i s r) = 1-(r:ℝ)/4 := by
  have hr : 0 ≤ (r:ℝ)/4 := by linarith [r.2.1]
  have hr' : 0 ≤ 1-(r:ℝ)/4 := by linarith [r.2.2]
  have h : (point i s r).val = wedge i s r := rfl
  unfold wedge at h
  split at h
  · rw [peak_tri _ _ _ _ (mul_nonneg hr (by linarith)) hr' h]
    exact max_eq_right (by nlinarith [r.2.1, r.2.2, s.2.1])
  · rw [peak_tri _ _ _ _ hr' (mul_nonneg hr (by linarith)) h]
    exact max_eq_left (by nlinarith [r.2.1, r.2.2, s.2.2])

theorem peak_rel (x y : Fan g) (hr : sideIdentification edge x y) :
    peak x = peak y := by
  rcases hr with ⟨i,t,u,hu,rfl,rfl⟩
  rw [peak_edge, peak_edge, hu, sub_sub_cancel, max_comm]

def surfacePeak : FanSurface g → ℝ := Quot.lift peak peak_rel

def diskParam (p : Side g × I × I) :
    {y : FanSurface g // 3/4 ≤ surfacePeak y} :=
  ⟨fanQ (point p.1 p.2.1 p.2.2), by
    change 3/4 ≤ peak (point _ _ _)
    rw [peak_point]
    linarith [p.2.2.2.2]⟩

theorem diskParam_fiber (hg : 1 ≤ g) (i j : Side g) (s t r u : I)
    (h : diskParam (i,s,r) = diskParam (j,t,u)) :
    r = u ∧ (r = 0 ∨ cornerClass (i,s) = cornerClass (j,t)) := by
  have hp : peak (point i s r) = peak (point j t u) :=
    congrArg surfacePeak (congrArg Subtype.val h)
  rw [peak_point, peak_point] at hp
  have he : r = u := Subtype.ext (by linarith : (r:ℝ) = (u:ℝ))
  subst u
  refine ⟨rfl, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  have hh := (glued_iff hg edge edge_next edge_inj (point i s r) (point j t r)).mp
    (congrArg Subtype.val h)
  rcases hh with h' | ⟨k,l,hk,hl⟩ | ⟨k,v,hk,hl⟩
  · obtain ⟨rfl,rfl⟩ := ((point_inj _ _ _ _ _ _ h').2.resolve_left hr)
    rfl
  · exact wedge_fiber wedge_edge i j s t r hr
      (.inl ⟨k,l,congrArg Subtype.val hk,congrArg Subtype.val hl⟩)
  · exact wedge_fiber wedge_edge i j s t r hr
      (.inr ⟨k,v,congrArg Subtype.val hk,congrArg Subtype.val hl⟩)

theorem diskParam_surj : Function.Surjective (diskParam (g:=g)) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := Quot.mk_surjective y
  obtain ⟨i,s,r,h⟩ := wedge_surj x hy
  have he : x = point i s r := Subtype.ext h
  exact ⟨(i,s,r),Subtype.ext (congrArg fanQ he.symm)⟩

/-- The fan of a commutator polygon has an explicit disk chart at its
vertex, with radial variable four times the complement of the maximal
peripheral coordinate. -/
theorem commutatorVertexDiskChart (hg : 1 ≤ g) :
    IsOpen (fanQ '' {x : Fan g | 3/4 < peak x}) ∧
    ∃ h : (fanQ '' {x : Fan g | 3/4 ≤ peak x}) ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∃ y : ↥(fanQ '' {x : Fan g | 3/4 ≤ peak x}), y.val = fanVertex g ∧ (h y : ℂ) = 0) ∧
      (∀ (y : ↥(fanQ '' {x : Fan g | 3/4 ≤ peak x})) x,
        y.val = fanQ x → ‖(h y : ℂ)‖ = 4 * (1 - peak x)) ∧
      (fun y => (h y : ℂ)) '' {y | y.val ∈ fanQ '' {x : Fan g | 3/4 < peak x}} =
        Metric.ball (0 : ℂ) 1 := by
  let _ : T2Space (FanSurface g) := glued_t2 hg edge edge_next edge_inj edge_ct
  refine fan_result fanQ surfacePeak (continuous_quot_lift peak_rel peak_ct)
    (fun _ => rfl) (fanVertex g) ?_ Quot.mk_surjective ?_
  · change peak (edge (firstBlock g,0) 0) = 1
    rw [peak_edge]
    norm_num
  have hc : Continuous (diskParam (g:=g)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (continuous_quot_mk.comp (point_ct i)).subtype_mk _
  have join (i : Side g) (r : I) :
      diskParam (i,1,r) = diskParam (cornerStep i,0,r) :=
    Subtype.ext (wedge_join i r (point i 1 r) (point (cornerStep i) 0 r) rfl rfl)
  have zero (i j : Side g) (s t : I) : diskParam (i,s,0) = diskParam (j,t,0) := by
    apply Subtype.ext
    change fanQ (point i s 0) = fanQ (point j t 0)
    rw [show point i s 0 = edge i 0 from Subtype.ext (wedge_zero i s),
        show point j t 0 = edge j 0 from Subtype.ext (wedge_zero j t)]
    exact vertexImages hg (fun k => edge k 0) edge (fun _ => rfl) edge_next i j
  obtain ⟨h,hh⟩ := fanDisk hg diskParam hc diskParam_surj join zero (diskParam_fiber hg)
  refine ⟨h, ?_⟩
  intro y
  obtain ⟨⟨i,s,r⟩,rfl⟩ := diskParam_surj y
  rw [hh]
  change (r:ℝ) = 4 * (1 - peak (point i s r))
  rw [peak_point]
  ring

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
