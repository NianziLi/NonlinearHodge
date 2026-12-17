import ComplexFiberBundle.Topology.Surfaces.PolygonSurfacePointMotion

noncomputable section

open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped unitInterval

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan

set_option maxHeartbeats 2400000

variable {g : ℕ}

def fanTriangle (i : Side g) (p : I × I) : Space g .polygon :=
  PolygonFace.chart .polygon (diskSector (i,p))

def fanSpoke (i : Side g) (r : I) : Space g .polygon := fanTriangle i (0,r)

/-- The positive occurrence of a letter in the commutator word. -/
def directSide (e : Edge g .polygon) : Side g :=
  (⟨e.1.val, lt_of_lt_of_le e.1.isLt (le_max_left g 1)⟩, if e.2 then 1 else 0)

def fanRim (e : Edge g .polygon) (s : I) : Space g .polygon :=
  fanTriangle (directSide e) (s,1)

theorem directSide_label (e : Edge g .polygon) :
    letter (directSide e) .polygon = some (e,false) := by
  change Fin g × Bool at e
  rcases e with ⟨k,b⟩
  let i : Block g := ⟨k.val, lt_of_lt_of_le k.isLt (le_max_left g 1)⟩
  have h := block_letters i k.isLt
  cases b
  · exact h.1
  · exact h.2.1

theorem fanTriangle_cont (i : Side g) : Continuous (fanTriangle i) :=
  (chart_continuous g .polygon).comp ((diskSector_continuous g).comp
    (continuous_const.prodMk continuous_id))

theorem fanSpoke_cont (i : Side g) : Continuous (fanSpoke i) :=
  (fanTriangle_cont i).comp (continuous_const.prodMk continuous_id)

theorem fanRim_cont (e : Edge g .polygon) : Continuous (fanRim e) :=
  (fanTriangle_cont (directSide e)).comp (continuous_id.prodMk continuous_const)

theorem fanTriangle_inj (g : ℕ) : Function.Injective (fanTriangle (g := g)) := by
  intro i j hij
  let t : I := ⟨1/2, by norm_num⟩
  have ht : t ≠ 0 := fun h => by
    have : (1 : ℝ)/2 = 0 := congrArg Subtype.val h
    norm_num at this
  have ht' : t ≠ 1 := fun h => by
    have : (1 : ℝ)/2 = 1 := congrArg Subtype.val h
    norm_num at this
  let p : Inside g := ⟨diskSector (j,t,t), mt (diskSectorBoundary j t t).mp ht'⟩
  have he : diskSector (i,t,t) = diskSector (j,t,t) :=
    (chart_eq_face .polygon _ p).mp ((congrFun hij (t,t)).trans (chart_inside .polygon p))
  exact (edge_inj i j t t ht ht' (((diskSectorFiber i j t t t t).mp he).2.resolve_left ht)).1

private theorem sector_formula (i : Side g) (s r : I) :
    (diskSector (i,s,r)).val =
      tri i ((1 - (s : ℝ)) * (r : ℝ)) ((s : ℝ) * (r : ℝ)) := by
  funext k
  change (1 - (r : ℝ)) * (if k = none then (1 : ℝ) else 0) +
    (r : ℝ) * tri i (1 - (s : ℝ)) (s : ℝ) k =
      tri i ((1 - (s : ℝ)) * (r : ℝ)) ((s : ℝ) * (r : ℝ)) k
  unfold tri
  split_ifs <;> ring

theorem sector_iff (i : Side g) (x : Disk g) :
    triangle i x.val ↔ ∃ s r, diskSector (i,s,r) = x := by
  constructor
  · intro hi
    obtain ⟨he,hl⟩ := diskTriangleCoordinates x i hi
    let a := x.val (some i)
    let b := x.val (some (nextSide i))
    have ha : 0 ≤ a := x.property.1 _
    have hb : 0 ≤ b := x.property.1 _
    let r : I := ⟨a + b, add_nonneg ha hb, hl⟩
    obtain ⟨s,hs⟩ : ∃ s : I, (s : ℝ) * (r : ℝ) = b := by
      by_cases hz : a + b = 0
      · refine ⟨0, ?_⟩
        change (0 : ℝ) * (a + b) = b
        rw [zero_mul]
        linarith
      · have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
        let s : I := ⟨b / (a + b), div_nonneg hb hp.le,
          (div_le_iff₀ hp).mpr (by linarith)⟩
        exact ⟨s, div_mul_cancel₀ b hz⟩
    have hs' : (1 - (s : ℝ)) * (r : ℝ) = a := by
      rw [sub_mul, one_mul, hs]
      change a + b - b = a
      ring
    refine ⟨s,r,Subtype.ext ?_⟩
    rw [sector_formula, hs', hs]
    exact he.symm
  · rintro ⟨s,r,rfl⟩ j hj hk
    simp [sector_formula,tri,hj,hk]

theorem fanTriangle_left (i : Side g) (r : I) :
    fanTriangle i (0,r) = fanSpoke i r := rfl

theorem fanTriangle_right (i : Side g) (r : I) :
    fanTriangle i (1,r) = fanSpoke (nextSide i) r :=
  congrArg (PolygonFace.chart .polygon)
    ((diskSectorFiber i (nextSide i) 1 0 r r).mpr ⟨rfl, Or.inr (edge_next i)⟩)

theorem fanTriangle_bottom (i : Side g) (s : I) :
    fanTriangle i (s,0) = PolygonFace.chart .polygon (centre g) := by
  apply congrArg (PolygonFace.chart .polygon)
  apply Subtype.ext
  funext k
  simp [sector_formula, tri, centre, basisPoint]

private def sectorBoundary (i : Side g) (s : I) : Boundary g :=
  ⟨diskSector (i,s,1), (diskSectorBoundary i s 1).mpr rfl⟩

private theorem sector_top (i : Side g) (s : I) :
    fanTriangle i (s,1) = Space.rim (attach g .polygon (sectorBoundary i s)) := by
  unfold fanTriangle PolygonFace.chart
  exact dite_eq_left (sectorBoundary i s).property

private theorem sector_parameter (i : Side g) (b : Bool) (s : I) :
    edgeParameter i b (sectorBoundary i s) = if b then 1 - s.val else s.val := by
  cases b <;> simp [edgeParameter, sectorBoundary, sector_formula, tri_left, tri_right]

theorem fanTriangle_top {i : Side g} {e : Edge g .polygon} {b : Bool}
    (h : letter i .polygon = some (e,b)) (s : I) :
    fanTriangle i (s,1) = fanRim e (if b then σ s else s) := by
  unfold fanRim
  rw [sector_top, sector_top]
  apply congrArg (@Space.rim g .polygon)
  apply Quot.sound (r := @seam g)
  refine Or.inr (Or.inr ⟨i, directSide e, e, b, false,
    (sector_iff i _).mpr ⟨s,1,rfl⟩, (sector_iff (directSide e) _).mpr
      ⟨if b then σ s else s,1,rfl⟩, h, directSide_label e, ?_⟩)
  rw [sector_parameter, sector_parameter]
  cases b <;> rfl

theorem fanTriangle_null {i : Side g} (h : letter i .polygon = none) (s : I) :
    fanTriangle i (s,1) = Space.rim (vertex g) := by
  have hz : g = 0 := by
    by_contra hn
    have hb : i.1.val < max g 1 := i.1.isLt
    have ht : i.1.val < g := by omega
    simp [letter,ht] at h
  subst g
  rw [sector_top]
  exact congrArg (@Space.rim 0 .polygon) (attach_zero _ _)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
