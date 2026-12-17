import ComplexFiberBundle.Topology.Surfaces.WordClock
import ComplexFiberBundle.Topology.Surfaces.PolygonRoseEmbedding
import ComplexFiberBundle.Topology.Surfaces.PolygonClockDisk

noncomputable section
open scoped unitInterval
open Set Metric
open NzLean.HolomorphicConnections
open PolygonFace
open PolygonEdgePresentation
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {g : ℕ}

def rimReading (g : ℕ) (D : RoundDisk → Space g .polygon) (u : ℝ) : Space g .polygon :=
  D ⟨(Circle.exp ((u / (4 * (max g 1 : ℕ))) * (2 * Real.pi)) : ℂ),
    sphere_subset_closedBall (Circle.exp _).property⟩

def Tracks (g : ℕ) (d : ℝ → Space g .polygon) : Prop :=
  ∀ (i : Side g) (t : I),
    d (4 * i.1.val + i.2.val + t.val) =
      PolygonFace.chart .polygon (diskSector (i,t,1))

theorem track_commutator (d : ℝ → Space g .polygon) (hd : Tracks g d) (b : Fin g) :
    Traverses (polygonRose g) d (blockLoop b) (4 * b.val) (4 * (b.val + 1 : ℝ)) := by
  let x : ℝ := 4 * b.val
  let a := PolygonEdgePresentation.edge (b,false)
  let c := PolygonEdgePresentation.edge (b,true)
  have h₀ : Traverses (polygonRose g) d a x (x + 1) := by
    apply Traverses.step
    intro t
    have h := (hd (roseBlock b,0) t).trans (polygonRose_sides b t).1
    change d (x + ((0 : Fin 4).val : ℝ) + t.val) = polygonRose g (a t) at h
    simpa using h.symm
  have h₁ : Traverses (polygonRose g) d c (x+1) (x+1+1) := by
    apply Traverses.step
    intro t
    have h := (hd (roseBlock b,1) t).trans (polygonRose_sides b t).2.1
    change d (x + ((1 : Fin 4).val : ℝ) + t.val) = polygonRose g (c t) at h
    simpa using h.symm
  have h₂ : Traverses (polygonRose g) d a.symm (x+1+1) (x+1+1+1) := by
    apply Traverses.step
    intro t
    have h := (hd (roseBlock b,2) t).trans (polygonRose_sides b t).2.2.1
    change d (x + ((2 : Fin 4).val : ℝ) + t.val) = polygonRose g (a.symm t) at h
    rw [← h]
    congr 1
    norm_num
    ring
  have h₃ : Traverses (polygonRose g) d c.symm (x+1+1+1) (x+1+1+1+1) := by
    apply Traverses.step
    intro t
    have h := (hd (roseBlock b,3) t).trans (polygonRose_sides b t).2.2.2
    change d (x + ((3 : Fin 4).val : ℝ) + t.val) = polygonRose g (c.symm t) at h
    rw [← h]
    congr 1
    norm_num
    ring
  rw [show 4 * (b.val + 1 : ℝ) = x+1+1+1+1 by unfold x; ring]
  exact ((h₀.join h₁).join h₂).join h₃


/-- For a positive number of handles the word traverses one full turn.
For the empty word every point of the circular rim has the same image. -/
theorem reading_parameter (D : RoundDisk → Space g .polygon)
    (hd : Tracks g (rimReading g D))
    (hzero : g = 0 → ∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 →
        D z = polygonRose g (vtx (Letter g))) :
    ∃ a : I → I, Continuous a ∧ Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧
      ∀ t : I, polygonRose g (PolygonEdgePresentation.attach (boundary g)
        (PolygonEdgePresentation.edge () t)) =
        D ⟨(Circle.exp ((a t).val * (2 * Real.pi)) : ℂ),
          sphere_subset_closedBall (Circle.exp _).property⟩ := by
  by_cases hg : g = 0
  · subst g
    refine ⟨id,continuous_id,monotone_id,rfl,rfl,fun t => ?_⟩
    let c := Circle.exp (t.val * (2 * Real.pi))
    let z : RoundDisk := ⟨c.val,sphere_subset_closedBall c.property⟩
    refine Eq.trans ?_ (hzero rfl z c.property).symm
    apply congrArg (polygonRose 0)
    suffices ∀ y : Rose (Letter 0), y = vtx (Letter 0) from this _
    intro y
    rcases rosePointCases y with h|⟨b,_,_⟩
    · exact h
    · exact Fin.elim0 b.1
  have hg' : 0 < g := Nat.pos_of_ne_zero hg
  have hv : (0:ℝ) < 4 * g := by positivity
  let d := rimReading g D
  have hdv : polygonRose g (vtx (Letter g)) = d (4*g) := by
    let b : Fin g := ⟨0,hg'⟩
    have hx := (hd (roseBlock b,0) 0).trans (polygonRose_sides b 0).1
    have hh : (4 * ((roseBlock b, (0:Fin 4)).1.val : ℝ) +
        ((roseBlock b, (0:Fin 4)).2.val : ℝ) + (0:I).val) = 0 := by
      simp [roseBlock,b]
    rw [hh,Path.source] at hx
    refine hx.symm.trans ?_
    apply congrArg D
    apply Subtype.ext
    change (Circle.exp (0 / (4 * (max g 1 : ℕ)) * (2 * Real.pi)) : ℂ) =
      (Circle.exp ((4 * g : ℝ) / (4 * (max g 1 : ℕ)) * (2 * Real.pi)) : ℂ)
    rw [max_eq_left hg',div_self hv.ne',zero_div,zero_mul,one_mul]
    simp
  obtain ⟨a,hc,hm,h₀,h₁,h⟩ :=
    Traverses.normalize hv (readWord (track_commutator d hd) hdv)
  refine ⟨a,hc,hm,h₀,h₁,fun t => ?_⟩
  refine (h t).trans ?_
  apply congrArg D
  apply Subtype.ext
  change (Circle.exp ((a t).val * (4 * g) / (4 * (max g 1 : ℕ)) * (2 * Real.pi)) : ℂ) = _
  rw [max_eq_left hg',mul_div_cancel_right₀ _ hv.ne']

def projects (e : PolygonFace.Disk g ≃ₜ RoundDisk) :
    C(RoundDisk,Space g .polygon) :=
  ⟨PolygonFace.chart .polygon ∘ e.symm,(chart_continuous g .polygon).comp e.symm.continuous⟩

theorem project_fibre (e : PolygonFace.Disk g ≃ₜ RoundDisk)
    (he : ∀ x, ‖(e x).val‖ = 1 - x.val none)
    (z w : RoundDisk) (hz : ‖z.val‖ < 1) (h : projects e z = projects e w) : z = w := by
  have hn := he (e.symm z)
  rw [e.apply_symm_apply] at hn
  let x : Inside g := ⟨e.symm z,by linarith⟩
  have ha : projects e w = Space.face x := h.symm.trans (chart_inside .polygon x)
  exact (e.symm.injective ((chart_eq_face .polygon (e.symm w) x).mp ha)).symm

def RegularReading (g : ℕ) (e : PolygonFace.Disk g ≃ₜ RoundDisk) : Prop :=
  (∀ (i : Side g) (t : I), (e (sidePoint i t).val).val = (Circle.exp
    (((4 * (i.1.val : ℝ) + i.2.val + t.val) / (4 * (max g 1 : ℕ))) * (2 * Real.pi)) : ℂ)) ∧
  (∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 → ∃ i t, e (sidePoint i t).val = z) ∧
  ∀ x, ‖(e x).val‖ = 1 - x.val none

lemma regular_reading (g : ℕ) :
    ∃ e : PolygonFace.Disk g ≃ₜ RoundDisk, RegularReading g e := by
  obtain ⟨a,e,hf,hc,he,hr⟩ := Clock.polygonClockDisk g
  refine ⟨e,fun i t => ?_,?_,hr⟩
  · rw [he, hf]
  · intro z hz
    obtain ⟨i,t,hit⟩ := hc z hz
    exact ⟨i,t,(he i t).trans hit⟩

lemma projects_side (e : PolygonFace.Disk g ≃ₜ RoundDisk) (i : Side g) (t : I) :
    projects e (e (sidePoint i t).val) = PolygonFace.chart .polygon (diskSector (i,t,1)) := by
  change PolygonFace.chart .polygon (e.symm (e (sidePoint i t).val)) = _
  rw [e.symm_apply_apply,sector_followSide]
  exact (q_chart (sidePoint i t).val).symm

theorem tracks_reading (e : PolygonFace.Disk g ≃ₜ RoundDisk) (he : RegularReading g e) :
    Tracks g (rimReading g (projects e)) := by
  intro i t
  refine Eq.trans ?_ (projects_side e i t)
  exact congrArg (projects e) (Subtype.ext (he.1 i t).symm)

theorem boundary_range (e : PolygonFace.Disk g ≃ₜ RoundDisk) (he : RegularReading g e) :
    ∀ x, x ∈ range (polygonRose g) ↔
      ∃ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 ∧ projects e z = x := by
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨i,t,h⟩ := polygonRose_lift y
    refine ⟨e (sidePoint i t).val,mem_sphere_zero_iff_norm.mpr ?_,
      (projects_side e i t).trans h⟩
    rw [he.2.2,(sidePoint i t).property,sub_zero]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,t,rfl⟩ := he.2.1 z hz
    rw [projects_side]
    exact polygonRose_outer i t

theorem reading_zero {g : ℕ} (e : PolygonFace.Disk g ≃ₜ RoundDisk)
    (he : RegularReading g e) (h : g = 0) (z : RoundDisk) (hz : z.val ∈ sphere (0:ℂ) 1) :
    projects e z = polygonRose g (vtx (Letter g)) := by
  subst g
  obtain ⟨i,t,rfl⟩ := he.2.1 z hz
  rw [projects_side,polygonRose_zero,polygonRose_vertex]

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
