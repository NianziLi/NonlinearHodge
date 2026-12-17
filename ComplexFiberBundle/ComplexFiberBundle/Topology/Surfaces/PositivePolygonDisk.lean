import ComplexFiberBundle.Topology.Surfaces.OpenChartUnit
import ComplexFiberBundle.Topology.Surfaces.CompactSurfaceMarkedPolygon

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


/-- A radial coordinate on the actual closed cellular disk, positive
along every boundary side in the prescribed traversal. -/
structure PositiveDisk (g : ℕ) where
  arc : Side g → I → RoundDisk
  homeo : PolygonFace.Disk g ≃ₜ RoundDisk
  frame : Frame (polygonWord g) arc
  join : ∀ i, arc i 1 = arc (nextSide i) 0
  asc : ∀ i, Ascending (fun t => (arc i t).val)
  side : ∀ i t, homeo (sidePoint i t).val = arc i t
  radius : ∀ x, ‖(homeo x).val‖ = 1 - x.val none

theorem positiveDisk_exists (g : ℕ) : Nonempty (PositiveDisk g) := by
  obtain ⟨a,e,hc,hi,hb,hcov,hsep,hstart,hclose,hθ,he,hr⟩ := existsPolygonRadialDisk g
  refine ⟨a,e,?_,hclose,hθ,he,hr⟩
  refine ⟨fun i _ => hc i,fun i _ => hi i,fun i _ => hb i,?_,
    fun i _ j _ => hsep i j,fun i _ j _ => hstart i j,polygonWord_closes a hclose⟩
  intro z hz
  obtain ⟨i,h⟩ := hcov z hz
  exact ⟨i,mem_polygonWord _,h⟩

def fillRoundDisk (z : ℂ) : RoundDisk := by
  classical
  exact if h : z ∈ closedBall (0:ℂ) 1 then ⟨z,h⟩ else ⟨0,mem_closedBall_self zero_le_one⟩

lemma fill_value {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : (fillRoundDisk z).val = z := by
  rw [fillRoundDisk,dite_eq_left hz]

namespace PositiveDisk
variable {g : ℕ} (A : PositiveDisk g)

def project : RoundDisk → Space g .polygon := PolygonFace.chart .polygon ∘ A.homeo.symm

lemma project_cont : Continuous A.project :=
  (chart_continuous _ _).comp A.homeo.symm.continuous

lemma project_surj : Function.Surjective A.project :=
  (chart_surjective _ _).comp A.homeo.symm.surjective

lemma project_vertex (i : Side g) (t : I) (ht : t = 0 ∨ t = 1) :
    A.project (A.arc i t) = .rim (vertex g) := by
  rw [project,Function.comp_apply,← A.side,A.homeo.symm_apply_apply,← q_chart]
  rcases ht with rfl|rfl
  · exact (followSide_loop i).2.2.1
  · exact (followSide_loop i).2.2.2

lemma inside_iff (z : RoundDisk) :
    (A.homeo.symm z).val none ≠ 0 ↔ z.val ∈ ball (0:ℂ) 1 := by
  have he := A.radius (A.homeo.symm z)
  rw [A.homeo.apply_symm_apply] at he
  rw [mem_ball_zero_iff]
  have hz := mem_closedBall_zero_iff.mp z.property
  constructor
  · intro hn
    exact hz.lt_of_ne (fun h => hn (by linarith))
  · intro h hn
    linarith

lemma boundary_iff (z : RoundDisk) :
    (A.homeo.symm z).val none = 0 ↔ z.val ∈ sphere (0:ℂ) 1 := by
  have he := A.radius (A.homeo.symm z)
  rw [A.homeo.apply_symm_apply] at he
  rw [mem_sphere_zero_iff_norm]
  constructor <;> intro h <;> linarith

def embedBall (z : ↥(ball (0:ℂ) 1)) : RoundDisk := ⟨z.val,ball_subset_closedBall z.property⟩

def faceEquiv : ↥(ball (0:ℂ) 1) ≃ₜ Inside g where
  toFun z := ⟨A.homeo.symm (embedBall z),(A.inside_iff _).mpr z.property⟩
  invFun z := ⟨(A.homeo z.val).val,(A.inside_iff _).mp (by
    rw [A.homeo.symm_apply_apply]; exact z.property)⟩
  left_inv z := Subtype.ext (show (A.homeo (A.homeo.symm (embedBall z))).val = (embedBall z).val from
    congrArg Subtype.val (A.homeo.apply_symm_apply (embedBall z)))
  right_inv z := Subtype.ext (A.homeo.symm_apply_apply z.val)
  continuous_toFun := (A.homeo.symm.continuous.comp
    (show Continuous embedBall from continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (A.homeo.continuous.comp continuous_subtype_val)).subtype_mk _

def openFace (z : ℂ) : Space g .polygon := A.project (fillRoundDisk z)

theorem face_embedding :
    Topology.IsOpenEmbedding (fun z : ↥(ball (0:ℂ) 1) => A.openFace z.val) := by
  have h : Topology.IsOpenEmbedding (@Space.face g .polygon) := by
    obtain ⟨hc,hi,ho⟩ := face_chart g .polygon
    exact .of_continuous_injective_isOpenMap hc hi ho
  have he : (fun z : ↥(ball (0:ℂ) 1) => A.openFace z.val) =
      (@Space.face g .polygon) ∘ A.faceEquiv := by
    funext z
    have hz : fillRoundDisk z.val = embedBall z := Subtype.ext
      (fill_value (ball_subset_closedBall z.property))
    rw [openFace,hz]
    exact chart_inside _ (A.faceEquiv z)
  rw [he]
  exact h.comp A.faceEquiv.isOpenEmbedding

end PositiveDisk

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
