import NonlinearBKNMorphism.Geometry.HodgeVariation.FiniteCohomologyOfDiskTransitions
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

/-- Coordinates are compatible with the chosen atlas on their full
sources, with room for cutoffs past the closed unit disk. -/
structure LargeCoordinate (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  e : OpenPartialHomeomorph X ℂ
  large : closedBall (0:ℂ) 2 ⊆ e.target
  forward : ∀ x ∈ e.source, AnalyticAt ℂ (e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  inverse : ∀ x ∈ e.source, AnalyticAt ℂ (chartAt ℂ x ∘ e.symm) (e x)

namespace LargeCoordinate

variable (a b : LargeCoordinate X)

def inner (r : ℝ) := a.e.source ∩ a.e ⁻¹' ball 0 r
def core (r : ℝ) := a.e.source ∩ a.e ⁻¹' closedBall 0 r

theorem open_inner (r : ℝ) : IsOpen (a.inner r) := a.e.isOpen_inter_preimage isOpen_ball

theorem compact_core {r : ℝ} (hr : r ≤ 2) : IsCompact (a.core r) := by
  have h : closedBall (0:ℂ) r ⊆ a.e.target := (closedBall_subset_closedBall hr).trans a.large
  have eq : a.core r = a.e.symm '' closedBall 0 r := by
    ext x
    constructor
    · exact fun hx => ⟨a.e x,hx.2,a.e.left_inv hx.1⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨a.e.map_target (h hz),?_⟩
      change a.e (a.e.symm z) ∈ closedBall 0 r
      rwa [a.e.right_inv (h hz)]
  rw [eq]
  exact (isCompact_closedBall _ _).image_of_continuousOn (a.e.symm.continuousOn.mono h)

theorem domain : Disk ⊆ a.e.target :=
  (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans a.large

theorem transition {x : X} (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) :
    AnalyticAt ℂ (b.e ∘ a.e.symm) (a.e x) := by
  have h := b.forward x hb
  have hh : AnalyticAt ℂ (b.e ∘ (chartAt ℂ x).symm) (chartAt ℂ x (a.e.symm (a.e x))) := by
    rwa [a.e.left_inv ha]
  have h' := hh.comp (f := chartAt ℂ x ∘ a.e.symm) (a.inverse x ha)
  apply h'.congr
  filter_upwards [(a.e.continuousAt_symm (a.e.map_source ha)).preimage_mem_nhds
    (show (chartAt ℂ x).source ∈ 𝓝 (a.e.symm (a.e x)) from by
      rw [a.e.left_inv ha]
      exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with z hz
  exact congrArg b.e ((chartAt ℂ x).left_inv hz)

theorem exists_center (h : ComplexAtlas X) (x : X) :
    ∃ a : LargeCoordinate X, x ∈ a.inner (1/4) := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source hx))
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ := (Homeomorph.subRight (c x)).trans (Homeomorph.mulRight₀ (r:ℂ)⁻¹ (inv_ne_zero hn))
  let e := c.transHomeomorph φ
  have hf (z : ℂ) : φ.symm z = z * (r:ℂ) + c x := by
    change z * ((r:ℂ)⁻¹)⁻¹ + c x = _
    rw [inv_inv]
  have hl : closedBall (0:ℂ) 2 ⊆ e.target := by
    intro z hz
    change φ.symm z ∈ c.target
    rw [hf]
    apply hsub
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hr.le).trans
      (by unfold r;linarith)
  have forward (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    ((h y x y (mem_chart_source ℂ y) hy).sub analyticAt_const).mul analyticAt_const
  have inverse (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (chartAt ℂ y ∘ e.symm) (e y) := by
    have ht : AnalyticAt ℂ φ.symm (e y) := by
      rw [show ⇑φ.symm = (fun z => z * (r:ℂ) + c x) from funext hf]
      exact (analyticAt_id.mul analyticAt_const).add analyticAt_const
    have hg := h x y y hy (mem_chart_source ℂ y)
    have heq : c y = φ.symm (e y) := (φ.symm_apply_apply (c y)).symm
    rw [show chartAt ℂ x y = φ.symm (e y) from heq] at hg
    exact hg.comp ht
  refine ⟨⟨e,hl,forward,inverse⟩,hx,?_⟩
  change (c x-c x) * (r:ℂ)⁻¹ ∈ ball 0 (1/4)
  simp

end LargeCoordinate

structure CurveDisks (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (ι : Type) where
  d : ι → LargeCoordinate X
  cover : ∀ x, ∃ i, x ∈ (d i).inner (1/4)

theorem exists_curve_disks [CompactSpace X] (h : ComplexAtlas X) :
    ∃ n, Nonempty (CurveDisks X (Fin n)) := by
  classical
  choose a ha using LargeCoordinate.exists_center h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (a x).inner (1/4))
    (fun x => (a x).open_inner _) (fun x _ => mem_iUnion.mpr ⟨x,ha x⟩)
  let p := Fintype.equivFin ↥s
  refine ⟨_,⟨⟨fun i => a (p.symm i).val,?_⟩⟩⟩
  intro x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨p ⟨y,hy⟩,by simpa using hx⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
