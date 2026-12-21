import NonlinearBKNMorphism.Examples.Subfibrations.EulerAtlas
import NonlinearBKNMorphism.Examples.Subfibrations.EulerConvex

/-! Small holomorphic coordinate disks and absolute Euler characteristic. -/

noncomputable section
open Set Metric Filter Topology
open scoped Manifold Classical ContDiff

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def CoreAtlas.Preferred (A : CoreAtlas X) : Prop :=
  ∀ i, ∃ x, A.c i = chartAt ℂ x

/-- A choice of a finite atlas using only the prescribed charts. -/
theorem exists_preferred (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [CompactSpace X] [T2Space X] : ∃ A : CoreAtlas X, A.Preferred := by
  have H (x : X) : ∃ K : Set X, IsCompact K ∧ K ⊆ (chartAt ℂ x).source ∧ x ∈ interior K := by
    let e := chartAt ℂ x
    have hx : x ∈ e.source := mem_chart_source _ _
    obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (e.open_target.mem_nhds (e.map_source hx))
    refine ⟨e.symm '' closedBall (e x) r,
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hd), ?_, ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact e.map_target (hd hy)
    · have hm := e.symm.image_mem_nhds (e.map_source hx) (closedBall_mem_nhds (e x) hr)
      rw [e.left_inv hx] at hm
      exact mem_interior_iff_mem_nhds.mpr hm
  choose K hK hd hi using H
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hi x⟩)
  let b := (Fintype.equivFin I).symm
  refine ⟨⟨_,fun i => chartAt ℂ (b i).val, fun i => K (b i).val,
    fun i => hK _, fun i => hd _, ?_⟩, fun i => ⟨(b i).val,rfl⟩⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hI (mem_univ x))
  exact ⟨b.symm ⟨y,hy⟩, by simpa using hxy⟩

theorem disks_in {p : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ball p r ⊆ s := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
  exact (ball_subset_ball (le_of_lt hr)).trans h

variable [IsManifold 𝓘(ℂ,ℂ) 1 X]

theorem change_analytic (x y : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source) :
    AnalyticAt ℂ (chartAt ℂ y ∘ (chartAt ℂ x).symm) z := by
  have hd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := 1) y x
  rw [ext_coord_change_source] at hd
  let u := (chartAt ℂ x).symm.trans (chartAt ℂ y)
  change ContDiffOn ℂ 1 (chartAt ℂ y ∘ (chartAt ℂ x).symm) (id '' u.source) at hd
  rw [image_id] at hd
  exact (hd.differentiableOn one_ne_zero).analyticAt (u.open_source.mem_nhds
    (show z ∈ u.source from ⟨hz, hy⟩))

variable [T2Space X]

omit [IsManifold 𝓘(ℂ,ℂ) 1 X] in
/-- A parametrization bi-analytic at its center gives arbitrarily small
admissible disks, simultaneously for all charts of a fixed finite atlas. -/
theorem CoreAtlas.good_disks {A : CoreAtlas X} (hA : A.Preferred)
    (e : OpenPartialHomeomorph ℂ X) {p : ℂ} (hp : p ∈ e.source)
    (he : ∀ x : X, e p ∈ (chartAt ℂ x).source →
      AnalyticAt ℂ (chartAt ℂ x ∘ e) p ∧
      AnalyticAt ℂ (e.symm ∘ (chartAt ℂ x).symm) (chartAt ℂ x (e p))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), A.Good (e '' ball p r) := by
  have each (i : Fin A.n) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (e '' ball p r ∩ A.K i).Nonempty →
      e '' ball p r ⊆ (A.c i).source ∧ Convex ℝ (A.c i '' (e '' ball p r)) := by
    by_cases hi : e p ∈ A.K i
    · have hx := A.inside i hi
      obtain ⟨x,hx'⟩ := hA i
      rw [hx'] at hx ⊢
      obtain ⟨h₁,h₂⟩ := he x hx
      let c := e.trans (chartAt ℂ x)
      have h := convex_disks c (p := p) ⟨hp,hx⟩ (h₁.restrictScalars (𝕜 := ℝ)).contDiffAt
        (h₂.restrictScalars (𝕜 := ℝ)).contDiffAt
      have hd := disks_in ((e.continuousAt hp).preimage_mem_nhds
        ((chartAt ℂ x).open_source.mem_nhds hx))
      filter_upwards [h, hd] with r hr hr' _
      rw [image_image]
      exact ⟨image_subset_iff.mpr hr', hr⟩
    · have hd := disks_in ((e.continuousAt hp).preimage_mem_nhds
        ((A.compact i).isClosed.isOpen_compl.mem_nhds hi))
      filter_upwards [hd] with r hr
      rintro ⟨_,⟨z,hz,rfl⟩,hz'⟩
      exact False.elim ((hr hz) hz')
  obtain ⟨i,hi⟩ := A.covers (e p)
  have hd := disks_in ((e.continuousAt hp).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi))
  filter_upwards [disks_in (e.open_source.mem_nhds hp), hd, eventually_all.mpr each]
    with r hr hs hc
  exact ⟨e.isOpen_image_of_subset_source isOpen_ball hr, ⟨i, image_subset_iff.mpr hs⟩, hc⟩

theorem CoreAtlas.chart_disks {A : CoreAtlas X} (hA : A.Preferred) (x : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), A.Good ((chartAt ℂ x).symm '' ball (chartAt ℂ x x) r) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source _ _
  apply CoreAtlas.good_disks hA _ (e.map_source hx)
  intro y hy
  refine ⟨change_analytic x y (e.map_source hx) hy, change_analytic y x
    ((chartAt ℂ y).map_source hy) ?_⟩
  rw [(chartAt ℂ y).left_inv hy, e.left_inv hx]
  exact hx

variable [CompactSpace X]

def atlas (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] [T2Space X] :
    CoreAtlas X := (exists_preferred X).choose

omit [IsManifold 𝓘(ℂ,ℂ) 1 X] in
theorem preferred : (atlas X).Preferred := (exists_preferred X).choose_spec

theorem CoreAtlas.common {A B : CoreAtlas X} (hA : A.Preferred) (hB : B.Preferred) :
    ∃ F : Finset (Set X), total F = univ ∧ (∀ U ∈ F, A.Good U) ∧ (∀ U ∈ F, B.Good U) := by
  have aux (x : X) : ∃ U, x ∈ U ∧ A.Good U ∧ B.Good U := by
    obtain ⟨r,hr,ha,hb⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((CoreAtlas.chart_disks hA x).and (CoreAtlas.chart_disks hB x))).exists
    exact ⟨(chartAt ℂ x).symm '' ball (chartAt ℂ x x) r, ⟨_, mem_ball_self hr, (chartAt ℂ x).left_inv (mem_chart_source _ _)⟩, ha, hb⟩
  choose U hx h₁ h₂ using aux
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U (fun x => (h₁ x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨I.image U, eq_univ_of_univ_subset ?_, ?_, ?_⟩
  · simpa [total] using hI
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    exact h₁ x
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    exact h₂ x

/-- The fixed Euler characteristic of a compact Riemann surface, computed
using a finite cover with convex chart intersections. -/
def characteristic (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ,ℂ) 1 X] [CompactSpace X] [T2Space X] : ℤ :=
  nerve (CoreAtlas.common (X := X) preferred preferred).choose

theorem compute {A : CoreAtlas X} (hA : A.Preferred) {F : Finset (Set X)}
    (hF : ∀ U ∈ F, A.Good U) (hc : total F = univ) : characteristic X = nerve F := by
  obtain ⟨G,hg,h₁,h₂⟩ := CoreAtlas.common preferred hA
  obtain ⟨ht,ha,_⟩ := (CoreAtlas.common (X := X) preferred preferred).choose_spec
  exact ((atlas X).equal ha h₁ (ht.trans hg.symm)).trans (A.equal h₂ hF (hg.trans hc.symm))

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
