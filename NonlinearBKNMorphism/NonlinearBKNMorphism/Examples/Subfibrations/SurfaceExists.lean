import NonlinearBKNMorphism.Examples.Subfibrations.GraphAssembly
import NonlinearBKNMorphism.Geometry.Subfibrations.AnalyticDisks

/-!
# Finite Euclidean cell decompositions of compact Riemann surfaces

Choose a finite cover by coordinate disks with compact closures in
their charts. In a chart, a disk with finitely many earlier disks
removed is bounded and is given locally by regular analytic signs.
The planar cell decomposition of this difference transfers to the
surface through the inverse chart.
-/

open Set Topology Filter Metric
open scoped Manifold
noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S]

private def planeChart (s : S) : OpenPartialHomeomorph Plane S :=
  Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt ℂ s).symm

variable (r : S → ℝ) (hr : ∀ s, 0 < r s)
    (hd : ∀ s, closedBall (chartAt ℂ s s) (r s) ⊆ (chartAt ℂ s).target)

include hr hd in
theorem cellular_disk_difference (t : S) (J : Finset S) :
    Cellular {x : S | x ∈ coordDisk t (r t) ∧ ∀ j ∈ J, x ∉ coordDisk j (r j)} := by
  classical
  let B := {x : S | x ∈ coordDisk t (r t) ∧ ∀ j ∈ J, x ∉ coordDisk j (r j)}
  let c := planeChart t
  let a := chartAt ℂ t
  let e := Complex.equivRealProdCLM
  let A := c.source ∩ c ⁻¹' B
  let K := e '' closedBall (a t) (r t)
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have htarget (x : S) (hx : x ∈ B) : x ∈ c.target :=
    ⟨((mem_coordDisk_iff t _ (hd t)).mp hx.1).1,Set.mem_univ _⟩
  have hs : A ⊆ K := by
    intro y hy
    have hx : c y ∈ coordDisk t (r t) := hy.2.1
    have hh : ‖a (c y) - a t‖ < r t := ((mem_coordDisk_iff t _ (hd t)).mp hx).2
    refine ⟨a (c y),mem_closedBall.mpr ?_,c.left_inv hy.1⟩
    rw [dist_eq_norm]
    exact hh.le
  have hl (p : Plane) (hp : p ∈ K) : SignLocal A p := by
    have hm : e.symm p ∈ a.target := by
      obtain ⟨z,hz,rfl⟩ := hp
      rw [e.symm_apply_apply]
      exact hd t hz
    have hu : p ∈ c.source := ⟨Set.mem_univ _,hm⟩
    let I := insert t J
    let b := Fintype.equivFin ↥I
    choose F ha hF h using fun i : I => coord_disk_local i.val t _ (hr i.val) (hd i.val) p hm
    let W := {q : Plane | q ∈ c.source ∧ ∀ i : I, c q ∈ coordDisk i.val (r i.val) ↔ 0 < F i q}
    have hw : W ∈ 𝓝 p :=
      (c.open_source.eventually_mem hu).and (eventually_all.mpr h)
    refine ⟨_,fun k => F (b.symm k),fun k => ⟨ha _,hF _⟩,W,hw,?_⟩
    intro x hx y hy he
    have same (j : S) (hj : j ∈ I) : c x ∈ coordDisk j (r j) ↔ c y ∈ coordDisk j (r j) := by
      rw [hx.2 ⟨j,hj⟩,hy.2 ⟨j,hj⟩]
      simpa only [b.symm_apply_apply] using he (b ⟨j,hj⟩)
    exact and_congr (iff_of_true hx.1 hy.1) (and_congr (same t (Finset.mem_insert_self _ _))
      (forall_congr' fun j => forall_congr' fun hj =>
        not_congr (same j (Finset.mem_insert_of_mem hj))))
  have h := cellular_of_signLocal hK hs hl
  have hi : IsEmbedding (A.domRestrict c) :=
    c.isEmbedding_restrict.comp (IsEmbedding.inclusion (show A ⊆ c.source from inter_subset_left))
  refine (h.image hi).congr (show c '' A = B from ?_)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy.2
  · intro hx
    have ht := htarget x hx
    exact ⟨c.symm x,⟨c.map_target ht,by rwa [mem_preimage,c.right_inv ht]⟩,c.right_inv ht⟩

/-- Compactness and the given complex atlas suffice to construct the
finite decomposition used for the Euler count. -/
theorem finite_surface_cells (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [CompactSpace S] :
    ∃ n : ℕ, Nonempty (SurfaceCells S (Fin n)) := by
  choose r hr hd using fun s : S => Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt ℂ s).open_target.mem_nhds ((chartAt ℂ s).map_source (mem_chart_source _ _)))
  apply Cellular.univ
  refine cellular_compact_cover isCompact_univ (Set.Subset.refl _)
    (fun s => coordDisk s (r s)) (fun s => isOpen_coordDisk s _ (hd s)) ?_ ?_
  · intro s _
    refine mem_iUnion.mpr ⟨s,?_⟩
    exact ⟨_,Metric.mem_ball_self (hr s),(chartAt ℂ s).left_inv (mem_chart_source _ _)⟩
  · intro s J
    simpa using cellular_disk_difference r hr hd s J

end NonlinearBKNMorphism.Subexamples.MultiSection
