import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedCurveIsomorphismRigidity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Topology Metric Filter Set
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open private inside_connected essentialCover chainCover Chained
  from NonlinearBKNMorphism.Geometry.HodgeVariation.OrderedDiskCover


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem smallChart (h : ComplexAtlas X) (x : X) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ d : UnitChart X, x ∈ d.inside ∧ PeriodDisk.AnalyticChart d ∧ d.support ⊆ U := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
    apply (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
    rwa [e.left_inv hx]
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ := (Homeomorph.subRight (e x)).trans (Homeomorph.mulRight₀ (r:ℂ)⁻¹ (inv_ne_zero hne))
  let f := e.transHomeomorph φ
  have he (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      φ.symm z ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hsub
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have hφ : φ.symm z = z * (r:ℂ) + e x := by
      change z * ((r : ℂ)⁻¹)⁻¹ + e x = _
      rw [inv_inv]
    rw [hφ,mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right hz' hr.le).trans_eq (one_mul r)
  let d : UnitChart X := ⟨f,fun z hz => (he z hz).1⟩
  refine ⟨d,⟨hx,?_⟩,?_,?_⟩
  · change (e x - e x) * (r : ℂ)⁻¹ ∈ ball 0 1
    simp
  · intro y hy
    have ha := h y x y (mem_chart_source ℂ y) hy.1
    exact (ha.sub analyticAt_const).mul analyticAt_const
  · rw [d.support_eq]
    rintro _ ⟨z,hz,rfl⟩
    exact (he z hz).2

/-- A chain of disks suitable for simultaneous Poisson replacement.
The closed disks lie inside the original open cover. -/
theorem poissonSubordinateCover [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type*} (h : ComplexAtlas X) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (d : ℕ → UnitChart X) (j : ℕ → ι),
      (∀ x, ∃ i ≤ n, x ∈ (d i).inside) ∧
      (∃ x i, ∀ k ≤ n, x ∈ (d k).inside → k = i) ∧
      (∀ k < n, ∃ i ≤ k, ∃ x ∈ (d i).inside, x ∈ frontier (d (k+1)).inside) ∧
      (∀ i, PeriodDisk.AnalyticChart (d i)) ∧
      ∀ i, (d i).support ⊆ U (j i) := by
  choose k hk using hc
  choose c ha hb hr using fun x => smallChart h x ((ho _).mem_nhds (hk x))
  let D := fun x => (c x).inside
  have hd (x) : IsOpen (D x) := (c x).inside_open
  obtain ⟨s,hs,he⟩ := essentialCover D hd ha
  obtain ⟨n,f,hm,hf,hu,hp⟩ :=
    chainCover D hd ha (fun x => inside_connected (c x)) hs he
  refine ⟨n,fun i => c (f i),fun i => k (f i),?_,?_,hp,fun i => hb _,fun i => hr _⟩
  · intro x
    obtain ⟨a,has,hx⟩ := hs x
    obtain ⟨i,hi,rfl⟩ := hf a has
    exact ⟨i,hi,hx⟩
  · obtain ⟨x,hx,hpriv⟩ := he _ (hm 0 (Nat.zero_le n))
    exact ⟨x,0,fun j hj hjx => hu j hj (hpriv _ (hm j hj) hjx)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
