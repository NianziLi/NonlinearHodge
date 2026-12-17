import ComplexFiberBundle.Geometry.HodgeVariation.LineOrders

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine
namespace LocalForms
variable {B : HolLine X ι} {f : ι → X → ℂ} {S : Set X}
    (h : B.LocalForms f S)

include h in
theorem global_divisor [CompactSpace X] [ConnectedSpace X] (hs : S.Finite) :
    ∃ n : X → ℤ, {x | n x ≠ 0}.Finite ∧ B.Section n f := by
  choose b hb using B.cover
  let Z := {x | f (b x) x = 0}
  have alt (x : X) : x ∈ interior Z ∨ ((∀ᶠ y in 𝓝 x, y ∈ Z → y = x) ∧
      ∃ m, OrderAt (f (b x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) m ∧
        (m ≠ 0 → x ∈ Z ∪ S)) := by
    let e := chartAt ℂ x
    let F := f (b x) ∘ e.symm
    have hx : x ∈ e.source := mem_chart_source ℂ x
    by_cases hz : ∀ᶠ w in 𝓝 (e x), F w = 0
    · left
      apply mem_interior_iff_mem_nhds.mpr
      change ∀ᶠ y in 𝓝 x, y ∈ Z
      filter_upwards [e.open_source.mem_nhds hx,(B.op _).mem_nhds (hb x),
        (e.continuousAt hx).eventually hz] with y hy hw he
      change f (b x) (e.symm (e y)) = 0 at he
      rw [e.left_inv hy] at he
      exact (h.zero_iff hw (hb y)).mp he
    have hu : ∃ m, OrderAt F (e x) m ∧ (m ≠ 0 → x ∈ Z ∪ S) := by
      rcases h.2.1 _ x (hb x) with ha | ⟨hm,hp⟩
      · obtain ⟨m,hf,he⟩ := regular_order ha hz
        refine ⟨m,hf,fun hn => Or.inl ?_⟩
        have ht : f (b x) (e.symm (e x)) = 0 := he hn
        rw [e.left_inv hx] at ht
        exact ht
      · obtain ⟨m,hf⟩ := hp.order
        exact ⟨m,hf,fun _ => Or.inr hm⟩
    refine Or.inr ⟨?_,hu⟩
    obtain ⟨m,hm,-⟩ := hu
    filter_upwards [e.open_source.mem_nhds hx,(B.op _).mem_nhds (hb x),
      (e.continuousAt hx).eventually hm.isolated] with y hy hw he
    intro hzy
    apply e.injOn hy hx
    apply he
    change f (b x) (e.symm (e y)) = 0
    rw [e.left_inv hy]
    exact (h.zero_iff hw (hb y)).mpr hzy
  have hcl : IsClopen (interior Z) := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_interior⟩
    intro x hx
    change ∀ᶠ y in 𝓝 x, y ∉ interior Z
    filter_upwards [((alt x).resolve_left hx).1] with y hy
    intro he
    exact hx (hy (interior_subset he) ▸ he)
  have hn (x : X) : x ∉ interior Z := by
    intro hx
    have hall := hcl.eq_univ ⟨x,hx⟩
    obtain ⟨i,y,hi,hp⟩ := h.2.2
    obtain ⟨m,hm⟩ := hp.order
    apply hm.not_zero
    let e := chartAt ℂ y
    have hy : y ∈ e.source := mem_chart_source ℂ y
    have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hy] using (e.continuousAt_symm (e.map_source hy)).tendsto
    filter_upwards [ht.eventually ((B.op _).mem_nhds hi)] with z hz
    exact (h.zero_iff hz (hb _)).mpr
      (interior_subset (show e.symm z ∈ interior Z from by rw [hall]; exact mem_univ _))
  have hu := fun x => (alt x).resolve_left (hn x)
  have hf : Z.Finite := by
    let U := fun x => interior {y | y ∈ Z → y = x}
    have hc : univ ⊆ ⋃ x, U x := fun x _ =>
      mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x).1⟩
    obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hc
    apply s.finite_toSet.subset
    intro y hy
    obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hs' (mem_univ y))
    have he : y ∈ Z → y = x := interior_subset hm
    exact (he hy).symm ▸ hx
  choose n hn' hsub using fun x => (hu x).2
  refine ⟨n,(hf.union hs).subset (fun x hx => hsub x hx),h.1,?_⟩
  intro i x hi
  exact h.order_change hi (hb x) (hn' x)

end LocalForms

/-- A holomorphic line bundle on a compact connected Riemann surface
admits a nonzero meromorphic section with finite divisor. -/
theorem meromorphic (B : HolLine X ι) [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) :
    ∃ (n : X → ℤ) (f : ι → X → ℂ), {x | n x ≠ 0}.Finite ∧ B.Section n f := by
  obtain ⟨N,⟨A⟩⟩ := B.framed h
  obtain ⟨s,c,u,hc,hu⟩ := A.relation
  let M : A.Data := ⟨s,c,u,hc,hu⟩
  obtain ⟨S,hS,hf⟩ := M.local_forms
  obtain ⟨n,hn,he⟩ := hf.global_divisor hS
  exact ⟨n,M.f,hn,he⟩

end HolLine
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
