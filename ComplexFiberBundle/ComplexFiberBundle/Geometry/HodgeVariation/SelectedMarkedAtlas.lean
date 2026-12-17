import ComplexFiberBundle.Geometry.HodgeVariation.MixedMarkedCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteHolomorphicSelection
import ComplexFiberBundle.Geometry.HodgeVariation.FrameClasses

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S B κ α β : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {N : ComplexBase B}
    {c : B → α → OpenPartialHomeomorph S ℂ}
    {d : B → β → OpenPartialHomeomorph S ℂ}
    (hc : MarkedCoordinates N D c) (hd : MarkedCoordinates N D d)
    [Finite β] (he : ∀ b, range (c b) = range (d b))
    (hs : ∀ b b' j, (d b j).source = (d b' j).source)

include hc hd he hs

/-- A chart chosen from a finite list cannot switch near the base point
to a chart undefined at the fixed surface point, or taking a different
value there. The source of each chart in the list is fixed. -/
theorem near_selection (b : B) (i : α) (x : S) (hx : x ∈ (c b i).source) :
    ∀ᶠ q in 𝓝 b, ∃ j : {j // x ∈ (d b j).source ∧ d b j x = c b i x},
      c q i = d q j.val := by
  have hm : ContinuousAt (fun q : B => (q,x)) b :=
    continuousAt_id.prodMk continuousAt_const
  have hn : ∀ᶠ q in 𝓝 b, x ∈ (c q i).source :=
    hm.eventually ((hc.op i).eventually_mem hx)
  have hl : ∀ᶠ q in 𝓝 b, ∀ j, c q i = d q j →
      x ∈ (d b j).source ∧ d b j x = c b i x := by
    rw [eventually_all]
    intro j
    by_cases hj : x ∈ (d b j).source
    · by_cases ha : d b j x = c b i x
      · exact Eventually.of_forall fun _ _ => ⟨hj,ha⟩
      have hd' : ContinuousAt (fun q => d q j x) b := (hd.cont j (b,x) hj).comp (f := fun q : B => (q,x)) hm
      have hc' : ContinuousAt (fun q => c q i x) b := (hc.cont i (b,x) hx).comp (f := fun q : B => (q,x)) hm
      filter_upwards [(hd'.sub hc').eventually_ne (sub_ne_zero.mpr ha)] with q hq
      intro h
      exact (hq (sub_eq_zero.mpr (congrArg (fun g : OpenPartialHomeomorph S ℂ => g x) h.symm))).elim
    · filter_upwards [hn] with q hq
      intro h
      rw [h,hs q b j] at hq
      exact (hj hq).elim
  filter_upwards [hl] with q hq
  obtain ⟨j,hj⟩ := (show c q i ∈ range (d q) by rw [← he q]; exact ⟨i,rfl⟩)
  exact ⟨⟨j,hq j hj.symm⟩,hj.symm⟩

omit hc he hs [Finite β] in
private theorem transition_near (b : B) (i j : β) (z : Coord (N.dim b) × ℂ)
    (hz : z.1 ∈ (N.c b).target)
    (hu : z.2 ∈ (d ((N.c b).symm z.1) i).target)
    (hx : (d ((N.c b).symm z.1) i).symm z.2 ∈ (d ((N.c b).symm z.1) j).source) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (fun w : Coord (N.dim b) × ℂ =>
      d ((N.c b).symm w.1) j ((d ((N.c b).symm w.1) i).symm w.2)) y := by
  have hk : ContinuousAt (fun y : Coord (N.dim b) × ℂ => ((N.c b).symm y.1,y.2)) z :=
    (((N.c b).symm.continuousAt hz).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [hk.eventually ((hd.hol.2.2.1 i j).eventually_mem ⟨hu,hx⟩),
      continuousAt_fst.eventually ((N.c b).open_target.eventually_mem hz)] with y hy hy'
  exact hd.hol.2.2.2 b i j y hy' hy.1 hy.2

/-- Relative compatibility on the marked product follows from equality
of the fiber atlases. No choice of a continuous reindexing is required. -/
theorem finite_change :
    Marked.Rechart.Change (X := fun _ => S) N c d := by
  refine ⟨hc.hol,hd.hol,⟨hd.hol.1,hc.mixed_open hd,?_⟩,
    ⟨hc.hol.1,hd.mixed_open hc,?_⟩⟩
  · intro b i j z hz hu hx
    let p := (N.c b).symm z.1
    let x := (c p i).symm z.2
    let V := {k // x ∈ (d p k).source ∧ d p k x = c p i x}
    have hk : ContinuousAt (fun y : Coord (N.dim b) × ℂ => (N.c b).symm y.1) z :=
      ((N.c b).symm.continuousAt hz).comp continuousAt_fst
    apply finite_holomorphic_selection (hc.mixed_smooth hd b i j z hz hu hx)
      (fun k : V => fun w : Coord (N.dim b) × ℂ =>
        d ((N.c b).symm w.1) j ((d ((N.c b).symm w.1) k.val).symm w.2))
    · intro k
      have hv : d p k.val x = z.2 := k.property.2.trans ((c p i).right_inv hu)
      have ht : z.2 ∈ (d p k.val).target :=
        hv ▸ (d p k.val).map_source k.property.1
      have heq : (d p k.val).symm z.2 = x :=
        (congrArg (d p k.val).symm hv.symm).trans ((d p k.val).left_inv k.property.1)
      exact transition_near hd b k.val j z hz ht (heq.symm ▸ hx)
    · filter_upwards [hk.eventually (hc.near_selection hd he hs p i x
        ((c p i).map_target hu))] with y hy
      obtain ⟨k,hk⟩ := hy
      refine ⟨k,?_⟩
      rw [hk]
  · intro b i j z hz hu hx
    let p := (N.c b).symm z.1
    let x := (d p i).symm z.2
    let V := {k // x ∈ (d p k).source ∧ d p k x = c p j x}
    have hk : ContinuousAt (fun y : Coord (N.dim b) × ℂ => (N.c b).symm y.1) z :=
      ((N.c b).symm.continuousAt hz).comp continuousAt_fst
    apply finite_holomorphic_selection (hd.mixed_smooth hc b i j z hz hu hx)
      (fun k : V => fun w : Coord (N.dim b) × ℂ =>
        d ((N.c b).symm w.1) k.val ((d ((N.c b).symm w.1) i).symm w.2))
    · intro k
      exact transition_near hd b i k.val z hz hu k.property.1
    · filter_upwards [hk.eventually (hc.near_selection hd he hs p j x hx)] with y hy
      obtain ⟨k,hk⟩ := hy
      refine ⟨k,?_⟩
      rw [hk]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
end
