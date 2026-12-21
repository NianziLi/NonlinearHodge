import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.Clopen

/-! A connected complex curve remains connected after deleting a countable set. -/

open Set Filter Topology

namespace NonlinearBKNMorphism.Subexamples.MultiSection

/-- If small neighborhoods meet `D` in connected sets, then a separation of `D`
would give a clopen subset of the ambient space by taking the closure of one side. -/
private theorem connected_of_connected_local {S : Type*} [TopologicalSpace S]
    [ConnectedSpace S] {D : Set S}
    (h : ∀ x : S, ∀ U : Set S, IsOpen U → x ∈ U →
      ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ D)) :
    IsConnected D := by
  have hd : Dense D := by
    intro x
    apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨W, _, _, sub, hc⟩ := h x U hU hx
    obtain ⟨z, hz, hzd⟩ := hc.nonempty
    exact ⟨z, sub hz, hzd⟩
  refine ⟨hd.nonempty, ?_⟩
  rintro u v hu hv huv ⟨x, hx, hxu⟩ ⟨y, _, hyv⟩
  by_contra hnot
  have o : IsOpen (closure (D ∩ u)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W, hW, hzW, _, hconn⟩ := h z univ isOpen_univ (mem_univ _)
    obtain ⟨a, haw, ha, hau⟩ := mem_closure_iff.mp hz W hW hzW
    have hwsub : W ∩ D ⊆ D ∩ u := by
      intro p hp
      refine ⟨hp.2, ?_⟩
      rcases huv hp.2 with hpu | hpv
      · exact hpu
      · exfalso
        obtain ⟨q, hq, hqu, hqv⟩ := hconn.isPreconnected u v hu hv
          (fun _ hw => huv hw.2) ⟨a, ⟨haw, ha⟩, hau⟩ ⟨p, hp, hpv⟩
        exact hnot ⟨q, hq.2, hqu, hqv⟩
    exact mem_of_superset (hW.mem_nhds hzW)
      ((hd.open_subset_closure_inter hW).trans (closure_mono hwsub))
  have hc : IsClopen (closure (D ∩ u)) := ⟨isClosed_closure, o⟩
  have he := hc.eq_univ ⟨x, subset_closure ⟨hx, hxu⟩⟩
  have hy : y ∈ closure (D ∩ u) := by rw [he]; exact mem_univ _
  obtain ⟨z, hzv, hzd, hzu⟩ := mem_closure_iff.mp hy v hv hyv
  exact hnot ⟨z, hzd, hzu, hzv⟩

/-- Connectedness of a curve after removing countably many points.
A coordinate ball is parametrized by the full complex plane. -/
theorem connected_curve_countable_compl {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [ConnectedSpace S] {F : Set S} (hF : F.Countable) :
    IsConnected Fᶜ := by
  apply connected_of_connected_local
  intro x U hU hxu
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hn : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hx)) ((c.tendsto_symm hx) (hU.mem_nhds hxu))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (c x) r
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : b.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  let e := b.trans c.symm
  have hs (z : ℂ) : z ∈ e.source := by
    have hz : z ∈ b.source := by rw [bs]; exact mem_univ _
    have hb := b.map_source hz
    rw [bt] at hb
    exact ⟨hz, (hsub hb).1⟩
  refine ⟨e.target, e.open_target, ?_, ?_, ?_⟩
  · refine ⟨hx, show c x ∈ b.target from ?_⟩
    rw [bt]
    exact Metric.mem_ball_self hr
  · intro y hy
    have hb : c y ∈ b.target := hy.2
    rw [bt] at hb
    have hyu : c.symm (c y) ∈ U := (hsub hb).2
    rwa [c.left_inv hy.1] at hyu
  · have he : Function.Injective e := fun z w => e.injOn (hs z) (hs w)
    have hdim : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    have hc := (hF.preimage he).isConnected_compl_of_one_lt_rank hdim
    have img := hc.image e (e.continuousOn.mono (fun z _ => hs z))
    have eq : e '' (e ⁻¹' F)ᶜ = e.target ∩ Fᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e.map_source (hs z), hz⟩
      · rintro ⟨hy, hn⟩
        refine ⟨e.symm y, ?_, e.right_inv hy⟩
        change e (e.symm y) ∉ F
        rwa [e.right_inv hy]
    rwa [eq] at img

/-- In particular the complement of the finite set of critical values is connected. -/
theorem connected_regular_curve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [ConnectedSpace S] [T2Space S] {F : Set S} (hF : F.Finite) : IsConnected Fᶜ :=
  connected_curve_countable_compl hF.countable

end NonlinearBKNMorphism.Subexamples.MultiSection
