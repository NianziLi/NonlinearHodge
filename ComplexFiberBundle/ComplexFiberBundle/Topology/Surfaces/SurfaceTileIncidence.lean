import ComplexFiberBundle.Topology.Surfaces.SurfacePairedEdges
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

lemma punctured_ball_connected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball c r \ {c}) := by
  let f := OpenPartialHomeomorph.univBall c r
  have ht : f.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hs : f.source = univ := OpenPartialHomeomorph.univBall_source c r
  have h₀ : f 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have he : f '' ({0}ᶜ : Set ℂ) = ball c r \ {c} := by
    rw [← ht]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨f.map_source (hs ▸ mem_univ _),fun hy => hz ?_⟩
      exact f.injOn (hs ▸ mem_univ _) (hs ▸ mem_univ _) ((show f z = c from hy).trans h₀.symm)
    · rintro ⟨hy,hy'⟩
      refine ⟨f.symm y,fun hh => hy' ?_,f.right_inv hy⟩
      exact (f.right_inv hy).symm.trans ((congrArg f (show f.symm y = 0 from hh)).trans h₀)
  have hd : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  rw [← he]
  exact (isConnected_compl_singleton_of_one_lt_rank hd (0:ℂ)).isPreconnected.image f
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

theorem small_punctured {x : S} {U : Set S} (hu : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ {x}) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy := e.map_source hx
  have hm : U ∈ 𝓝 (e.symm (e x)) := (e.left_inv hx).symm ▸ hu
  have ht : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hy) (e.continuousAt_symm hy hm)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  let B := ball (e x) r
  have hv : B ⊆ e.target := hs.trans inter_subset_left
  have ho : IsOpen (e.symm '' B) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball hv
  refine ⟨e.symm '' B,ho.mem_nhds ⟨e x,mem_ball_self hr,e.left_inv hx⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).2
  · have he : e.symm '' B \ {x} = e.symm '' (B \ {e x}) := by
      ext y
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hn⟩
        refine ⟨z,⟨hz,fun h => hn ?_⟩,rfl⟩
        exact (congrArg e.symm (show z = e x from h)).trans (e.left_inv hx)
      · rintro ⟨z,⟨hz,hn⟩,rfl⟩
        refine ⟨⟨z,hz,rfl⟩,fun h => hn ?_⟩
        exact (e.right_inv (hv hz)).symm.trans (congrArg e (show e.symm z = x from h))
    rw [he]
    exact (punctured_ball_connected (e x) hr).image _ (e.continuousOn_symm.mono
      (sdiff_subset.trans hv))

variable [T2Space S] {F : Set (Disk S)} {R : Set (PatchTile S)} {V : Set S}
  {P Q : PatchTile S} {x : S}

/-- A small punctured neighborhood misses all cut points and can meet
only closed edges incident at the puncture. -/
lemma EdgePartition.small_star (h : EdgePartition F R V) (x : S) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W \ {x}) ∧ ∀ z ∈ W \ {x}, z ∉ V ∧
      ∀ E ∈ allEdges R V, z ∈ E → x ∈ E := by
  let N := {E ∈ allEdges R V | x ∉ E}
  have hf : N.Finite := h.finite.subset fun _ h => h.1
  have hc : IsClosed (⋃ E ∈ N, E) :=
    hf.isClosed_biUnion fun _ he => (h.arcs _ he.1).compact.isClosed
  let W := (V \ {x}) ∪ ⋃ E ∈ N, E
  have hn : x ∈ Wᶜ := by
    rintro (hx|hx)
    · exact hx.2 rfl
    obtain ⟨E,he,hx⟩ := mem_iUnion₂.mp hx
    exact he.2 hx
  have ho : IsOpen Wᶜ := (h.cuts.finite.sdiff.isClosed.union hc).isOpen_compl
  obtain ⟨U,hu,hs,hc'⟩ := small_punctured (ho.mem_nhds hn)
  refine ⟨U,hu,hc',?_⟩
  intro z hz
  refine ⟨fun hv => hs hz.1 (Or.inl ⟨hv,hz.2⟩),?_⟩
  intro E he hz'
  by_contra hx
  exact hs hz.1 (Or.inr (mem_biUnion (show E ∈ N from ⟨he,hx⟩) hz'))

lemma Partition.puncture_meets (h : Partition F R) (hp : P ∈ R) (hq : Q ∈ R)
    (hn : P ≠ Q) (hx : x ∈ P.area) (hy : x ∈ Q.area) {W : Set S} (hw : W ∈ 𝓝 x) :
    ((W \ {x}) ∩ P.area).Nonempty := by
  have g := h.good P hp
  rw [← g.closure_eq] at hx
  obtain ⟨z,hz,hm⟩ := mem_closure_iff_nhds.mp hx W hw
  refine ⟨z,⟨hz,?_⟩,g.sub hm⟩
  rintro (rfl : z = x)
  exact disjoint_left.mp (h.separate P hp Q hq hn) hm hy

/-- Any property of incident tiles which is preserved on crossing an edge
through x is constant on the whole star of x, even when x is a vertex. -/
theorem EdgePartition.incidence_connected (h : EdgePartition F R V)
    (hp : P ∈ R) (hq : Q ∈ R) (hx : x ∈ P.area) (hy : x ∈ Q.area)
    (D : PatchTile S → Prop)
    (hc : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → ∀ E ∈ A.edges V, E ∈ B.edges V → x ∈ E → D A → D B)
    (hd : D P) : D Q := by
  by_contra hn
  have hne : P ≠ Q := fun he => hn (he ▸ hd)
  let U := {A ∈ R | D A}
  let L := {A ∈ R | ¬ D A}
  let A := ⋃ a ∈ U, a.area
  let B := ⋃ b ∈ L, b.area
  have hf : U.Finite := h.partition.finite.subset (fun _ hm => hm.1)
  have hf' : L.Finite := h.partition.finite.subset (fun _ hm => hm.1)
  have ha : IsClosed A := hf.isClosed_biUnion fun a he =>
    (h.partition.good a he.1).compact.isClosed
  have hb : IsClosed B := hf'.isClosed_biUnion fun b he =>
    (h.partition.good b he.1).compact.isClosed
  obtain ⟨W,hw,hpre,hstar⟩ := h.small_star x
  have hab : W \ {x} ⊆ A ∪ B := by
    intro y _
    obtain ⟨a,h₁,h₂⟩ := h.partition.cover y
    by_cases h₃ : D a
    · exact Or.inl (mem_biUnion (show a ∈ U from ⟨h₁,h₃⟩) h₂)
    · exact Or.inr (mem_biUnion (show a ∈ L from ⟨h₁,h₃⟩) h₂)
  obtain ⟨s,hs,hs'⟩ := h.partition.puncture_meets hp hq hne hx hy hw
  obtain ⟨t,ht,ht'⟩ := h.partition.puncture_meets hq hp hne.symm hy hx hw
  obtain ⟨z,hz,haz,hbz⟩ := isPreconnected_closed_iff.mp hpre _ _ ha hb hab
    ⟨s,hs,mem_biUnion (show P ∈ U from ⟨hp,hd⟩) hs'⟩
    ⟨t,ht,mem_biUnion (show Q ∈ L from ⟨hq,hn⟩) ht'⟩
  obtain ⟨a,⟨ha₁,ha₂⟩,haz⟩ := mem_iUnion₂.mp haz
  obtain ⟨b,⟨hb₁,hb₂⟩,hbz⟩ := mem_iUnion₂.mp hbz
  have hne' : a ≠ b := fun he => hb₂ (he ▸ ha₂)
  have hm := h.partition.frontier_meet ha₁ hb₁ hne' haz hbz
  have hm' := h.partition.frontier_meet hb₁ ha₁ hne'.symm hbz haz
  rw [h.boundaries _ ha₁] at hm
  obtain ⟨E,he,hze⟩ := mem_iUnion₂.mp hm
  have he' : E ∈ allEdges R V := mem_biUnion ha₁ he
  have hze' : z ∈ E \ V := ⟨hze,(hstar z hz).1⟩
  have hbe := (h.cuts.on_boundary_iff h.general h.partition h.priority he' hb₁ hze').mp hm'
  exact hb₂ (hc a ha₁ b hb₁ hne' E he hbe ((hstar z hz).2 E he' hze) ha₂)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
