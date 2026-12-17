import ComplexFiberBundle.Topology.Surfaces.SurfaceDiskGraph
import ComplexFiberBundle.Topology.Surfaces.VerticalGraphOrder

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {V : Set S}

/-- The part of the graph seen in the closed coordinate disk. -/
def traceIn (A : Disk S) (F : Set (Disk S)) : Set ℂ :=
  A.coord '' (A.carrier ∩ skeleton F)

lemma traceIn_subset (A : Disk S) (F : Set (Disk S)) :
    traceIn A F ⊆ closedBall A.c A.r := by
  rintro _ ⟨_,⟨hx,_⟩,rfl⟩
  exact hx.2

lemma sphere_subset_traceIn {A : Disk S} (ha : A ∈ F) : sphere A.c A.r ⊆ traceIn A F := by
  intro z hz
  have ht := A.fits (sphere_subset_closedBall hz)
  have hr : A.coord.symm z ∈ A.rim :=
    ⟨A.coord.map_target ht,show A.coord (A.coord.symm z) ∈ sphere A.c A.r by
      rwa [A.coord.right_inv ht]⟩
  exact ⟨A.coord.symm z,⟨A.rim_sub hr,mem_biUnion ha hr⟩,A.coord.right_inv ht⟩

theorem Arc.in_disk [T2Space S] {A : Disk S} (ha : A ∈ F)
    (h : Suitable F V) (p : Arc F V) {x : S} (hx : x ∈ p.closedArc) (hx' : x ∈ A.core) :
    p.closedArc ⊆ A.carrier := by
  by_cases e : p.disk = A
  · rw [← e]
    exact p.closed_sub.trans p.disk.rim_sub
  have hj : Disjoint p.openArc A.rim := by
    apply disjoint_left.mpr
    intro y hy hz
    exact disjoint_left.mp p.open_avoids hy
      (h.crossing ⟨p.disk,p.mem,A,ha,e,p.closed_sub (p.open_sub hy),hz⟩)
  have hk : IsPreconnected p.openArc :=
    isPreconnected_Ioo.image p.disk.edge p.disk.edge_continuous.continuousOn
  have hl : p.closedArc ⊆ closure p.openArc := by
    unfold Arc.closedArc
    rw [← closure_Ioo p.gap.lt.ne]
    exact image_closure_subset_closure_image p.disk.edge_continuous
  rcases A.side hk hj with ho|ho
  · exact hl.trans (closure_minimal (ho.trans A.core_sub) A.carrier_compact.isClosed)
  exact absurd hx' ((closure_minimal (ho.trans (compl_subset_compl.mpr A.core_sub))
    A.core_open.isClosed_compl) (hl hx))

theorem trace_arcs [T2Space S] {A : Disk S} (ha : A ∈ F) (h : Suitable F V) :
    traceIn A F = ⋃ p : {p : Arc F V // p.closedArc ⊆ A.carrier},
      (A.coord ∘ p.val.disk.edge) '' Icc p.val.a p.val.b := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hg⟩,rfl⟩
    have hp : ∃ p : Arc F V, x ∈ p.closedArc ∧ p.closedArc ⊆ A.carrier := by
      rcases (show dist (A.coord x) A.c ≤ A.r from hx.2).lt_or_eq with e|e
      · obtain ⟨p,hp⟩ := mem_iUnion.mp ((arcs_cover h) ▸ hg : x ∈ ⋃ p : Arc F V, p.closedArc)
        exact ⟨p,hp,p.in_disk ha h hp ⟨hx.1,e⟩⟩
      have hr : x ∈ A.rim := ⟨hx.1,e⟩
      rw [A.rim_image] at hr
      obtain ⟨t,ht,rfl⟩ := hr
      have h₀ : -Real.pi ∈ cuts V A := ⟨⟨le_rfl,by linarith [Real.pi_pos]⟩,h.left _ ha⟩
      have h₁ : Real.pi ∈ cuts V A :=
        ⟨⟨by linarith [Real.pi_pos],le_rfl⟩,show A.edge Real.pi ∈ V by
          rw [← A.seam]; exact h.left _ ha⟩
      have cover (s : ℝ) (hs : s ∈ Ico (-Real.pi) Real.pi) :
          ∃ p : Arc F V, A.edge s ∈ p.closedArc ∧ p.closedArc ⊆ A.carrier := by
        obtain ⟨a,b,hg,ht⟩ := gap_cover (cuts_finite h.finite A) h₀ h₁ hs
        let p : Arc F V := ⟨A,ha,a,b,hg⟩
        exact ⟨p,⟨s,Ico_subset_Icc_self ht,rfl⟩,p.closed_sub.trans A.rim_sub⟩
      rcases ht.2.eq_or_lt with he|he
      · rw [he,← A.seam]
        exact cover _ ⟨le_rfl,by linarith [Real.pi_pos]⟩
      exact cover _ ⟨ht.1,he⟩
    obtain ⟨p,⟨t,ht,rfl⟩,hpa⟩ := hp
    exact mem_iUnion.mpr ⟨⟨p,hpa⟩,t,ht,rfl⟩
  · intro hz
    obtain ⟨p,t,ht,rfl⟩ := mem_iUnion.mp hz
    have hp : p.val.disk.edge t ∈ p.val.closedArc := ⟨t,ht,rfl⟩
    exact ⟨_,⟨p.property hp,mem_biUnion p.val.mem (p.val.closed_sub hp)⟩,rfl⟩

structure Branch where
  a : ℝ
  b : ℝ
  path : ℝ → ℂ

namespace Branch
variable (p : Branch)
def body : Set ℂ := p.path '' Icc p.a p.b
def inner : Set ℂ := p.path '' Ioo p.a p.b
def abscissa (t : ℝ) := (p.path t).re
def Moves : Prop := StrictMonoOn p.abscissa (Icc p.a p.b) ∨ StrictAntiOn p.abscissa (Icc p.a p.b)

structure Regular : Prop where
  lt : p.a < p.b
  analytic : AnalyticOnNhd ℝ p.path (Icc p.a p.b)
  simple : InjOn p.path (Icc p.a p.b)
  projection : p.Moves ∨ ∃ k, ∀ t ∈ Icc p.a p.b, p.abscissa t = k

end Branch

structure CutTrace (K : Set ℂ) (B : Set Branch) : Prop where
  finite : B.Finite
  regular : ∀ p ∈ B, p.Regular
  cover : K = ⋃ p ∈ B, p.body
  separate : ∀ p ∈ B, ∀ q ∈ B, ∀ z ∈ p.inner, z ∈ q.body → p = q


lemma gap_full {C : Set ℝ} (hc : C.Finite) {u v t : ℝ} (hlt : u < v)
    (hu : u ∈ C) (hv : v ∈ C) (ht : t ∈ Icc u v) :
    ∃ a b, Gap C a b ∧ t ∈ Icc a b := by
  rcases ht.2.eq_or_lt with e|e
  · subst t
    obtain ⟨a,ha,hmax⟩ := (hc.inter_of_left (Iio v)).isCompact.exists_isMaxOn
      ⟨u,hu,hlt⟩ (continuousOn_id : ContinuousOn (fun x : ℝ => x) _)
    refine ⟨a,v,⟨ha.1,hv,ha.2,?_⟩,le_of_lt ha.2,le_rfl⟩
    intro x hx
    rcases lt_or_ge x v with h|h
    · exact Or.inl (hmax ⟨hx,h⟩)
    · exact Or.inr h
  obtain ⟨a,b,g,h⟩ := gap_cover hc hu hv ⟨ht.1,e⟩
  exact ⟨a,b,g,Ico_subset_Icc_self h⟩

lemma analytic_arc_split {a b : ℝ} {z : ℝ → ℂ}
    (hab : a < b) (ha : AnalyticOnNhd ℝ z (Icc a b)) (hi : InjOn z (Icc a b)) :
    ∃ B : Set Branch, CutTrace (z '' Icc a b) B ∧ ∀ p ∈ B, p.inner ⊆ z '' Ioo a b := by
  obtain ⟨C,hf,h₀,h₁,hC,hm⟩ := analyticSubdivision (f := fun t => (z t).re) hab
    (fun t ht => (Complex.reCLM.analyticAt _).comp (ha t ht))
  let B : Set Branch := {p | Gap C p.a p.b ∧ p.path = z}
  have sub (p : Branch) (hp : p ∈ B) : Icc p.a p.b ⊆ Icc a b :=
    Icc_subset_Icc (hC hp.1.left).1 (hC hp.1.right).2
  have sub' (p : Branch) (hp : p ∈ B) : Ioo p.a p.b ⊆ Ioo a b :=
    Ioo_subset_Ioo (hC hp.1.left).1 (hC hp.1.right).2
  refine ⟨B,⟨?_,?_,?_,?_⟩,?_⟩
  · refine ((hf.prod hf).image (fun q : ℝ × ℝ => (⟨q.1,q.2,z⟩ : Branch))).subset ?_
    rintro ⟨x,y,w⟩ ⟨g,hw⟩
    change w = z at hw
    subst w
    exact ⟨⟨x,y⟩,⟨g.left,g.right⟩,rfl⟩
  · intro p hp
    have g := hp.1
    refine ⟨g.lt,?_,?_,?_⟩
    · rw [hp.2]
      exact ha.mono (sub p hp)
    · rw [hp.2]
      exact hi.mono (sub p hp)
    · unfold Branch.Moves Branch.abscissa
      rw [hp.2,or_assoc]
      apply hm _ g.left _ g.right g.lt
      apply disjoint_left.mpr
      intro x hx hc
      exact (g.clean x hc).elim (not_le.mpr hx.1) (not_le.mpr hx.2)
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨x,y,g,ht⟩ := gap_full hf hab h₀ h₁ ht
      exact mem_iUnion₂.mpr ⟨⟨x,y,z⟩,⟨g,rfl⟩,t,ht,rfl⟩
    · intro w hw
      obtain ⟨p,hp,t,ht,rfl⟩ := mem_iUnion₂.mp hw
      exact ⟨t,sub p hp ht,congrFun hp.2.symm t⟩
  · rintro p hp q hq _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    rw [hp.2,hq.2] at e
    obtain rfl := hi (sub q hq ht) (sub p hp (Ioo_subset_Icc_self hs)) e
    obtain ⟨he,he'⟩ := hp.1.eq hq.1 hs ht
    have ez := hp.2.trans hq.2.symm
    cases p
    cases q
    dsimp only at he he' ez
    subst_vars
    rfl
  · intro p hp
    unfold Branch.inner
    rw [hp.2]
    exact image_mono (sub' p hp)

/-- Join finite subdivisions of adjacent arcs. An interior branch
point cannot be the endpoint of an arc from a different subdivision. -/
theorem trace_iUnion {ι : Type*} [Finite ι] (K : ι → Set ℂ) (B : ι → Set Branch)
    (h : ∀ i, CutTrace (K i) (B i))
    (he : ∀ i j, ∀ p ∈ B i, ∀ z ∈ p.inner, z ∈ K j → i = j) :
    CutTrace (⋃ i, K i) (⋃ i, B i) := by
  have sub (i : ι) (p : Branch) (hp : p ∈ B i) : p.body ⊆ K i := by
    rw [(h i).cover]
    exact fun _ hx => mem_biUnion hp hx
  refine ⟨finite_iUnion (fun i => (h i).finite),?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact (h i).regular p hi
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [(h i).cover] at hi
      obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hi
      exact mem_iUnion₂.mpr ⟨p,mem_iUnion.mpr ⟨i,hp⟩,hz⟩
    · intro hz
      obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i,sub i p hi hz⟩
  · intro p hp q hq z hz hz'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    obtain rfl := he i j p hi z hz (sub j q hj hz')
    exact (h i).separate p hi q hj z hz hz'

/-- In every disk of the cover the entire graph, including that disk's
own circle, splits into finitely many embedded analytic branches with
strictly monotone or constant first coordinate. -/
theorem trace_branches [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [T2Space S]
    (hF : General F) {A : Disk S} (ha : A ∈ F) :
    ∃ B : Set Branch, CutTrace (traceIn A F) B := by
  have k := marks_suitable hF
  let := arcs_finite hF.finite k.finite
  let I := {p : Arc F (marks F) // p.closedArc ⊆ A.carrier}
  let z (i : I) := A.coord ∘ i.val.disk.edge
  have mem (i : I) {t : ℝ} (ht : t ∈ Icc i.val.a i.val.b) :
      i.val.disk.edge t ∈ A.coord.source := (i.property ⟨t,ht,rfl⟩).1
  have regular (i : I) : AnalyticOnNhd ℝ (z i) (Icc i.val.a i.val.b) :=
    fun t ht => edge_transition i.val.disk A.center (mem i ht)
  have simple (i : I) : InjOn (z i) (Icc i.val.a i.val.b) := by
    intro t ht s hs e
    have he : i.val.value ⟨t,ht⟩ = i.val.value ⟨s,hs⟩ :=
      A.coord.injOn (mem i ht) (mem i hs) e
    exact congrArg Subtype.val ((i.val.value_embedding k).injective he)
  choose B hb he using fun i : I => analytic_arc_split i.val.gap.lt (regular i) (simple i)
  rw [trace_arcs ha k]
  refine ⟨⋃ i, B i,trace_iUnion _ B hb ?_⟩
  intro i j p hp y hy hy'
  obtain ⟨t,ht,rfl⟩ := he i p hp hy
  obtain ⟨s,hs,e⟩ := hy'
  have eq : j.val.disk.edge s = i.val.disk.edge t :=
    A.coord.injOn (mem j hs) (mem i (Ioo_subset_Icc_self ht)) e
  exact Subtype.ext (i.val.unique k j.val ⟨t,ht,rfl⟩ ⟨s,hs,eq⟩)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
