import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase
import ComplexFiberBundle.Geometry.HodgeVariation.OpenHolomorphicInverse

noncomputable section
open Set Filter Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Analysis.ComplexAnalysis
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B : Type*} [TopologicalSpace B] {X : B → Type*}
    [∀ b, TopologicalSpace (X b)] {N : ComplexBase B}
    (c d : ∀ b, OpenPartialHomeomorph (X b) ℂ)

namespace MixedTransition

def overlap : Set (B × ℂ) :=
  {p | p.2 ∈ (c p.1).target ∧ (c p.1).symm p.2 ∈ (d p.1).source}

def domain (N : ComplexBase B) (b : B) : Set (Coord (N.dim b) × ℂ) :=
  {p | p.1 ∈ (N.c b).target ∧ ((N.c b).symm p.1,p.2) ∈ overlap c d}

def change (N : ComplexBase B) (b : B) (z : Coord (N.dim b) × ℂ) :=
  (z.1,d ((N.c b).symm z.1) ((c ((N.c b).symm z.1)).symm z.2))

theorem hit (b : B) (z : Coord (N.dim b) × ℂ) (hz : z ∈ domain c d N b) :
    change c d N b z ∈ domain d c N b ∧ change d c N b (change c d N b z) = z := by
  let t := (N.c b).symm z.1
  have hc : z.2 ∈ (c t).target := hz.2.1
  have hd : (c t).symm z.2 ∈ (d t).source := hz.2.2
  refine ⟨⟨hz.1,(d t).map_source hd,?_⟩,Prod.ext rfl ?_⟩
  · change (d t).symm (d t ((c t).symm z.2)) ∈ (c t).source
    rw [(d t).left_inv hd]
    exact (c t).map_target hc
  · change c t ((d t).symm (d t ((c t).symm z.2))) = z.2
    rw [(d t).left_inv hd,(c t).right_inv hc]

theorem open_domain (h : IsOpen (overlap c d)) (b : B) :
    IsOpen (domain c d N b) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have ht : z.1 ∈ (N.c b).target := hz.1
  have hc : ContinuousAt (fun w : Coord (N.dim b) × ℂ => ((N.c b).symm w.1,w.2)) z :=
    (((N.c b).continuousAt_symm ht).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [continuousAt_fst ((N.c b).open_target.mem_nhds ht),
    hc (h.mem_nhds hz.2)] with w hw hw'
  exact ⟨hw,hw'⟩

end MixedTransition

open MixedTransition

structure MixedTransition (N : ComplexBase B) (c d : ∀ b, OpenPartialHomeomorph (X b) ℂ) :
    Prop where
  op : IsOpen (overlap c d)
  hol : ∀ b (z : Coord (N.dim b) × ℂ), z ∈ domain c d N b →
    DifferentiableAt ℂ (fun w : Coord (N.dim b) × ℂ =>
      d ((N.c b).symm w.1) ((c ((N.c b).symm w.1)).symm w.2)) z

namespace MixedTransition

variable {c d}

theorem inverse_germ (h : MixedTransition N c d) (b : B) (z : Coord (N.dim b) × ℂ)
    (hz : z ∈ domain d c N b) :
    domain d c N b ∈ 𝓝 z ∧ DifferentiableAt ℂ (change d c N b) z := by
  let F := change c d N b
  let x := change d c N b z
  have hx : x ∈ domain c d N b := (hit d c b z hz).1
  have he : F x = z := (hit d c b z hz).2
  have ho : IsOpen (domain c d N b) := open_domain c d h.op b
  have hi : InjOn F (domain c d N b) := by
    intro p hp q hq e
    exact (hit c d b p hp).2.symm.trans
      ((congrArg (change d c N b) e).trans (hit c d b q hq).2)
  have ha : AnalyticAt ℂ F x :=
    differentiableOn_analyticOnNhd ho
      (fun w hw => (differentiableAt_fst.prodMk (h.hol b w hw)).differentiableWithinAt) _ hx
  obtain ⟨G,hG,hr,hl⟩ := analytic_inverse_germ ha (ho.mem_nhds hx) hi
  have hg := hl.self_of_nhds
  rw [he] at hG hr hg
  have hs : ∀ᶠ w in 𝓝 z, w ∈ domain d c N b ∧ change d c N b w = G w := by
    filter_upwards [hr,hG.continuousAt (ho.mem_nhds (show G z ∈ _ by rw [hg]; exact hx))]
      with w hw hgw
    have q := hit c d b (G w) hgw
    rw [show change c d N b (G w) = w from hw] at q
    exact q
  exact ⟨hs.mono fun _ hw => hw.1,hG.differentiableAt.congr_of_eventuallyEq (hs.mono fun _ hw => hw.2)⟩

theorem reverse (h : MixedTransition N c d) : MixedTransition N d c := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun b z hz => (h.inverse_germ b z hz).2.snd⟩
  rintro ⟨b,z⟩ hz
  let u := N.c b
  have hb : b ∈ u.source := N.mem b
  have hx : (u b,z) ∈ domain d c N b := by
    refine ⟨u.map_source hb,?_⟩
    change (u.symm (u b),z) ∈ overlap d c
    rw [u.left_inv hb]
    exact hz
  have hc : ContinuousAt (fun p : B × ℂ => (u p.1,p.2)) (b,z) :=
    ((u.continuousAt hb).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [hc (h.inverse_germ b _ hx).1,continuousAt_fst (u.open_source.mem_nhds hb)]
    with p hp hp'
  have h' : (u.symm (u p.1),p.2) ∈ overlap d c := hp.2
  rw [u.left_inv hp'] at h'
  exact h'

end MixedTransition

theorem RelativeCoordinates.union {ι κ : Type*}
    {p : ∀ b, ι → OpenPartialHomeomorph (X b) ℂ}
    {q : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ}
    (hp : RelativeCoordinates N p) (hq : RelativeCoordinates N q)
    (h : ∀ i j, MixedTransition N (fun b => p b i) (fun b => q b j)) :
    RelativeCoordinates N (fun b => Sum.elim (p b) (q b)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b x
    obtain ⟨i,hi⟩ := hp.1 b x
    exact ⟨.inl i,hi⟩
  · rintro (i|j)
    · exact hp.2.1 i
    · exact hq.2.1 j
  · rintro (i|i) (j|j)
    · exact hp.2.2.1 i j
    · exact (h i j).op
    · exact (h j i).reverse.op
    · exact hq.2.2.1 i j
  · rintro b (i|i) (j|j) z hz hi hj
    · exact hp.2.2.2 b i j z hz hi hj
    · exact (h i j).hol b z ⟨hz,hi,hj⟩
    · exact (h j i).reverse.hol b z ⟨hz,hi,hj⟩
    · exact hq.2.2.2 b i j z hz hi hj

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
