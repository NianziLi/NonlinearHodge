import ComplexFiberBundle.Topology.Surfaces.SurfaceTreeAssembly

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {P Q T o : PatchTile S} {B : Set (Set S)}
variable {f g : TilePoints R → RoundDisk} {l r : RoundDisk → RoundDisk}

structure Seam (a b : RoundTime → RoundDisk) (l r : RoundDisk → RoundDisk) : Prop where
  cl : Continuous l
  cr : Continuous r
  il : Function.Injective l
  ir : Function.Injective r
  cover : ∀ z, z ∈ range l ∨ z ∈ range r
  common : ∀ p q, l p = r q ↔ ∃ t, a t = p ∧ b t = q
  left : ∀ p, (l p).val ∈ sphere (0:ℂ) 1 ↔ p.val ∈ sphere (0:ℂ) 1 ∧
    ∀ t : RoundTime, t.val ∈ Ioo (0:ℝ) 1 → a t ≠ p
  right : ∀ p, (r p).val ∈ sphere (0:ℂ) 1 ↔ p.val ∈ sphere (0:ℂ) 1 ∧
    ∀ t : RoundTime, t.val ∈ Ioo (0:ℝ) 1 → b t ≠ p

/- On old tiles use l, on the newly attached tile use r. -/
open Classical in
def splice (U : Set (PatchTile S)) (l r : RoundDisk → RoundDisk)
    (f g : TilePoints R → RoundDisk) (p : TilePoints R) : RoundDisk :=
  if p.1.val ∈ U then l (f p) else r (g p)

lemma splice_old {p : TilePoints R} (hp : p.1.val ∈ U) :
    splice U l r f g p = l (f p) := ite_eq_left hp

lemma splice_new {p : TilePoints R} (hp : p.1.val ∉ U) :
    splice U l r f g p = r (g p) := ite_eq_right hp

lemma splice_continuous (hf : Continuous f) (hg : Continuous g)
    (hl : Continuous l) (hr : Continuous r) : Continuous (splice U l r f g) := by
  apply continuous_sigma_iff.mpr
  intro i
  by_cases hi : i.val ∈ U
  · simpa only [Function.comp_def,splice,ite_eq_left hi] using
      hl.comp (hf.comp (continuous_sigmaMk (i := i)))
  · simpa only [Function.comp_def,splice,ite_eq_right hi] using
      hr.comp (hg.comp (continuous_sigmaMk (i := i)))

namespace Sewn

theorem splice_respects (j : Sewn V U B f) (h : EdgePartition F R V)
    (tr : DualTree R V o U B) (hp : P ∈ U) (hq : Q ∈ R) (hn : Q ∉ U)
    (he : E ∈ P.edges V) (he' : E ∈ Q.edges V) (a : EdgeRun V E)
    (hs : E ⊆ P.area) (ht : E ⊆ Q.area)
    (m : Seam (f ∘ a.lift (tr.sub hp) hs) (g ∘ a.lift hq ht) l r)
    (p q : TilePoints R) (hh : Stitch V (insert E B) p q) :
    splice U l r f g p = splice U l r f g q := by
  have eq (u v : TilePoints R) (hu : u.1.val = P) (hv : v.1.val = Q)
      (hx : tilePoint u ∈ E) (hy : tilePoint u = tilePoint v) :
      splice U l r f g u = splice U l r f g v := by
    rw [splice_old (show u.1.val ∈ U from hu ▸ hp),
      splice_new (show v.1.val ∉ U from hv ▸ hn)]
    obtain ⟨t,h₁⟩ := a.full.symm.subset hx
    exact (m.common _ _).mpr ⟨t,
      congrArg f (tilePoint_same (p := a.lift (tr.sub hp) hs t) (q := u) hu.symm h₁),
      congrArg g (tilePoint_same (p := a.lift hq ht t) (q := v) hv.symm (h₁.trans hy))⟩
  obtain ⟨hne,A,ha,hp',hq',hx,hy⟩ := hh
  rcases ha with h₀|ha
  · subst A
    have hne' : P ≠ Q := fun e => hn (e ▸ hp)
    have hm : E ∈ allEdges R V := mem_biUnion hq he'
    have h₁ := paired_third (h.paired _ hm) (tr.sub hp) hq p.1.property hne' he he' hp'
    have h₂ := paired_third (h.paired _ hm) (tr.sub hp) hq q.1.property hne' he he' hq'
    rcases h₁ with ep|ep <;> rcases h₂ with eq'|eq'
    · exact (hne (ep.trans eq'.symm)).elim
    · exact eq p q ep eq' hx hy
    · exact (eq q p eq' ep (hy ▸ hx) hy.symm).symm
    · exact (hne (ep.trans eq'.symm)).elim
  · rw [splice_old (tr.all_incident h ha p.1.property hp'),
      splice_old (tr.all_incident h ha q.1.property hq')]
    exact congrArg l (j.respect p q ⟨hne,A,ha,hp',hq',hx,hy⟩)

theorem splice_exact (j : Sewn V U B f) (k : Sewn V {Q} ∅ g)
    (hpr : P ∈ R) (hp : P ∈ U) (hq : Q ∈ R) (hn : Q ∉ U)
    (he : E ∈ P.edges V) (he' : E ∈ Q.edges V) (a : EdgeRun V E)
    (hs : E ⊆ P.area) (ht : E ⊆ Q.area)
    (m : Seam (f ∘ a.lift hpr hs) (g ∘ a.lift hq ht) l r)
    (p q : TilePoints R) (hu : p.1.val ∈ insert Q U) (hv : q.1.val ∈ insert Q U)
    (e : splice U l r f g p = splice U l r f g q) : Joined V (insert E B) p q := by
  have hn' : P ≠ Q := fun e => hn (e ▸ hp)
  have cross (u v : TilePoints R) (hu : u.1.val ∈ U) (hv : v.1.val = Q)
      (heq : splice U l r f g u = splice U l r f g v) :
      Joined V (insert E B) u v := by
    rw [splice_old hu,splice_new (show v.1.val ∉ U from hv ▸ hn)] at heq
    obtain ⟨t,h₁,h₂⟩ := (m.common _ _).mp heq
    let x := a.lift hpr hs t
    let y := a.lift hq ht t
    have hx : Joined V B u x := j.exact_fiber u x hu hp h₁.symm
    have hy : Joined V ∅ y v := k.exact_fiber y v rfl hv h₂
    have hs' : Stitch V (insert E B) x y := ⟨hn',E,Or.inl rfl,he,he',a.mem t,rfl⟩
    exact .trans _ x _ (Joined.mono hx (subset_insert _ _))
      (.trans _ y _ (.rel _ _ hs') (Joined.mono hy (empty_subset _)))
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · have hp' : p.1.val ∉ U := hu ▸ hn
    have hq' : q.1.val ∉ U := hv ▸ hn
    rw [splice_new hp',splice_new hq'] at e
    exact Joined.mono (k.exact_fiber p q hu hv (m.ir e)) (empty_subset _)
  · exact .symm _ _ (cross q p hv hu e.symm)
  · exact cross p q hu hv e
  · rw [splice_old hu,splice_old hv] at e
    exact Joined.mono (j.exact_fiber p q hu hv (m.il e)) (subset_insert _ _)

end Sewn

theorem Sewn.adjoin [T2Space S] (h : EdgePartition F R V)
    (tr : DualTree R V o U B) (j : Sewn V U B f) (k : Sewn V {Q} ∅ g)
    (hp : P ∈ U) (hq : Q ∈ R) (hn : Q ∉ U)
    (he : E ∈ P.edges V) (he' : E ∈ Q.edges V) (a : EdgeRun V E)
    (hs : E ⊆ P.area) (ht : E ⊆ Q.area)
    (m : Seam (f ∘ a.lift (tr.sub hp) hs) (g ∘ a.lift hq ht) l r) :
    Sewn V (insert Q U) (insert E B) (splice U l r f g) := by
  refine ⟨splice_continuous j.continuous k.continuous m.cl m.cr,?_,
    j.splice_respects h tr hp hq hn he he' a hs ht m,
    j.splice_exact k (tr.sub hp) hp hq hn he he' a hs ht m,?_⟩
  · intro z
    rcases m.cover z with ⟨u,rfl⟩|⟨u,rfl⟩
    · obtain ⟨p,hp',rfl⟩ := j.onto u
      exact ⟨p,Or.inr hp',splice_old hp'⟩
    · obtain ⟨p,(hp' : p.1.val = Q),rfl⟩ := k.onto u
      exact ⟨p,Or.inl hp',splice_new (hp' ▸ hn)⟩
  intro p hu hx
  rcases hu with eq|hu
  · have hout : p.1.val ∉ U := eq ▸ hn
    have hne : P ∉ ({Q} : Set (PatchTile S)) := fun he => hn ((show P = Q from he) ▸ hp)
    rw [splice_new hout,m.right,k.rim p eq hx]
    constructor
    · rintro ⟨⟨hfr,_⟩,h₁⟩
      refine ⟨hfr,?_⟩
      rintro A (rfl|ha) ha'
      · exact (k.mouth h a hq rfl he' (tr.sub hp) hne he ht eq hx hfr).mp h₁ ha'
      · obtain ⟨T,hT,_,_,_,heT,_⟩ := tr.selected ha
        have hm : A ∈ allEdges R V := mem_biUnion (tr.sub hT) heT
        have ht' := (h.cuts.on_boundary_iff h.general h.partition h.priority hm p.1.property
          ⟨ha',hx⟩).mp hfr
        exact hout (tr.all_incident h ha p.1.property ht')
    · rintro ⟨hfr,h₁⟩
      exact ⟨⟨hfr,fun _ h' => (notMem_empty _ h').elim⟩,
        (k.mouth h a hq rfl he' (tr.sub hp) hne he ht eq hx hfr).mpr (h₁ E (Or.inl rfl))⟩
  · rw [splice_old hu,m.left,j.rim p hu hx]
    constructor
    · rintro ⟨⟨hfr,hb⟩,h₁⟩
      refine ⟨hfr,?_⟩
      rintro A (rfl|ha)
      · exact (j.mouth h a (tr.sub hp) hp he hq hn he' hs hu hx hfr).mp h₁
      · exact hb A ha
    · rintro ⟨hfr,h₁⟩
      exact ⟨⟨hfr,fun A ha => h₁ A (Or.inr ha)⟩,
        (j.mouth h a (tr.sub hp) hp he hq hn he' hs hu hx hfr).mpr (h₁ E (Or.inl rfl))⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
