import ComplexFiberBundle.Topology.Surfaces.FrameSewing
import ComplexFiberBundle.Topology.Surfaces.WordMap

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} {a b : α → I → RoundDisk}
  {w u v : List α} {x y : RoundDisk} {i j : α}
variable {S : Type*} [TopologicalSpace S] {rev : α → α} {q : RoundDisk → S}
/-- The first seam becomes a boundary pair and the second boundary
pair becomes the new seam. All other labels stay on their old piece. -/
structure Flip (rev : α → α) (i j : α) (u v u' v' : List α) : Prop where
  ij : rev i = j
  ji : rev j = i
  ji₁ : j ∈ u
  ij₁ : i ∈ v
  ij₂ : i ∈ u'
  ji₂ : j ∈ v'
  stable : ∀ k, k ≠ i → k ≠ j → (k ∈ u' ↔ k ∈ u) ∧ (k ∈ v' ↔ k ∈ v)

variable {c c' : α → I → RoundDisk} {l r l' r' : RoundDisk → RoundDisk}
   {u' v' : List α}

lemma Flip.symm (h : Flip rev i j u v u' v') : Flip rev j i u' v' u v :=
  ⟨h.ji,h.ij,h.ij₂,h.ji₂,h.ji₁,h.ij₁,fun k hj hi =>
    ⟨(h.stable k hi hj).1.symm,(h.stable k hi hj).2.symm⟩⟩

namespace CutDisk

variable (P : CutDisk i j u v a b c l r)
    (Q : CutDisk j i u' v' a b c' l' r') (h : Flip rev i j u v u' v')

include P Q h

lemma reroute {Y : Type*} (hi : Function.Involutive rev) (hw : PairedWord rev (u' ++ v'))
    {p : RoundDisk → Y} (hp : Respects rev (u ++ v) c p) :
    ∃ f : RoundDisk → Y, (∀ x, f (l' x) = p (l x)) ∧ (∀ x, f (r' x) = p (r x)) ∧
      Respects rev (u' ++ v') c' f := by
  have he (t : I) : p (l (a j t)) = p (r (b i (σ t))) := by
    have t₁ := hp j (List.mem_append.mpr (.inl h.ji₁)) t
    rw [h.ji,P.left j h.ji₁,P.right i h.ij₁] at t₁
    exact t₁
  obtain ⟨f,hl,hr⟩ := Q.factors (p := fun z => p (l z)) (q := fun z => p (r z)) he
  have rest (k : α) (hk : k ∈ u' ++ v') (ha : k ≠ i) (hb : k ≠ j) :
      k ∈ u ++ v ∧ ∀ t, f (c' k t) = p (c k t) := by
    rcases List.mem_append.mp hk with hk|hk
    · have hu := (h.stable k ha hb).1.mp hk
      refine ⟨List.mem_append.mpr (.inl hu),fun t => ?_⟩
      rw [Q.left k hk,P.left k hu,hl]
    · have hv := (h.stable k ha hb).2.mp hk
      refine ⟨List.mem_append.mpr (.inr hv),fun t => ?_⟩
      rw [Q.right k hk,P.right k hv,hr]
  have matched (t : I) : f (c' i t) = f (c' j (σ t)) := by
    rw [Q.left i h.ij₂,Q.right j h.ji₂,hl,hr]
    exact congrArg p ((P.seam _ _).mpr ⟨t,rfl,rfl⟩)
  refine ⟨f,hl,hr,?_⟩
  intro k hk t
  by_cases ha : k = i
  · subst k
    rw [h.ij]
    exact matched t
  by_cases hb : k = j
  · subst k
    rw [h.ji]
    simpa using (matched (σ t)).symm
  obtain ⟨ho,he₁⟩ := rest k hk ha hb
  have he₂ := (rest _ (hw.2 k hk) (fun e => hb (hi.injective (e.trans h.ji.symm)))
    (fun e => ha (hi.injective (e.trans h.ij.symm)))).2
  rw [he₁,he₂,hp k ho]

lemma reroute_wordMap (hi : Function.Involutive rev) (hw : PairedWord rev (u ++ v))
    (hw' : PairedWord rev (u' ++ v')) (hq : WordMap rev (u ++ v) c q) :
    ∃ f : RoundDisk → S, WordMap rev (u' ++ v') c' f := by
  obtain ⟨f,hl,hr,hf⟩ := P.reroute Q h hi hw' hq.respects
  refine ⟨f,Q.continuous_paste ?_ ?_,?_,hf,?_⟩
  · rw [show f ∘ l' = q ∘ l from funext hl]
    exact hq.cont.comp P.lc
  · rw [show f ∘ r' = q ∘ r from funext hr]
    exact hq.cont.comp P.rc
  · intro z
    obtain ⟨x,rfl⟩ := hq.onto z
    rcases P.cover x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,hl y⟩
    · exact ⟨_,hr y⟩
  intro k hk x y e
  obtain ⟨g,h₁,h₂,hg⟩ := Q.reroute P h.symm hi hw hk
  have rep (t : RoundDisk) : ∃ z, q z = f t ∧ g z = k t := by
    rcases Q.cover t with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,(hl y).symm,h₁ y⟩
    · exact ⟨_,(hr y).symm,h₂ y⟩
  obtain ⟨s,hx,hs⟩ := rep x
  obtain ⟨t,hy,ht⟩ := rep y
  exact hs.symm.trans ((hq.tests g hg s t (hx.trans (e.trans hy.symm))).trans ht)

end CutDisk

/-- Cutting across two arbitrary sectors and joining along the old
opposite pair preserves the topology, including all vertex relations. -/
theorem Models.slide (hi : Function.Involutive rev) (i : α) (B C D E : List α)
    (hw : PairedWord rev ([i] ++ B ++ C ++ [rev i] ++ D ++ E))
    (h : Models S rev ([i] ++ B ++ C ++ [rev i] ++ D ++ E)) :
    Models S rev ([i] ++ C ++ B ++ [rev i] ++ E ++ D) := by
  let u := C ++ [rev i] ++ D
  let v := E ++ [i] ++ B
  let u' := D ++ [i] ++ C
  let v' := B ++ [rev i] ++ E
  have old : PairedWord rev (u ++ v) := by
    simpa only [u,v,List.append_assoc] using
      (WordReduction.cycle (rev:=rev) ([i] ++ B) (C ++ [rev i] ++ D ++ E)).preserves hi
        (by simpa only [List.append_assoc] using hw)
  have oldM : Models S rev (u ++ v) := by
    have ho : Models S rev (([i] ++ B) ++ (C ++ [rev i] ++ D ++ E)) := by
      simpa only [List.append_assoc] using h
    simpa only [u,v,List.append_assoc] using ho.cycle
  have new : PairedWord rev (u' ++ v') := by
    have ht := (WordReduction.slide (rev:=rev) i B C D E).preserves hi hw
    simpa only [u',v',List.append_assoc] using
      (WordReduction.cycle (rev:=rev) ([i] ++ C ++ B ++ [rev i] ++ E) D).preserves hi ht
  have hf : Flip rev i (rev i) u v u' v' := by
    refine ⟨rfl,hi _,by simp [u],by simp [v],by simp [u'],by simp [v'],?_⟩
    intro k hk hm
    simp only [u,v,u',v',List.mem_append,List.mem_singleton,hk,hm]
    tauto
  obtain ⟨hu,hv,hd⟩ := List.nodup_append'.mp old.1
  have hn : i ∉ u := fun e => hd e hf.ij₁
  have hm : rev i ∉ v := fun e => hd hf.ji₁ e
  obtain ⟨a,ha⟩ := regularFrame (w := i :: u)
    (List.nodup_cons.mpr ⟨hn,hu⟩) (by simp [u]; omega)
  obtain ⟨b,hb⟩ := regularFrame (w := rev i :: v)
    (List.nodup_cons.mpr ⟨hm,hv⟩) (by simp [v]; omega)
  have ha' : Frame (rev i :: u') a := by
    have ht : Frame (([i] ++ C) ++ ([rev i] ++ D)) a := by
      simpa only [u,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using ha
    simpa only [u',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using ht.cycle
  have hb' : Frame (i :: v') b := by
    have ht : Frame (([rev i] ++ E) ++ ([i] ++ B)) b := by
      simpa only [v,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hb
    simpa only [v',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using ht.cycle
  obtain ⟨c,l,r,P⟩ := make_cutDisk ha hb hn hm hd
  have hd' := (List.nodup_append'.mp new.1).2.2
  obtain ⟨c',l',r',Q⟩ := make_cutDisk ha' hb' (fun e => hd' e hf.ji₂)
    (fun e => hd' hf.ij₂ e) hd'
  obtain ⟨q,hq⟩ := oldM.reparametrize old P.frame
  obtain ⟨f,hf'⟩ := P.reroute_wordMap Q hf hi old new hq
  have hh : Models S rev (D ++ ([i] ++ C ++ B ++ [rev i] ++ E)) := by
    simpa only [u',v',List.append_assoc] using
      (show Models S rev (u' ++ v') from ⟨c',f,Q.frame,hf'⟩)
  exact hh.cycle

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
