import ComplexFiberBundle.Geometry.HodgeVariation.PartialSmoothGauges

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {T : Type*} [TopologicalSpace T] {t₀ : T}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {P : T → Presentation D H}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

namespace Family

variable {F : Family P t₀} {W V : Set S} {N L : Set T} {h : S × T → G}

/-- Extend the local coordinate of an old gauge to the next chart by
interpolating to identity. Compactness puts the entire overlap inside
a single neighborhood of 1 after shrinking the parameter set. -/
theorem Matches.cut (hg : ComplexSemisimple H e) (hh : F.Matches W N h)
    (i : S) (hi : closure V ×ˢ L ⊆ F.U i)
    (hV : IsCompact (closure V)) (ho : IsOpen L) (ht : t₀ ∈ L) (hn : L ⊆ N)
    {w : S → ℝ} (hw : ∀ x, SmoothRealAt D w x)
    (hw' : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hs : tsupport w ⊆ W) :
    ∃ (L' : Set T) (k : S × T → G), IsOpen L' ∧ t₀ ∈ L' ∧ L' ⊆ L ∧
      F.Matches V L' k ∧
      ∀ p : S × T, p.1 ∈ V → p.2 ∈ L' → w p.1 = 1 → h p = k p := by
  classical
  obtain ⟨B,hB,h1,ends,id1,hc,hd⟩ := interpolate_properties D hg
  let g := F.coord h i
  have zero (x : S) (hx : x ∈ tsupport w) : g (x,t₀) = 1 := by
    simp [g,coord,hh.1 x (hs hx)]
  have key (p : S × T) (hv : p.1 ∈ closure V) (hl : p.2 ∈ L) (hx : p.1 ∈ tsupport w) :
      ContinuousAt g p ∧ SmoothGroupAt D H (fun y => g (y,p.2)) p.1 := by
    have a : p ∈ F.U i := hi ⟨hv,hl⟩
    have b : (p.1,t₀) ∈ F.U i := hi ⟨hv,ht⟩
    exact ⟨(hh.2 p (hs hx) (hn hl)).2 i a b, hh.smooth_coord hg i p (hs hx) (hn hl) a b⟩
  have tube : (closure V ∩ tsupport w) ×ˢ ({t₀} : Set T) ⊆ interior (g ⁻¹' B) := by
    rintro ⟨x,t⟩ ⟨⟨hx,hs'⟩,ht'⟩
    change t = t₀ at ht'
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    exact (key (x,t₀) hx ht hs').1.preimage_mem_nhds (hB.mem_nhds (by
      rw [zero x hs']
      exact h1))
  obtain ⟨_,A,_,hA,hu,ha,hab⟩ := generalized_tube_lemma
    (hV.inter_right (isClosed_tsupport w)) isCompact_singleton isOpen_interior tube
  let L' := L ∩ A
  have ha' : t₀ ∈ L' := ⟨ht,ha (mem_singleton _)⟩
  have small (p : S × T) (hv : p.1 ∈ V) (hl : p.2 ∈ L') (hx : p.1 ∈ tsupport w) :
      g p ∈ B := by
    have a : p.1 ∈ closure V ∩ tsupport w := ⟨subset_closure hv,hx⟩
    change p ∈ g ⁻¹' B
    exact interior_subset (hab (show p ∈ _ ×ˢ A from ⟨hu a,hl.2⟩))
  let I := fun p : S × T => interpolate H e (g p) (w p.1)
  let b := fun p : S × T => if p.1 ∈ tsupport w then I p else 1
  have reg (p : S × T) (hv : p.1 ∈ V) (hl : p.2 ∈ L') :
      ContinuousAt b p ∧ SmoothGroupAt D H (fun y => b (y,p.2)) p.1 := by
    have cc : ContinuousAt (fun y : S => (y,p.2)) p.1 := by fun_prop
    by_cases hx : p.1 ∈ tsupport w
    · have hb := small p hv hl hx
      obtain ⟨c,d⟩ := key p (subset_closure hv) hl.1 hx
      have he : b =ᶠ[𝓝 p] I := by
        filter_upwards [c.eventually (hB.eventually_mem hb)] with q hq
        dsimp only [b]
        split
        · rfl
        · exact (show I q = 1 by
            dsimp only [I]
            rw [image_eq_zero_of_notMem_tsupport (show q.1 ∉ tsupport w from ‹_›)]
            exact (ends _ hq).1).symm
      have cw : ContinuousAt (fun q : S × T => w q.1) p := (hw p.1).1.comp
        (f := Prod.fst) (x := p) continuousAt_fst
      have ci : ContinuousAt I p := (hc _ hb _ (hw' p.1)).comp
        (f := fun q : S × T => (g q,w q.1)) (x := p) (c.prodMk cw)
      exact ⟨ci.congr he.symm, (hd _ _ _ d (hw p.1) hb (hw' p.1)).congr (cc.eventually he)⟩
    · have he : b =ᶠ[𝓝 p] (fun _ => 1) := by
        filter_upwards [(continuousAt_fst (p := p)).eventually
          ((isClosed_tsupport w).isOpen_compl.eventually_mem hx)] with q hq
        exact ite_eq_right hq
      exact ⟨continuousAt_const.congr he.symm, (SmoothGroupAt.one D H _).congr (cc.eventually he)⟩
  have b0 (x : S) (_ : x ∈ V) : b (x,t₀) = 1 := by
    dsimp only [b,I]
    split
    · rw [zero _ ‹_›,id1]
    · rfl
  have hi' : V ×ˢ L' ⊆ F.U i := fun _ hp => hi ⟨subset_closure hp.1,hp.2.1⟩
  refine ⟨L',_,ho.inter hA,ha',inter_subset_left,
    matches_of_chart hg i hi' ha' b0 reg,?_⟩
  intro p hv hl hx
  have hs' : p.1 ∈ tsupport w := by
    by_contra hn'
    have z := image_eq_zero_of_notMem_tsupport hn'
    exact one_ne_zero (hx.symm.trans z)
  have hb : b p = g p := by
    dsimp only [b,I]
    rw [ite_eq_left hs',hx]
    exact (ends _ (small p hv hl hs')).2
  rw [hb]
  dsimp only [g,coord]
  group

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {T : Type*} [TopologicalSpace T] {t₀ : T}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {P : T → Presentation D H}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

namespace Family

variable {F : Family P t₀}

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem PartialOver.mono {K K' : Set S} (h : F.PartialOver K) (hs : K' ⊆ K) :
    F.PartialOver K' := by
  obtain ⟨W,N,h,hw,hk,hn,ht,hm⟩ := h
  exact ⟨W,N,h,hw,hs.trans hk,hn,ht,hm⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem partial_empty (F : Family P t₀) : F.PartialOver ∅ :=
  ⟨∅,univ,fun _ => 1,isOpen_empty,subset_rfl,isOpen_univ,mem_univ _,
    fun _ hx => hx.elim,fun _ hx => hx.elim⟩

variable [T2Space S]

theorem PartialOver.add_chart (hg : ComplexSemisimple H e) {K V : Set S} {L : Set T}
    (hk : IsCompact K) (hp : F.PartialOver K) (i : S) (hi : closure V ×ˢ L ⊆ F.U i)
    (hv : IsOpen V) (hV : IsCompact (closure V)) (ho : IsOpen L) (ht : t₀ ∈ L) :
    F.PartialOver (K ∪ V) := by
  obtain ⟨W,N,h,hw,hk',hn,ht',hh⟩ := hp
  obtain ⟨w,hs,hb,h1,hsupp⟩ := smooth_cutoff D hk hw hk'
  let W' := interior {x | w x = 1}
  have hw' : W' ⊆ W := by
    intro x hx
    have he : w x = 1 := interior_subset hx
    apply hsupp
    by_contra h0
    exact one_ne_zero (he.symm.trans (image_eq_zero_of_notMem_tsupport h0))
  have hwk : K ⊆ W' := fun x hx => mem_interior_iff_mem_nhds.2 (h1 x hx)
  have hm : F.Matches W' N h :=
    ⟨fun x hx => hh.1 x (hw' hx),fun p hx => hh.2 p (hw' hx)⟩
  have hsub : closure V ×ˢ (L ∩ N) ⊆ F.U i := fun _ h => hi ⟨h.1,h.2.1⟩
  obtain ⟨R,k,hR,hr,hr',hm',he⟩ := hh.cut hg i hsub hV (ho.inter hn)
    ⟨ht,ht'⟩ inter_subset_right hs hb hsupp
  obtain ⟨f,hf⟩ := hm.glue hm' isOpen_interior hv hR (hr'.trans inter_subset_right)
    (fun p hx hy ht => he p hy ht (interior_subset hx))
  exact ⟨W' ∪ V,R,f,isOpen_interior.union hv,union_subset_union hwk subset_rfl,hR,hr,hf⟩

variable [CompactSpace S]

/-- An induction on compact sets that keeps a compact buffer at each
stage, so a smooth cutoff can preserve the entire previous matching. -/
theorem global_match (F : Family P t₀) (hg : ComplexSemisimple H e) :
    F.PartialOver univ := by
  let canExtend := fun A : Set S => ∀ K : Set S, IsCompact K → F.PartialOver K →
    ∃ K' : Set S, IsCompact K' ∧ K ∪ A ⊆ K' ∧ F.PartialOver K'
  have all : canExtend univ := by
    apply (isCompact_univ (X := S)).induction_on (p := canExtend)
    · intro K hk hp
      exact ⟨K,hk,union_subset subset_rfl (empty_subset _),hp⟩
    · intro A B hab h K hk hp
      obtain ⟨K',hk',hs,hp'⟩ := h K hk hp
      exact ⟨K',hk',(union_subset_union subset_rfl hab).trans hs,hp'⟩
    · intro A B ha hb K hk hp
      obtain ⟨K₁,hk₁,hs₁,hp₁⟩ := ha K hk hp
      obtain ⟨K₂,hk₂,hs₂,hp₂⟩ := hb K₁ hk₁ hp₁
      refine ⟨K₂,hk₂,?_,hp₂⟩
      rw [← union_assoc]
      exact (union_subset_union hs₁ subset_rfl).trans hs₂
    · intro i _
      obtain ⟨U,L,hu,hl,hi,ht,hs⟩ := generalized_tube_lemma
        (isCompact_singleton (x := i)) (isCompact_singleton (x := t₀))
        (F.op i) (by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          change x = i at hx
          change t = t₀ at ht
          subst x t
          exact F.mem i)
      obtain ⟨V,hv,hvi,hv',hV⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton hu hi
      obtain ⟨V',ho,hv'i,hs',hc⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton hv hvi
      refine ⟨V',mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hv'i (mem_singleton _))),?_⟩
      intro K hk hp
      have hsub : closure V ×ˢ L ⊆ F.U i := fun _ h => hs ⟨hv' h.1,h.2⟩
      have hh := PartialOver.add_chart hg hk hp i hsub hv hV hl (ht (mem_singleton _))
      exact ⟨K ∪ closure V',hk.union hc,union_subset_union subset_rfl subset_closure,
        hh.mono (union_subset_union subset_rfl hs')⟩
  obtain ⟨K,_,hs,hp⟩ := all ∅ isCompact_empty F.partial_empty
  exact hp.mono (subset_union_right.trans hs)

/-- The proof produces a smoothly invertible change of gauge on each
nearby slice, starting at the identity on the distinguished slice. -/
theorem locally_constant (F : Family P t₀) (hg : ComplexSemisimple H e) :
    ∀ᶠ t in 𝓝 t₀, Presentation.typeOf hg (P t) = Presentation.typeOf hg (P t₀) := by
  obtain ⟨W,N,h,_,hw,hn,ht,hm⟩ := F.global_match hg
  filter_upwards [hn.mem_nhds ht] with t htn
  symm
  apply (Presentation.typeOf_eq_iff hg).mpr
  exact ⟨fun x => h (x,t),fun x => (hm.2 (x,t) (hw (mem_univ _)) htn).1⟩

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
