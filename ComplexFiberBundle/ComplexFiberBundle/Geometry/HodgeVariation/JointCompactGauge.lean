import ComplexFiberBundle.Geometry.HodgeVariation.JointGaugeExtension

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
    {L₀ : Type*} [NormedAddCommGroup L₀] [NormedSpace ℝ L₀]

namespace Family

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
variable {β : T → L₀}

variable {F : Family P t₀}

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem JointOver.mono {K K' : Set S} (h : F.JointOver β K) (hs : K' ⊆ K) :
    F.JointOver β K' := by
  obtain ⟨W,N,h,hw,hk,hn,ht,hm⟩ := h
  exact ⟨W,N,h,hw,hs.trans hk,hn,ht,hm⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem joint_empty (F : Family P t₀) : F.JointOver β ∅ :=
  ⟨∅,univ,fun _ => 1,isOpen_empty,subset_rfl,isOpen_univ,mem_univ _,
    fun _ hx => hx.elim,fun _ hx => hx.elim⟩

variable [T2Space S]

theorem JointOver.add_chart (hg : ComplexSemisimple H e) (hj : F.JointChanges β) {K V : Set S} {L : Set T}
    (hk : IsCompact K) (hp : F.JointOver β K) (i : S) (hi : closure V ×ˢ L ⊆ F.U i)
    (hv : IsOpen V) (hV : IsCompact (closure V)) (ho : IsOpen L) (ht : t₀ ∈ L) :
    F.JointOver β (K ∪ V) := by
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
  have hm : F.JointMatch β W' N h :=
    ⟨fun x hx => hh.1 x (hw' hx),fun p hx => hh.2 p (hw' hx)⟩
  have hsub : closure V ×ˢ (L ∩ N) ⊆ F.U i := fun _ h => hi ⟨h.1,h.2.1⟩
  obtain ⟨R,k,hR,hr,hr',hm',he⟩ := hh.cut hg hj i hsub hV (ho.inter hn)
    ⟨ht,ht'⟩ inter_subset_right hs hb hsupp
  obtain ⟨f,hf⟩ := hm.glue hm' isOpen_interior hv hR (hr'.trans inter_subset_right)
    (fun p hx hy ht => he p hy ht (interior_subset hx))
  exact ⟨W' ∪ V,R,f,isOpen_interior.union hv,union_subset_union hwk subset_rfl,hR,hr,hf⟩

variable [CompactSpace S]

/-- An induction on compact sets that keeps a compact buffer at each
stage, so a smooth cutoff can preserve the entire previous matching. -/
theorem joint_global (F : Family P t₀) (hg : ComplexSemisimple H e)
    (hj : F.JointChanges β) :
    F.JointOver β univ := by
  let canExtend := fun A : Set S => ∀ K : Set S, IsCompact K → F.JointOver β K →
    ∃ K' : Set S, IsCompact K' ∧ K ∪ A ⊆ K' ∧ F.JointOver β K'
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
      have hh := JointOver.add_chart hg hj hk hp i hsub hv hV hl (ht (mem_singleton _))
      exact ⟨K ∪ closure V',hk.union hc,union_subset_union subset_rfl subset_closure,
        hh.mono (union_subset_union subset_rfl hs')⟩
  obtain ⟨K,_,hs,hp⟩ := all ∅ isCompact_empty F.joint_empty
  exact hp.mono (subset_union_right.trans hs)



omit [T2Space S] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
/-- Simultaneous chart coverage, with the same index valid on the
distinguished slice and on the nearby slice. -/
theorem common_cover (F : Family P t₀) :
    ∃ R : Set T, IsOpen R ∧ t₀ ∈ R ∧
      ∀ (x : S) (t : T), t ∈ R → ∃ i, (x,t) ∈ F.U i ∧ (x,t₀) ∈ F.U i := by
  let U := ⋃ i, F.U i ∩ (fun p : S × T => (p.1,t₀)) ⁻¹' F.U i
  have op : IsOpen U := isOpen_iUnion fun i =>
    (F.op i).inter ((F.op i).preimage (by fun_prop))
  have hs : (univ : Set S) ×ˢ ({t₀} : Set T) ⊆ U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = t₀ at ht
    subst t
    exact mem_iUnion.mpr ⟨x,F.mem x,F.mem x⟩
  obtain ⟨_,R,_,hr,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton op hs
  refine ⟨R,hr,h₂ (mem_singleton _),fun x t ht => ?_⟩
  exact mem_iUnion.mp (h₃ (show (x,t) ∈ _ ×ˢ R from ⟨h₁ (mem_univ x),ht⟩))

/-- A single gauge with slice-wise smooth local coefficients and jointly
smooth local expressions in every pair of matching family frames. -/
theorem gauge_on_product (F : Family P t₀) (hg : ComplexSemisimple H e)
    (hj : F.JointChanges β) :
    ∃ (R : Set T) (h : S × T → G), IsOpen R ∧ t₀ ∈ R ∧
      F.JointMatch β univ R h ∧
      (∀ x t, t ∈ R → ∃ i, (x,t) ∈ F.U i ∧ (x,t₀) ∈ F.U i) ∧
      ∀ t ∈ R, ∀ x, SmoothGroupAt D H
        (fun y => ((P t).frame x y)⁻¹ * h (y,t) * (P t₀).frame x y) x := by
  obtain ⟨W,N,h,_,hw,hn,ht,hm⟩ := F.joint_global hg hj
  obtain ⟨R,hr,ht',hs⟩ := F.common_cover
  refine ⟨N ∩ R,h,hn.inter hr,⟨ht,ht'⟩,?_,fun x t htr => hs x t htr.2,?_⟩
  · exact ⟨fun x hx => hm.1 x (hw hx),fun p hx hp => hm.2 p (hw hx) hp.1⟩
  intro t htr x
  obtain ⟨i,hi,hi'⟩ := hs x t htr.2
  have l := F.smooth i (x,t) hi
  have r := SmoothGroupAt.inv hg (F.smooth i (x,t₀) hi')
  have c := (hm.2 (x,t) (hw (mem_univ _)) htr.1 i hi hi').slice
  apply (SmoothGroupAt.mul hg (SmoothGroupAt.mul hg l c) r).congr
  filter_upwards with y
  dsimp only [coord]
  group

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
