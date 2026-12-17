import ComplexFiberBundle.Geometry.HodgeVariation.SectionsWithCutoffs

noncomputable section
open Filter Topology Set Metric
open scoped BigOperators
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [MetricSpace X] 
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  


variable {ι : Type*} [Finite ι] {A : AddSubgroup (X → ℂ)} {L : A →+ W}

/-- Shrink to disjoint open neighborhoods inside the prescribed charts. -/
theorem separate_supports {C : ι → Set X} (hc : ∀ i, IsClosed (C i))
    (hp : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ C i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  classical
  have h (i j : ι) : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ C i ⊆ U ∧ C j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hne => (hne hij).elim⟩
    obtain ⟨U,V,hU,hV,hi,hj,hd⟩ := normal_separation (hc i) (hc j) (hp hij)
    exact ⟨U,V,hU,hV,hi,hj,fun _ => hd⟩
  choose U V hU hV hi hj hd using h
  refine ⟨fun i => ⋂ j, U i j ∩ V j i,?_,?_⟩
  · intro i
    exact ⟨isOpen_iInter_of_finite fun j => (hU i j).inter (hV j i),
      subset_iInter fun j => subset_inter (hi i j) (hj j i)⟩
  · intro i j hij
    exact (hd i j hij).mono (iInter_subset_of_subset j inter_subset_left)
      (iInter_subset_of_subset i inter_subset_right)

variable [CompactSpace X] [FiniteDimensional ℂ W]

/-- Choose a basis of the finite dimensional space of classes, represented
by sections carried on disjoint open sets subordinate to any chart cover. -/
theorem localized_basis (hb : HasCutoffs A) (hs : Function.Surjective L)
    (he : LocallyExact L) {κ : Type*} (U : κ → Set X) (ho : ∀ i, IsOpen (U i))
    (hu : univ ⊆ ⋃ i, U i) :
    let I := Fin (Module.finrank ℂ W)
    ∃ (B : Module.Basis I ℂ W) (a : I → A) (V : I → Set X) (j : I → κ),
      (∀ i, L (a i) = B i ∧ supp (a i) ⊆ V i ∧ IsOpen (V i) ∧ V i ⊆ U (j i)) ∧
      Pairwise fun i k => Disjoint (V i) (V k) := by
  classical
  obtain ⟨δ,hδ,hr⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hu
  have hl := localize_sections hb L
  have hc (a : A) : IsClosed (supp a) := isClosed_tsupport _
  obtain ⟨v,hv,hp⟩ := disjoint_independent hl (avoid_points hs he) hc _ le_rfl
  obtain ⟨a,ha,hav,hax⟩ := shrink_supports hl hv hδ
  choose x hx using hax
  choose j hj using fun i => hr (x i) (mem_univ _)
  obtain ⟨V,hV,hd⟩ := separate_supports (fun i => hc (a i))
    (fun i k h => (hp h).mono (hav i) (hav k))
  have ht := ha.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  let B := Module.Basis.mk ha ht.ge
  refine ⟨B,a,fun i => V i ∩ U (j i),j,?_,?_⟩
  · intro i
    refine ⟨?_,subset_inter (hV i).2 ((hx i).trans (hj i)),
      (hV i).1.inter (ho _),inter_subset_right⟩
    simp [B,Module.Basis.mk_apply]
  · intro i k h
    exact (hd h).mono inter_subset_left inter_subset_left

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
