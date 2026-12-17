import ComplexFiberBundle.Geometry.HodgeVariation.DisjointIndependent

noncomputable section
open Filter Topology Set Metric
open scoped BigOperators
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [MetricSpace X] 
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  


variable {A : AddSubgroup (X → ℂ)} {L : A →+ W}

def supp (a : A) := tsupport a.val

/-- The class of sections is closed under multiplication by local cutoffs
equal to one on a neighborhood of the specified point. -/
def HasCutoffs (A : AddSubgroup (X → ℂ)) : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ f : X → ℂ,
    f =ᶠ[𝓝 x] (fun _ => 1) ∧ tsupport f ⊆ U ∧ ∀ a : A, f * a.val ∈ A

/-- For each germ one can cut off a local primitive and differentiate,
giving a section with zero class and the same germ. -/
def LocallyExact (L : A →+ W) : Prop :=
  ∀ (a : A) (x : X) (U : Set X), U ∈ 𝓝 x →
    ∃ b : A, L b = 0 ∧ supp b ⊆ U ∧ b.val =ᶠ[𝓝 x] a.val

private theorem diff_outside {a b : A} {x : X} (h : b.val =ᶠ[𝓝 x] a.val) :
    x ∉ supp (a-b) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h] with y hy
  exact sub_eq_zero.mpr hy.symm

private theorem supp_diff {a b : A} : supp (a-b) ⊆ supp a ∪ supp b := by
  intro x hx
  by_contra hh
  have h : x ∉ supp a ∧ x ∉ supp b := not_or.mp hh
  exact diff_outside ((notMem_tsupport_iff_eventuallyEq.mp h.2).trans
    (notMem_tsupport_iff_eventuallyEq.mp h.1).symm) hx

theorem avoid_points (hs : Function.Surjective L) (he : LocallyExact L) :
    CanAvoid L supp := by
  intro F hF
  suffices ∀ w : W, ∃ a : A, L a = w ∧ Disjoint (supp a) F by
    exact top_unique (fun w _ => Submodule.subset_span (this w))
  induction F,hF using Set.Finite.induction_on with
  | empty =>
    intro w
    obtain ⟨a,ha⟩ := hs w
    exact ⟨a,ha,by simp⟩
  | @insert x F hx hF ih =>
    intro w
    obtain ⟨a,ha,h⟩ := ih w
    obtain ⟨b,hb,hk,heq⟩ := he a x Fᶜ (hF.isClosed.isOpen_compl.mem_nhds hx)
    refine ⟨a-b,by rw [map_sub,ha,hb,sub_zero],disjoint_left.mpr ?_⟩
    intro y hy hy'
    rcases hy' with rfl | hy'
    · exact diff_outside heq hy
    · rcases supp_diff hy with h₁|h₂
      · exact disjoint_left.mp h h₁ hy'
      · exact hk h₂ hy'

private theorem split_local (r : ℝ) (hr : 0 < r) (hb : HasCutoffs A) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ a : A, ∃ b : A,
      supp b ⊆ supp a ∧ supp b ⊆ ball x r ∧ supp (a-b) ⊆ supp a \ U := by
  obtain ⟨f,hf,hf',hm⟩ := hb x (ball x r) (ball_mem_nhds x hr)
  refine ⟨interior {y | f y = 1},isOpen_interior,mem_interior_iff_mem_nhds.mpr hf,?_⟩
  intro a
  let b : A := ⟨f * a.val,hm a⟩
  have hs : supp b ⊆ supp a ∩ tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
    intro y hy
    have h : f y * a.val y ≠ 0 := hy
    exact ⟨subset_closure (right_ne_zero_of_mul h),subset_closure (left_ne_zero_of_mul h)⟩
  refine ⟨b,fun y hy => (hs hy).1,fun y hy => hf' (hs hy).2,?_⟩
  intro y hy
  refine ⟨(supp_diff hy).elim id (fun h => (hs h).1),fun h => ?_⟩
  apply diff_outside _ hy
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with z hz
  exact (congrArg (· * a.val z) (show f z = 1 from hz)).trans (one_mul _)

theorem localize_sections [CompactSpace X] (hb : HasCutoffs A) (L : A →+ W) :
    CanLocalize L supp := by
  classical
  intro a r hr
  choose U ho hx he using split_local r hr hb
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let V := Submodule.span ℂ {w | ∃ b : A, L b = w ∧ supp b ⊆ supp a ∧
    ∃ x, supp b ⊆ ball x r}
  suffices ∀ (s : Finset X) (v : A), supp v ⊆ supp a →
      (∀ y ∈ supp v, ∃ x ∈ s, y ∈ U x) → L v ∈ V by
    refine this S a Subset.rfl ?_
    intro y _
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
    exact ⟨x,hx,hy⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    have he : v = 0 := by
      ext y
      change v.val y = 0
      by_contra hy
      obtain ⟨x,hx,_⟩ := hv y (subset_closure hy)
      exact Finset.notMem_empty x hx
    rw [he,map_zero]
    exact V.zero_mem
  | @insert x s _ ih =>
    intro v hv hv'
    obtain ⟨b,hb',hc,hd⟩ := he x v
    have h₁ : L b ∈ V := Submodule.subset_span ⟨b,rfl,hb'.trans hv,x,hc⟩
    have h₂ : L (v-b) ∈ V := by
      apply ih _ (fun _ h => hv (hd h).1)
      intro y hy
      obtain ⟨z,hz,hz'⟩ := hv' y (hd hy).1
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ((hd hy).2 hz').elim
      · exact ⟨z,hz,hz'⟩
    simpa [map_sub] using V.add_mem h₂ h₁

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
