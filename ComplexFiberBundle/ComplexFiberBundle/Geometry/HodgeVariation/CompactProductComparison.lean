import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
namespace ProductComparison

variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]

theorem uniform {P : A × X → Prop} {a : A}
    (h : ∀ x, ∀ᶠ q in 𝓝 (a,x), P q) : ∀ᶠ b in 𝓝 a, ∀ x, P (b,x) := by
  have hs : ({a} : Set A) ×ˢ (univ : Set X) ⊆ interior {q | P q} := by
    rintro ⟨b,z⟩ ⟨hb,_⟩
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h z)
  obtain ⟨U,V,hU,_,h₀,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [hU.mem_nhds (h₀ rfl)] with b hb
  exact fun x => interior_subset (hUV (show (b,x) ∈ U ×ˢ V from ⟨hb,hV (mem_univ x)⟩))

variable [CompactSpace Y]

/-- A pair of local inverse germs along compact central fibers gives a
single family of homeomorphisms on a neighborhood in the source base.
The inverse is only required to be continuous on the pullback. -/
theorem nearby {a : A} {t : A → B} (ht : ∀ᶠ u in 𝓝 a, ContinuousAt t u)
    (f : X ≃ₜ Y) (H : A × X → B × Y) (G : A × B × Y → A × X)
    (h₀ : ∀ x, H (a,x) = (t a,f x))
    (hH : ∀ x, ∀ᶠ z in 𝓝 (a,x),
      ContinuousAt H z ∧ (H z).1 = t z.1 ∧ G (z.1,H z) = z)
    (hG : ∀ y, ∀ᶠ q in 𝓝 (a,t a,y), q.2.1 = t q.1 →
        ContinuousWithinAt G {r | r.2.1 = t r.1} q ∧
          (G q).1 = q.1 ∧ H (G q) = q.2) :
    ∃ e : A → X ≃ₜ Y, e a = f ∧
      (∀ x, ContinuousAt (fun z : A × X => e z.1 z.2) (a,x)) ∧
      (∀ y, ContinuousAt (fun z : A × Y => (e z.1).symm z.2) (a,y)) ∧
      ∀ᶠ u in 𝓝 a, (∀ x, H (u,x) = (t u,e u x)) ∧
        (∀ y, G (u,t u,y) = (u,(e u).symm y)) := by
  let Q := fun z : A × Y => (z.1,t z.1,z.2)
  have hq (z : A × Y) (hz : ContinuousAt t z.1) : ContinuousAt Q z :=
    continuousAt_fst.prodMk ((hz.comp continuousAt_fst).prodMk continuousAt_snd)
  have hg : ∀ y, ∀ᶠ z in 𝓝 (a,y), ContinuousAt (G ∘ Q) z ∧
      (G (Q z)).1 = z.1 ∧ H (G (Q z)) = (t z.1,z.2) := by
    intro y
    filter_upwards [(hq (a,y) ht.self_of_nhds).eventually (hG y),
      (continuousAt_fst (p := (a,y))).eventually ht] with z hz hc
    obtain ⟨hg,hl,hr⟩ := hz rfl
    have hn : Tendsto Q (𝓝 z) (𝓝[{r | r.2.1 = t r.1}] (Q z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq z hc,Eventually.of_forall fun _ => rfl⟩
    exact ⟨hg.tendsto.comp hn,hl,hr⟩
  let P := fun u => (∀ x, ContinuousAt H (u,x) ∧ (H (u,x)).1 = t u ∧ G (u,H (u,x)) = (u,x)) ∧
    (∀ y, ContinuousAt (G ∘ Q) (u,y) ∧
      (G (Q (u,y))).1 = u ∧ H (G (Q (u,y))) = (t u,y))
  have hp : ∀ᶠ u in 𝓝 a, P u := (uniform hH).and (uniform hg)
  let atPoint (u : A) (h : P u) : X ≃ₜ Y := {
    toFun := fun x => (H (u,x)).2
    invFun := fun y => (G (Q (u,y))).2
    left_inv := by
      intro x
      have he : Q (u,(H (u,x)).2) = (u,H (u,x)) :=
        Prod.ext rfl (Prod.ext (h.1 x).2.1.symm rfl)
      change (G (Q (u,(H (u,x)).2))).2 = x
      rw [he,(h.1 x).2.2]
    right_inv := by
      intro y
      have he : (u,(G (Q (u,y))).2) = G (Q (u,y)) := Prod.ext (h.2 y).2.1.symm rfl
      change (H (u,(G (Q (u,y))).2)).2 = y
      rw [he,(h.2 y).2.2]
    continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
      (((h.1 x).1).comp (f := fun y => (u,y)) (continuousAt_const.prodMk continuousAt_id)).snd
    continuous_invFun := continuous_iff_continuousAt.mpr fun y =>
      (((h.2 y).1).comp (f := fun x => (u,x)) (continuousAt_const.prodMk continuousAt_id)).snd }
  let e := fun u => if h : P u then atPoint u h else f
  have hm : ∀ᶠ u in 𝓝 a, (∀ x, H (u,x) = (t u,e u x)) ∧
        (∀ y, G (u,t u,y) = (u,(e u).symm y)) := by
    filter_upwards [hp] with u hu
    simp only [e,dite_eq_left hu]
    exact ⟨fun x => Prod.ext (hu.1 x).2.1 rfl,fun y => Prod.ext (hu.2 y).2.1 rfl⟩
  refine ⟨e,Homeomorph.ext fun x => congrArg Prod.snd
    ((hm.self_of_nhds.1 x).symm.trans (h₀ x)),?_,?_,hm⟩
  · intro x
    apply (hH x).self_of_nhds.1.snd.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (a,x))).eventually hm] with z hz
    exact congrArg Prod.snd (hz.1 z.2).symm
  · intro y
    apply (hg y).self_of_nhds.1.snd.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (a,y))).eventually hm] with z hz
    exact congrArg Prod.snd (hz.2 z.2).symm

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
