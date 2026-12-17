import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Contractible

/-! Existence of a lift of a map from a compact Hausdorff space is invariant
under homotopy. We move the parameter over one trivialization at a time.
No flat structure or linear structure on the fiber is used. -/

noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

variable {ι S G X : Type} [TopologicalSpace S] [TopologicalSpace G]
    [TopologicalSpace X] (Z : FiberBundleCore ι S G)

def AdmitsLift (f : X → S) : Prop :=
  ∃ l : C(X,Z.TotalSpace), ∀ x, Z.proj (l x) = f x

/-- A change of the base map supported inside a chart can be made keeping
the fiber coordinate fixed there and the original lift elsewhere. -/
private theorem liftOnChart {f g : X → S} (hg : Continuous g)
    (i : ι) {V K : Set X} (ho : IsOpen V) (hc : IsClosed K) (hKV : K ⊆ V)
    (hfV : ∀ x ∈ V, f x ∈ Z.baseSet i) (hgV : ∀ x ∈ V, g x ∈ Z.baseSet i)
    (he : ∀ x, x ∉ K → f x = g x)
    (hl : AdmitsLift Z f) : AdmitsLift Z g := by
  classical
  obtain ⟨l,h⟩ := hl
  let T := Z.localTriv i
  let d := fun x => if x ∈ V then T.lift (l x) (g x) else l x
  have hs (x : X) (hx : x ∈ V) : Z.proj (l x) ∈ T.baseSet := by
    rw [h x]
    exact hfV x hx
  have hd (x : X) (hx : x ∉ K) : l x = d x := by
    unfold d
    split
    · rename_i hv
      rw [← he x hx, ← h x, T.lift_self (hs x hv)]
    · rfl
  have cont : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ V
    · have ha : ContinuousAt (fun y => T (l y)) x :=
        (T.toOpenPartialHomeomorph.continuousAt (T.mem_source.mpr (hs x hx))).comp
          l.continuous.continuousAt
      have hb : ContinuousAt (fun y => T.lift (l y) (g y)) x :=
        (T.toOpenPartialHomeomorph.continuousAt_symm
          (T.mem_target.mpr (show g x ∈ T.baseSet from hgV x hx))).comp
            (hg.continuousAt.prodMk ha.snd)
      apply hb.congr
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (ite_eq_left hy).symm
    · apply l.continuous.continuousAt.congr
      filter_upwards [hc.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun hk => hx (hKV hk))] with y hy
      exact hd y hy
  refine ⟨⟨d,cont⟩,fun x => ?_⟩
  change Z.proj (d x) = g x
  unfold d
  split
  · rename_i hx
    exact T.proj_lift (hgV x hx)
  · rename_i hx
    exact (h x).trans (he x fun hk => hx (hKV hk))

/-- Near a fixed time, every interpolation from that time to a nearby
one sends a neighborhood of the given point into a single chart. -/
private theorem sliceChart (H : C(I × X,S)) (t : I) (x : X) :
    ∃ (i : ι) (V : Set X), IsOpen V ∧ x ∈ V ∧
      ∀ᶠ u in 𝓝 t, ∀ y ∈ V, ∀ r : I, H (Icc.convexComb t u r, y) ∈ Z.baseSet i := by
  let i := Z.indexAt (H (t,x))
  let d := fun p : I × I × X => H (Icc.convexComb t p.2.1 p.1, p.2.2)
  have hd : Continuous d := H.continuous.comp <|
    (Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_fst))).prodMk
        continuous_snd.snd
  have h : (univ : Set I) ×ˢ ({(t,x)} : Set (I × X)) ⊆ d ⁻¹' Z.baseSet i := by
    rintro ⟨r,p⟩ ⟨_,hp⟩
    change p = (t,x) at hp
    subst p
    change H (Icc.convexComb t t r, x) ∈ Z.baseSet i
    rw [Icc.convexComb_eq]
    exact Z.mem_baseSet_at _
  obtain ⟨U,W,_,hW,hU,ht,hw⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
      ((Z.isOpen_baseSet i).preimage hd) h
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds (ht (mem_singleton (t,x))))
  refine ⟨i,interior B,isOpen_interior,mem_interior_iff_mem_nhds.mpr hB,?_⟩
  filter_upwards [hA] with u hu
  intro y hy r
  exact hw (a := (r,u,y)) ⟨hU (mem_univ _),hAB ⟨hu,interior_subset hy⟩⟩

variable [CompactSpace X] [T2Space X]

private theorem bump (x : X) {V : Set X} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ (b : X → I) (K : Set X), Continuous b ∧ IsClosed K ∧ K ⊆ V ∧
      (∀ᶠ y in 𝓝 x, b y = 1) ∧ (∀ y, y ∉ K → b y = 0) := by
  obtain ⟨U,hU,hxU,hUV,hK⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hV (singleton_subset_iff.mpr hx)
  obtain ⟨f,hf,_,hs,hi⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hUV
  refine ⟨fun y => ⟨f y,hi y⟩,tsupport f,f.continuous.subtype_mk _,isClosed_tsupport _,
    hs,?_,?_⟩
  · filter_upwards [hU.mem_nhds (hxU (mem_singleton _))] with y hy
    exact Subtype.ext (hf (subset_closure hy))
  · intro y hy
    apply Subtype.ext
    change f y = 0
    exact by_contra fun hn => hy (subset_tsupport f hn)

/-- Advance a continuous time function by taking its maximum with a
cutoff. Compact induction combines these operations until it reaches
the constant function one. -/
private theorem locally_lift_iff (H : C(I × X,S)) (t : I) :
    ∀ᶠ u in 𝓝 t, AdmitsLift Z (fun x => H (t,x)) ↔ AdmitsLift Z (fun x => H (u,x)) := by
  let B := fun (u : I) (a : X → I) (x : X) => H (Icc.convexComb t u (a x),x)
  have hB (u : I) (a : X → I) (ha : Continuous a) : Continuous (B u a) :=
    H.continuous.comp (((Icc.continuous_convexComb t u).comp ha).prodMk continuous_id)
  let P := fun V : Set X => ∃ b : X → I, Continuous b ∧ (∀ x ∈ V, b x = 1) ∧
    ∀ᶠ u in 𝓝 t, ∀ a : X → I, Continuous a →
      (AdmitsLift Z (B u a) ↔ AdmitsLift Z (B u (fun x => max (a x) (b x))))
  have hP : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨fun _ => 0,continuous_const,fun _ h => h.elim,Eventually.of_forall ?_⟩
      intro u a _
      have he : (fun x => max (a x) (0:I)) = a :=
        funext fun x => max_eq_left (show (0:I) ≤ a x from (a x).property.1)
      rw [he]
    · rintro U V hUV ⟨b,hb,hb₁,he⟩
      exact ⟨b,hb,fun x hx => hb₁ x (hUV hx),he⟩
    · rintro U V ⟨b,hb,hb₁,eb⟩ ⟨c,hc,hc₁,ec⟩
      refine ⟨fun x => max (b x) (c x),hb.max hc,?_,?_⟩
      · intro x hx
        change max (b x) (c x) = 1
        rcases hx with hx|hx
        · rw [hb₁ x hx,max_eq_left (show c x ≤ (1:I) from (c x).property.2)]
        · rw [hc₁ x hx,max_eq_right (show b x ≤ (1:I) from (b x).property.2)]
      · filter_upwards [eb,ec] with u hu hv
        intro a ha
        simpa only [max_assoc] using (hu a ha).trans (hv _ (ha.max hb))
    · intro x _
      obtain ⟨i,V,hV,hx,hchart⟩ := sliceChart Z H t x
      obtain ⟨b,K,hb,hK,hKV,hb₁,hb₀⟩ := bump x hV hx
      refine ⟨{y | b y = 1},mem_nhdsWithin_of_mem_nhds hb₁,b,hb,fun _ h => h,?_⟩
      filter_upwards [hchart] with u hu
      intro a ha
      let c := fun y => max (a y) (b y)
      have h₁ (y : X) (hy : y ∈ V) : B u a y ∈ Z.baseSet i := hu y hy _
      have h₂ (y : X) (hy : y ∈ V) : B u c y ∈ Z.baseSet i := hu y hy _
      have he (y : X) (hy : y ∉ K) : B u a y = B u c y := by
        unfold B c
        rw [hb₀ y hy,max_eq_left (show (0:I) ≤ a y from (a y).property.1)]
      exact ⟨liftOnChart Z (hB u c (ha.max hb)) i hV hK hKV h₁ h₂ he,
        liftOnChart Z (hB u a ha) i hV hK hKV h₂ h₁ (fun y hy => (he y hy).symm)⟩
  obtain ⟨b,_,hb,he⟩ := hP
  filter_upwards [he] with u hu
  have hb' (x : X) : b x = 1 := hb x (mem_univ _)
  simpa only [B,hb',max_eq_right (show (0:I) ≤ 1 from zero_le_one),
    Icc.convexComb_zero,Icc.convexComb_one] using hu (fun _ => 0) continuous_const

/-- Invariance of existence, without a choice of a lifting function. -/
theorem admitsLift_homotopic {f g : C(X,S)} (h : ContinuousMap.Homotopic f g) :
    AdmitsLift Z f ↔ AdmitsLift Z g := by
  obtain ⟨H⟩ := h
  let A := fun t : I => AdmitsLift Z (fun x => H (t,x))
  have he (t : I) : ∀ᶠ u in 𝓝 t, A t ↔ A u := locally_lift_iff Z H.toContinuousMap t
  let R := {t | A t}
  have hc : IsClopen R := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr ?_
      intro t ht
      filter_upwards [he t] with u hu
      exact fun ha => ht (hu.mpr ha)
    · refine isOpen_iff_mem_nhds.mpr ?_
      intro t ht
      filter_upwards [he t] with u hu
      exact hu.mp ht
  have eq (a b : I) (ha : A a) : A b := by
    change b ∈ R
    rw [hc.eq_univ ⟨a,ha⟩]
    exact mem_univ _
  have h₀ : (fun x => H (0,x)) = ⇑f := funext H.map_zero_left
  have h₁ : (fun x => H (1,x)) = ⇑g := funext H.map_one_left
  rw [← h₀,← h₁]
  exact ⟨eq 0 1,eq 1 0⟩

/-- A map from a compact contractible Hausdorff space lifts to any
bundle with nonempty fiber. -/
theorem compact_contractible_lift [ContractibleSpace X] [Nonempty G] (F : C(X,S)) :
    ∃ l : C(X,Z.TotalSpace), ∀ x, Z.proj (l x) = F x := by
  obtain ⟨s,hs⟩ := (id_nullhomotopic X).comp_right F
  apply (admitsLift_homotopic Z hs).mpr
  exact ⟨ContinuousMap.const X ⟨s,Classical.arbitrary G⟩,fun _ => rfl⟩

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
