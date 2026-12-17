import ComplexFiberBundle.Geometry.HodgeVariation.CupToCentral

noncomputable section
open Set Function Filter TopologicalSpace Topology
open NonlinearHodge.PaperGeometry.Suspension
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S C Γ ι : Type} [TopologicalSpace S] [TopologicalSpace C]
    [Group Γ] [MulAction Γ C] (P : DeckCover S C Γ)
    {O : ι → Opens S} {f g : ι → S → ℂ} {x y : ι → ι → ℂ}
    {p q : Γ → ℂ} {F G : C → ℂ}
    (hx : HasJumps O f x) (hy : HasJumps O g y)
    (hF : ∀ (a : Γ) z, F (a • z) = F z + p a)
    (hG : ∀ (a : Γ) z, G (a • z) = G z + q a)
    (hf : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, F w - F z = f i (P.p w) - f i (P.p z))
    (hg : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, G w - G z = g i (P.p w) - g i (P.p z))

section Sections
variable [Nonempty C] [LocallyPathConnectedSpace S]
    (onto : Surjective P.p)
    (sc : ∀ i, (O i : Set S).Nonempty → SimplyConnectedSpace (O i))
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))

include onto sc in
/-- Choose sections over the simply connected charts. -/
theorem chart_lifts (i : ι) :
    ∃ σ : S → C, ContinuousOn σ (O i) ∧ ∀ s ∈ O i, P.p (σ s) = s := by
  classical
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  by_cases h : (O i : Set S).Nonempty
  · have := sc i h
    have := (O i).isOpen.locallyPathConnectedSpace
    let s : O i := ⟨h.choose,h.choose_spec⟩
    let j : C(↥(O i),S) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨a,ha⟩ := onto (j s)
    obtain ⟨l,⟨_,hl⟩,_⟩ := P.cover.existsUnique_continuousMap_lifts j s a ha
    let σ : S → C := fun x => if hx : x ∈ O i then l ⟨x,hx⟩ else c
    have hσ (x : S) (hx : x ∈ O i) : σ x = l ⟨x,hx⟩ := dite_eq_left hx
    refine ⟨σ,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
    · rw [show (O i : Set S).domRestrict σ = l by funext x; exact hσ x x.property]
      exact l.continuous
    · intro x hx
      rw [hσ x hx]
      exact congrFun hl ⟨x,hx⟩
  · exact ⟨fun _ => c,continuousOn_const,fun x hx => (h ⟨x,hx⟩).elim⟩

variable {σ : ι → S → C} (hσ : ∀ i, ContinuousOn (σ i) (O i))
    (hπ : ∀ i s, s ∈ O i → P.p (σ i s) = s)

omit [Nonempty C] [LocallyPathConnectedSpace S] in
include hσ hπ conn in
theorem deck_change (i j : ι) :
    ∃ d : Γ, ∀ s, s ∈ O i → s ∈ O j → d • σ i s = σ j s := by
  let U := (O i : Set S) ∩ O j
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨d,hd,_⟩ := P.fiber _ _ ((hπ i x hx.1).trans (hπ j x hx.2).symm)
    have hm : ContinuousOn (fun s => d • σ i s) U :=
      (P.cont d).comp_continuousOn ((hσ i).mono inter_subset_left)
    have he : EqOn (P.p ∘ (fun s => d • σ i s)) (P.p ∘ σ j) U := by
      intro s hs
      exact (P.over_base d _).trans ((hπ i s hs.1).trans (hπ j s hs.2).symm)
    have ht := P.cover.eqOn_of_comp_eqOn (conn i j) hm
      ((hσ j).mono inter_subset_right) he hx hd
    exact ⟨d,fun _ hi hj => ht ⟨hi,hj⟩⟩
  · exact ⟨1,fun s hi hj => (h ⟨s,hi,hj⟩).elim⟩

omit [Nonempty C] [LocallyPathConnectedSpace S] in
include hσ hπ conn hf in
/-- Local primitives differ from the lifted primitive by one constant
on each chart. This accounts for the choice of additive normalizations. -/
theorem chart_constants (i : ι) : ∃ a : ℂ, ∀ s ∈ O i, f i s - F (σ i s) = a := by
  by_cases h : (O i : Set S).Nonempty
  · have hpc : IsPreconnected (O i : Set S) := by simpa using conn i i
    have : PreconnectedSpace (O i) := isPreconnected_iff_preconnectedSpace.mp hpc
    let d := fun s : O i => f i s - F (σ i s)
    have hd : IsLocallyConstant d := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro s
      have ht : Continuous (fun x : O i => σ i x) :=
        continuousOn_iff_continuous_domRestrict.mp (hσ i)
      have ha : P.p (σ i s) ∈ O i := by rw [hπ i _ s.property]; exact s.property
      filter_upwards [ht.continuousAt.eventually (hf i (σ i s) ha)] with x hx
      rw [hπ i x x.property,hπ i s s.property] at hx
      unfold d
      linear_combination -hx
    let s : O i := ⟨h.choose,h.choose_spec⟩
    exact ⟨d s,fun x hx => hd.apply_eq_of_preconnectedSpace ⟨x,hx⟩ s⟩
  · exact ⟨0,fun s hs => (h ⟨s,hs⟩).elim⟩

include onto sc conn hx hy hF hG hf hg in
/-- Normalize the lifted deck changes in the chosen local scalar frames.
The central coordinate of the resulting changes solves the cup equation. -/
theorem cup_of_heisenberg (he : ∃ b : Γ → ℂ, ∀ a c, b (a * c) = b a + b c + p a * q c) :
    CupExact O x y := by
  obtain ⟨b,hb⟩ := he
  choose σ hs hπ using chart_lifts P onto sc
  choose d hd using deck_change P conn hs hπ
  choose A hA using chart_constants P hf conn hs hπ
  choose B hB using chart_constants P hg conn hs hπ
  have add (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
      d i k = d j k * d i j := by
    obtain ⟨a,_,ha⟩ := P.fiber _ _ ((hπ i s hi).trans (hπ k s hk).symm)
    exact (ha _ (hd i k s hi hk)).trans (ha _ (by
      change (d j k * d i j) • σ i s = σ k s
      rw [mul_smul,hd i j s hi hj,hd j k s hj hk])).symm
  have heq (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) :
      x i j = A j + p (d i j) - A i ∧ y i j = B j + q (d i j) - B i := by
    have e := hF (d i j) (σ i s)
    have e' := hG (d i j) (σ i s)
    rw [hd i j s hi hj] at e e'
    rw [←hA j s hj,←hA i s hi,←hB i s hi,←hB j s hj,
      ←hx i j s hi hj,←hy i j s hi hj,e,e']
    constructor <;> ring
  have hmul (a c : Γ) (z : C) :
      p (a*c) = p a + p c ∧ q (a*c) = q a + q c := by
    have hp := hF (a*c) z
    have hq := hG (a*c) z
    rw [mul_smul,hF,hF] at hp
    rw [mul_smul,hG,hG] at hq
    constructor
    · linear_combination -hp
    · linear_combination -hq
  refine ⟨fun i j => b (d i j) + A j * q (d i j) - x i j * B i,?_⟩
  intro i j k s hi hj hk
  obtain ⟨hp,hq⟩ := hmul (d j k) (d i j) (σ i s)
  dsimp only
  rw [(heq i k s hi hk).1,(heq i j s hi hj).1,(heq j k s hj hk).1,
    (heq i j s hi hj).2,add i j k s hi hj hk,hb,hp,hq]
  ring

end Sections

/-- In the left deck convention the product of the first period on the
second overlap with the second period on the first overlap is exactly
the obstruction to the indicated Heisenberg central extension. -/
theorem cupExact_iff_heisenberg [SimplyConnectedSpace C] [LocallyPathConnectedSpace S]
    (onto : Surjective P.p) (cov : ∀ s, ∃ i, s ∈ O i)
    (sc : ∀ i, (O i : Set S).Nonempty → SimplyConnectedSpace (O i))
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))
    (hx : HasJumps O f x) (hy : HasJumps O g y)
    (hF : ∀ (a : Γ) z, F (a • z) = F z + p a)
    (hG : ∀ (a : Γ) z, G (a • z) = G z + q a)
    (hf : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, F w - F z = f i (P.p w) - f i (P.p z))
    (hg : ∀ i z, P.p z ∈ O i → ∀ᶠ w in 𝓝 z, G w - G z = g i (P.p w) - g i (P.p z)) :
    CupExact O x y ↔ ∃ b : Γ → ℂ, ∀ a c, b (a * c) = b a + b c + p a * q c :=
  ⟨heisenberg_of_cup P hx hy hF hG hf hg cov,
    cup_of_heisenberg P hx hy hF hG hf hg onto sc conn⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
