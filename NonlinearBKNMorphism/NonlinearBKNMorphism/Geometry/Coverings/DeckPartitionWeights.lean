import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import NonlinearBKNMorphism.Geometry.Coverings.UniversalDeck
import NonlinearBKNMorphism.Geometry.Coverings.HolomorphicCoverAtlas
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothWeights

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Suspension

namespace NzLean.NonlinearHarmonicMetrics

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/- Auxiliary step for the equivariant initial map associated with Theorem 5.16
of G-harmonic metrics and Higgs bundles, line 1986. The group used below is
literally the group of covering transformations of the given projection. -/

/-- Choose one inverse sheet over each chart target. Its translates give
unique deck labels, locally constant over that target. -/
private theorem deckLabelCover
    {X S : Type u} [TopologicalSpace X] [TopologicalSpace S]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    {p : X → S} (cover : IsCoveringMap p) :
    ∃ (U : X → Set S) (a : X → X → deckGroup p),
      (∀ i, IsOpen (U i)) ∧ (∀ s, ∃ i, s ∈ U i) ∧
      (∀ i x, p x ∈ U i → ∀ᶠ y in 𝓝 x, a i y = a i x) ∧
      (∀ i x, p x ∈ U i → ∀ d : deckGroup p, a i (d • x) = d * a i x) := by
  classical
  let e (i : X) : OpenPartialHomeomorph X S := (cover.isLocalHomeomorph i).choose
  have he (i y : X) : e i y = p y :=
    congrFun (cover.isLocalHomeomorph i).choose_spec.2.symm y
  have hsec (i : X) (s : S) (hs : s ∈ (e i).target) :
      p ((e i).symm s) = s :=
    (he i _).symm.trans ((e i).right_inv hs)
  have ex (i x : X) : ∃ g : deckGroup p,
      p x ∈ (e i).target → g • (e i).symm (p x) = x := by
    by_cases hx : p x ∈ (e i).target
    · obtain ⟨g, hg⟩ := deckGroup_transitive cover ((e i).symm (p x)) x
        (hsec i (p x) hx)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  let a (i x : X) : deckGroup p := (ex i x).choose
  have ha (i x : X) (hx : p x ∈ (e i).target) :
      a i x • (e i).symm (p x) = x := (ex i x).choose_spec hx
  refine ⟨fun i => (e i).target, a, fun i => (e i).open_target, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨i, rfl⟩ := surjective_of_pointedCover cover s
    have hi : i ∈ (e i).source := (cover.isLocalHomeomorph i).choose_spec.1
    refine ⟨i, ?_⟩
    rw [← he i i]
    exact (e i).map_source hi
  · intro i x hx
    let g : deckGroup p := a i x
    have hix : g⁻¹ • x = (e i).symm (p x) := by
      calc
        g⁻¹ • x = g⁻¹ • (g • (e i).symm (p x)) :=
          congrArg (fun z : X => g⁻¹ • z) (ha i x hx).symm
        _ = _ := inv_smul_smul g _
    have hmem : g⁻¹ • x ∈ (e i).source := by
      rw [hix]
      exact (e i).map_target hx
    have hc : Continuous (fun y : X => g⁻¹ • y) := (g⁻¹).property.1
    have hn : ∀ᶠ y in 𝓝 x, g⁻¹ • y ∈ (e i).source :=
      hc.continuousAt ((e i).open_source.mem_nhds hmem)
    filter_upwards [hn] with y hy
    have hpy : e i (g⁻¹ • y) = p y :=
      (he i _).trans (deckGroup_preserves p (g⁻¹) y)
    have hyU : p y ∈ (e i).target := by
      rw [← hpy]
      exact (e i).map_source hy
    have hsy : (e i).symm (p y) = g⁻¹ • y := by
      rw [← hpy]
      exact (e i).left_inv hy
    change a i y = g
    apply deckGroup_free cover ((e i).symm (p y))
    rw [ha i y hyU, hsy, smul_inv_smul]
  · intro i x hx d
    have hy : p (d • x) ∈ (e i).target := by
      rw [deckGroup_preserves p d x]
      exact hx
    have h := ha i (d • x) hy
    rw [deckGroup_preserves p d x] at h
    apply deckGroup_free cover ((e i).symm (p x))
    rw [h, mul_smul, ha i x hx]

/-- Regroup the pulled-back partition according to its sheet labels.
The closed-support condition supplies smooth extension by zero. -/
private theorem combineDeckWeights
    {V S X : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace S] [ChartedSpace V S]
    [TopologicalSpace X] [ChartedSpace V X]
    {p : X → S} (hp : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ p)
    (U : X → Set S) (a : X → X → deckGroup p)
    (hnear : ∀ i x, p x ∈ U i → ∀ᶠ y in 𝓝 x, a i y = a i x)
    (hdeck : ∀ i x, p x ∈ U i → ∀ d : deckGroup p, a i (d • x) = d * a i x)
    (ρ : SmoothPartitionOfUnity X 𝓘(ℝ,V) S Set.univ)
    (hρ : ρ.IsSubordinate U) :
    ∃ w : deckGroup p → X → ℝ,
      (∀ g, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (w g)) ∧
      LocallyFinite (fun g => Function.support (w g)) ∧
      (∀ g x, 0 ≤ w g x) ∧
      (∀ x, HasSum (fun g => w g x) 1) ∧
      ∀ (d g : deckGroup p) (x : X), w (d * g) (d • x) = w g x := by
  classical
  let w (g : deckGroup p) (x : X) : ℝ :=
    ∑ᶠ i, if a i x = g then ρ i (p x) else 0
  have sub (i : X) : closure (Function.support (ρ i)) ⊆ U i := hρ i
  have stable (i x : X) :
      ∀ᶠ y in 𝓝 x, ρ i (p y) ≠ 0 → a i y = a i x := by
    by_cases hx : p x ∈ U i
    · exact (hnear i x hx).mono (fun _ hy _ => hy)
    · have hn : p x ∈ (closure (Function.support (ρ i)))ᶜ :=
        fun h => hx (sub i h)
      have h : ∀ᶠ y in 𝓝 x, p y ∈ (closure (Function.support (ρ i)))ᶜ :=
        hp.continuous.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hn)
      filter_upwards [h] with y hy
      intro hi
      exact (hy (subset_closure (show p y ∈ Function.support (ρ i) from hi))).elim
  -- One finite set and one neighborhood work simultaneously for all labels.
  have localData (x : X) :
      ∃ t : Finset X, ∀ᶠ y in 𝓝 x, ∀ i,
        ρ i (p y) ≠ 0 → i ∈ t ∧ a i y = a i x := by
    obtain ⟨D, hD, hfin⟩ := ρ.locallyFinite (p x)
    let t := hfin.toFinset
    have hd : ∀ᶠ y in 𝓝 x, p y ∈ D := hp.continuous.continuousAt hD
    have hs : ∀ᶠ y in 𝓝 x, ∀ i ∈ (t : Set X),
        ρ i (p y) ≠ 0 → a i y = a i x := by
      apply (eventually_all_finite t.finite_toSet).mpr
      intro i _
      exact stable i x
    refine ⟨t, ?_⟩
    filter_upwards [hd, hs] with y hy h
    intro i hi
    have hit : i ∈ t := by
      change i ∈ hfin.toFinset
      rw [Set.Finite.mem_toFinset]
      have hm : p y ∈ Function.support (ρ i) := hi
      exact ⟨p y, by assumption, by assumption⟩
    exact ⟨hit, h i hit hi⟩
  have sumOn (x y : X) (t : Finset X)
      (hy : ∀ i, ρ i (p y) ≠ 0 → i ∈ t ∧ a i y = a i x)
      (g : deckGroup p) :
      w g y = ∑ i ∈ t, if a i x = g then ρ i (p y) else 0 := by
    calc
      w g y = ∑ i ∈ t, if a i y = g then ρ i (p y) else 0 := by
        unfold w
        apply finsum_eq_sum_of_support_subset
        intro i hi
        change (if a i y = g then ρ i (p y) else 0) ≠ 0 at hi
        have hn : ρ i (p y) ≠ 0 := by
          intro h
          exact hi (by simp [h])
        exact (hy i hn).1
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i (p y) = 0
        · simp [hi]
        · rw [(hy i hi).2]
  have vanish (x y : X) (t : Finset X)
      (hy : ∀ i, ρ i (p y) ≠ 0 → i ∈ t ∧ a i y = a i x)
      (g : deckGroup p) (hg : g ∉ t.image (fun i => a i x)) : w g y = 0 := by
    rw [sumOn x y t hy g]
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun he => hg (Finset.mem_image.mpr ⟨i, hi, he⟩))
  have smoothSum (x : X) (g : deckGroup p) (t : Finset X) :
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞
        (fun y : X => ∑ i ∈ t, if a i x = g then ρ i (p y) else 0) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contMDiff_const
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      by_cases h : a i x = g
      · simp only [if_pos h]
        exact ((ρ i).contMDiff.comp hp).add ih
      · simp only [if_neg h, zero_add]
        exact ih
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x
    obtain ⟨t, ht⟩ := localData x
    have hw : w g =ᶠ[𝓝 x]
        (fun y : X => ∑ i ∈ t, if a i x = g then ρ i (p y) else 0) :=
      ht.mono (fun y hy => sumOn x y t hy g)
    exact (smoothSum x g t x).congr_of_eventuallyEq hw
  · intro x
    obtain ⟨t, ht⟩ := localData x
    let D : Set X := {y | ∀ i, ρ i (p y) ≠ 0 → i ∈ t ∧ a i y = a i x}
    have hD : D ∈ 𝓝 x := ht
    refine ⟨D, hD, (t.image (fun i => a i x)).finite_toSet.subset ?_⟩
    rintro g ⟨y, h₁, h₂⟩
    have hy : y ∈ D := by assumption
    have hg : y ∈ Function.support (w g) := by assumption
    change g ∈ t.image (fun i => a i x)
    by_contra hn
    exact hg (vanish x y t hy g hn)
  · intro g x
    obtain ⟨t, ht⟩ := localData x
    rw [sumOn x x t ht.self_of_nhds g]
    apply Finset.sum_nonneg
    intro i _
    split
    · exact ρ.nonneg i (p x)
    · exact le_rfl
  · intro x
    obtain ⟨t, ht⟩ := localData x
    have hx := ht.self_of_nhds
    let s := t.image (fun i => a i x)
    have hs : ∑ g ∈ s, w g x = 1 := by
      calc
        (∑ g ∈ s, w g x) =
            ∑ g ∈ s, ∑ i ∈ t, if a i x = g then ρ i (p x) else 0 :=
          Finset.sum_congr rfl (fun g _ => sumOn x x t hx g)
        _ = ∑ i ∈ t, ρ i (p x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          have his : a i x ∈ s := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          calc
            _ = (if a i x = a i x then ρ i (p x) else 0) := by
              apply Finset.sum_eq_single (a i x)
              · intro g _ hg
                exact if_neg (Ne.symm hg)
              · intro hn
                exact (hn his).elim
            _ = _ := if_pos rfl
        _ = ∑ᶠ i, ρ i (p x) := by
          symm
          apply finsum_eq_sum_of_support_subset
          intro i hi
          exact (hx i hi).1
        _ = 1 := ρ.sum_eq_one (Set.mem_univ (p x))
    rw [← hs]
    apply hasSum_sum_of_ne_finset_zero
    exact vanish x x t hx
  · intro d g x
    have hterm :
        (fun i : X => if a i (d • x) = d * g then ρ i (p (d • x)) else 0) =
        (fun i : X => if a i x = g then ρ i (p x) else 0) := by
      funext i
      rw [deckGroup_preserves p d x]
      by_cases h0 : ρ i (p x) = 0
      · simp [h0]
      have hu : p x ∈ U i :=
        sub i (subset_closure (show p x ∈ Function.support (ρ i) from h0))
      have hc : (d * a i x = d * g) ↔ a i x = g :=
        ⟨fun h => mul_left_cancel h,
          fun h => congrArg (fun b : deckGroup p => d * b) h⟩
      simp only [hdeck i x hu d, hc]
    exact congrArg (fun f : X → ℝ => ∑ᶠ i, f i) hterm

/-- Smooth probability weights on the universal cover, equivariant for the
left deck action. The connected compact Kähler base in the paper supplies
the base hypotheses below. Smoothness refers to its underlying real atlas
and the project's canonical lifted atlas. `HasSum` gives the sum over the
entire deck group, including when this group is infinite. -/
theorem existsDeckPartitionWeights
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {p : X → S.carrier} (cover : IsCoveringMap p) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ w : deckGroup p → X → ℝ,
      (∀ g, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,ℝ) ∞ (w g)) ∧
      LocallyFinite (fun g => Function.support (w g)) ∧
      (∀ g x, 0 ≤ w g x) ∧
      (∀ x, HasSum (fun g => w g x) 1) ∧
      ∀ (d g : deckGroup p) (x : X), w (d * g) (d • x) = w g x := by
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  letI : IsScalarTower ℝ ℂ S.model :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
  letI : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locPathConnectedSpace S.model S.carrier
  obtain ⟨U, a, hU, hcov, ha, he⟩ := deckLabelCover cover
  obtain ⟨ρ, hρ⟩ := SmoothWeights.exists_subordinate
    (X := S.carrier) (E := S.model) (ι := X)
    { U := fun i => ⟨U i, hU i⟩, covers := hcov }
  -- In the lifted charts the projection has the identity coordinate map.
  have hchart (x y : X) :
      chartAt S.model (p x) (p y) = chartAt S.model x y := by
    let e : OpenPartialHomeomorph X S.carrier := (cover.isLocalHomeomorph x).choose
    have h : p = (e : X → S.carrier) := (cover.isLocalHomeomorph x).choose_spec.2
    change chartAt S.model (p x) (p y) = chartAt S.model (e x) (e y)
    rw [h]
  have hp : ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) ∞ p := by
    intro x
    let c := chartAt S.model x
    have h : (fun z : S.model => chartAt S.model (p x) (p (c.symm z))) =ᶠ[𝓝 (c x)] id := by
      have ht : c.target ∈ 𝓝 (c x) :=
        c.open_target.mem_nhds (c.map_source (mem_chart_source S.model x))
      filter_upwards [ht] with z hz
      change chartAt S.model (p x) (p (c.symm z)) = z
      rw [hchart x (c.symm z)]
      exact c.right_inv hz
    have hd : ContDiffAt ℝ ∞
        (fun z : S.model => chartAt S.model (p x) (p (c.symm z))) (c x) :=
      contDiffAt_id.congr_of_eventuallyEq h
    rw [contMDiffAt_iff]
    exact ⟨cover.continuous.continuousAt, hd.contDiffWithinAt⟩
  exact combineDeckWeights hp U a ha he ρ hρ

end NzLean.NonlinearHarmonicMetrics
