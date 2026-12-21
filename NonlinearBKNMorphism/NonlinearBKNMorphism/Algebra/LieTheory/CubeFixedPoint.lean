import NonlinearBKNMorphism.Algebra.LieTheory.CubicalStokes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

noncomputable section
open Set Filter Topology
namespace ComplexFiberBundle.Algebra.LieGroups

variable {n : ℕ}

/-- A signed grid cell gives, for each coordinate, points near the same
    lower corner witnessing both weak inequalities for that coordinate. -/
private theorem signed_cell
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hm : MapsTo f (Icc 0 1) (Icc 0 1)) (m : ℕ) :
    ∃ a : Fin n → ℝ, a ∈ Icc 0 1 ∧
      ∀ i, ∃ p q : Fin n → ℝ, p ∈ Icc 0 1 ∧ q ∈ Icc 0 1 ∧
        (∀ j, a j ≤ p j ∧ p j ≤ a j + 1 / (m + 1 : ℝ)) ∧
        (∀ j, a j ≤ q j ∧ q j ≤ a j + 1 / (m + 1 : ℝ)) ∧
        p i ≤ f p i ∧ f q i ≤ q i := by
  let V := fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℝ) / (m + 1 : ℝ)
  let u := fun (i : Fin n) (x : Fin n → ℕ) =>
    if x i = 0 then (0 : ZMod 2) else if x i = m+1 then 1 else
      if V x i ≤ f (V x) i then 0 else 1
  obtain ⟨x,hx,hw⟩ := cubicalStokes (Nat.succ_pos m) u
    (fun i y hy => by simp [u,hy]) (fun i y hy => by simp [u,hy])
  have hD : 0 < (m + 1 : ℝ) := by positivity
  have hV : ∀ y : Fin n → ℕ, (∀ j, y j ≤ m+1) → V y ∈ Icc 0 1 := by
    intro y hy
    refine ⟨fun j => ?_,fun j => ?_⟩
    · exact div_nonneg (Nat.cast_nonneg _) hD.le
    · change (y j : ℝ) / (m + 1 : ℝ) ≤ 1
      rw [div_le_one hD]
      exact_mod_cast hy j
  have hv : ∀ y : Fin n → ℕ, (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) →
      V y ∈ Icc 0 1 ∧ ∀ j, V x j ≤ V y j ∧ V y j ≤ V x j + 1 / (m + 1 : ℝ) := by
    intro y hy
    refine ⟨hV _ (fun j => (hy j).2.trans (hx j)),fun j => ?_⟩
    unfold V
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hy j).1) hD.le,
      div_le_div_of_nonneg_right (by exact_mod_cast (hy j).2) hD.le⟩
  refine ⟨V x,hV _ (fun j => (hx j).le),fun i => ?_⟩
  have hl : ∀ y, V y ∈ Icc 0 1 → u i y = 0 → V y i ≤ f (V y) i := by
    intro y hy h
    unfold u at h
    split at h
    · rename_i h0
      have hz : V y i = 0 := by simp [V,h0]
      rw [hz]
      exact (hm hy).1 i
    split at h
    · exact (one_ne_zero h).elim
    split at h
    · assumption
    exact (one_ne_zero h).elim
  have hh : ∀ y, V y ∈ Icc 0 1 → u i y = 1 → f (V y) i ≤ V y i := by
    intro y hy h
    unfold u at h
    split at h
    · exact (zero_ne_one h).elim
    split at h
    · rename_i h1
      have hz : V y i = 1 := by simp [V,h1,hD.ne']
      rw [hz]
      exact (hm hy).2 i
    split at h
    · exact (zero_ne_one h).elim
    exact le_of_not_ge (by assumption)
  obtain ⟨p,q,hp,hq,hn⟩ := hw i
  obtain ⟨hp',hp''⟩ := hv p hp
  obtain ⟨hq',hq''⟩ := hv q hq
  have h₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h₂ (u i p) with h | h <;> rcases h₂ (u i q) with h' | h'
  · exact (hn (h.trans h'.symm)).elim
  · exact ⟨V p,V q,hp',hq',hp'',hq'',hl _ hp' h,hh _ hq' h'⟩
  · exact ⟨V q,V p,hq',hp',hq'',hp'',hl _ hq' h',hh _ hp' h⟩
  · exact (hn (h.trans h'.symm)).elim

/-- Select a convergent subsequence of lower corners of the signed cells.
    Both witnesses for each coordinate converge along the same subsequence. -/
theorem cubeFixedPoint {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hm : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc 0 1, f x = x := by
  choose a ha hcell using signed_cell f hm
  obtain ⟨x,hx,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq ha
  have hmesh : Tendsto (fun m => 1 / (φ m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlim : ∀ v : ℕ → Fin n → ℝ, (∀ m, v m ∈ Icc 0 1) →
      (∀ m j, a m j ≤ v m j ∧ v m j ≤ a m j + 1 / (m + 1 : ℝ)) →
      Tendsto (v ∘ φ) atTop (𝓝 x) ∧ Tendsto (f ∘ (v ∘ φ)) atTop (𝓝 (f x)) := by
    intro v hv hnear
    have ht : Tendsto (v ∘ φ) atTop (𝓝 x) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      have hj := tendsto_pi_nhds.mp hl j
      have hj' := hj.add hmesh
      rw [add_zero] at hj'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hj hj'
        (fun m => (hnear (φ m) j).1) (fun m => (hnear (φ m) j).2)
    exact ⟨ht,(hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht,Eventually.of_forall fun m => hv (φ m)⟩)⟩
  refine ⟨x,hx,funext fun i => ?_⟩
  choose p q hp hq hpn hqn hpl hqh using (fun m => hcell m i)
  obtain ⟨hp₁,hp₂⟩ := hlim p hp hpn
  obtain ⟨hq₁,hq₂⟩ := hlim q hq hqn
  exact le_antisymm
    (le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hq₂ i)
      (tendsto_pi_nhds.mp hq₁ i) (fun m => hqh (φ m)))
    (le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hp₁ i)
      (tendsto_pi_nhds.mp hp₂ i) (fun m => hpl (φ m)))

end ComplexFiberBundle.Algebra.LieGroups
