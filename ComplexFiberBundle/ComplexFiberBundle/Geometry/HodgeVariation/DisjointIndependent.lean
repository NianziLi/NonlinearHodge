import ComplexFiberBundle.Geometry.HodgeVariation.LocalizeSupport

noncomputable section
open Filter Topology Set Metric
open scoped BigOperators
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [MetricSpace X] {A : Type*}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (L : A → W) (K : A → Set X)


/-- Representatives avoiding any prescribed finite set still span the target. -/
def CanAvoid : Prop :=
  ∀ F : Set X, F.Finite →
    Submodule.span ℂ {w | ∃ a, L a = w ∧ Disjoint (K a) F} = ⊤

variable {L K} [FiniteDimensional ℂ W]

omit [MetricSpace X] in
private theorem eventually_span (ha : CanAvoid L K) {F : Set X}
    (hf : F.Finite) (S : ℕ → Submodule ℂ W)
    (he : ∀ a, Disjoint (K a) F → ∀ᶠ j in atTop, L a ∈ S j) :
    ∀ᶠ j in atTop, S j = ⊤ := by
  let V : Submodule ℂ W :=
    { carrier := {w | ∀ᶠ j in atTop, w ∈ S j}
      zero_mem' := Eventually.of_forall fun j => (S j).zero_mem
      add_mem' := by
        intro a b h₁ h₂
        exact (Eventually.and h₁ h₂).mono fun j h => (S j).add_mem h.1 h.2
      smul_mem' := by
        intro c w hw
        exact Eventually.mono hw fun j h => (S j).smul_mem c h }
  have ht : ⊤ ≤ V := by
    rw [← ha F hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl,hd⟩
    exact he a hd
  let B := Module.finBasis ℂ W
  have hb : ∀ᶠ j in atTop, ∀ i, B i ∈ S j :=
    eventually_all.mpr fun i => ht (show B i ∈ (⊤ : Submodule ℂ W) from Submodule.mem_top)
  filter_upwards [hb] with j hj
  apply top_unique
  rw [← B.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hj i)

variable [CompactSpace X]

private theorem avoid_shrinking (hc : ∀ a, IsClosed (K a)) {n : ℕ}
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (x : ℕ → Fin n → X)
    (u : ℕ → Fin n → A) (hu : ∀ j i, K (u j i) ⊆ ball (x j i) (r j)) :
    ∃ (F : Set X) (φ : ℕ → ℕ), F.Finite ∧
      ∀ a, Disjoint (K a) F → ∀ᶠ j in atTop, ∀ i, Disjoint (K a) (K (u (φ j) i)) := by
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq x
  refine ⟨range y,φ,finite_range y,?_⟩
  intro a ha
  apply eventually_all.mpr
  intro i
  have hm : y i ∈ (K a)ᶜ := fun h => disjoint_left.mp ha h ⟨i,rfl⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hc a).isOpen_compl.mem_nhds hm)
  have ht := tendsto_pi_nhds.mp hy i
  have ht' := (hr.comp hφ.tendsto_atTop).add (ht.dist (tendsto_const_nhds (x := y i)))
  rw [dist_self,add_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hδ)] with j hj
  refine disjoint_left.mpr fun {z} hz hu' => ?_
  exact hd (ball_subset_ball' (show r (φ j) + dist (x (φ j) i) (y i) ≤ δ from le_of_lt hj) (hu (φ j) i hu')) hz

theorem disjoint_independent (hl : CanLocalize L K) (ha : CanAvoid L K)
    (hc : ∀ a, IsClosed (K a)) (n : ℕ) (hn : n ≤ Module.finrank ℂ W) :
    ∃ v : Fin n → A, LinearIndependent ℂ (L ∘ v) ∧
      Pairwise fun i j => Disjoint (K (v i)) (K (v j)) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v,hv,hp⟩ := ih (by omega)
    let r : ℕ → ℝ := fun j => 1 / ((j:ℝ)+1)
    have hr (j : ℕ) : 0 < r j := by unfold r; positivity
    choose u hu hu' hur using fun j => shrink_supports hl hv (hr j)
    choose x hx using hur
    obtain ⟨F,φ,hf,he⟩ := avoid_shrinking hc r
      tendsto_one_div_add_atTop_nhds_zero_nat x u hx
    let S : ℕ → Submodule ℂ W := fun j => Submodule.span ℂ (range (L ∘ u (φ j)))
    by_contra bad
    have ht : ∀ᶠ j in atTop, S j = ⊤ := by
      apply eventually_span ha hf
      intro a hd
      filter_upwards [he a hd] with j hj
      by_contra h
      apply bad
      refine ⟨Fin.cons a (u (φ j)),?_,?_⟩
      · have eq : L ∘ Fin.cons a (u (φ j)) = Fin.cons (L a) (L ∘ u (φ j)) := by
          ext k
          cases k using Fin.cases <;> simp
        rw [eq]
        exact (hu (φ j)).finCons h
      · intro i k hik
        cases i using Fin.cases <;> cases k using Fin.cases
        · exact (hik rfl).elim
        · rename_i k
          simpa using hj k
        · rename_i i
          simpa using (hj i).symm
        · rename_i i k
          have hne : i ≠ k := fun e => hik (congrArg Fin.succ e)
          simpa using (hp hne).mono (hu' (φ j) i) (hu' (φ j) k)
    obtain ⟨j,hj⟩ := ht.exists
    have hf := Module.finrank_eq_card_basis (Module.Basis.mk (hu (φ j)) hj.ge)
    rw [Fintype.card_fin] at hf
    omega

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
