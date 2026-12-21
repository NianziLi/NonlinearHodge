import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPicardStep

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E F G J : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [Fintype J]


variable {T a K M : ℝ}

/-- Stack the spatial domains, keeping the time variable visible to the
weighted estimates. -/
def chartStack (u : ℕ → J → ℝ × E → F) (k : ℕ) (p : ℝ × J × E) : F :=
  u k p.2.1 (p.1,p.2.2)

variable {u : ℕ → J → ℝ × E → F} {v : ℕ → J → ℝ × E → G}

omit [Fintype J] in
theorem WindowBounded.component (h : WindowBounded T (chartStack u)) (i : J) :
    WindowBounded T (fun k => u k i) := by
  obtain ⟨B,hB,hb⟩ := h
  exact ⟨B,hB,fun k p hp => hb k (p.1,i,p.2) hp⟩

omit [Fintype J] in
theorem WindowCauchy.component (h : WindowCauchy T (chartStack u)) (i : J) :
    WindowCauchy T (fun k => u k i) := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  exact ⟨N,fun k l hk hl p hp => hN k l hk hl (p.1,i,p.2) hp⟩

theorem PicardStep.reindex (σ : J → J)
    (h : ∀ i, PicardStep T a K (fun k => u k (σ i)) (fun k => v k i)) :
    PicardStep T a K (chartStack u) (chartStack v) := by
  constructor
  · choose C _ hc using fun i => (h i).1
    obtain ⟨D,hD⟩ := Finite.bddAbove_range C
    refine ⟨max 0 D,le_max_left _ _,?_⟩
    intro k M hM h p hp
    let i := p.2.1
    have hb : ExpBound T a M (u k (σ i)) :=
      fun q hq => h (q.1,σ i,q.2) hq
    exact (hc i k M hM hb (p.1,p.2.2) hp).trans
      (add_le_add le_rfl ((hD ⟨i,rfl⟩).trans (le_max_right _ _)))
  · intro hu ε hε
    choose N hN using fun i => (h i).2 (hu.component (σ i)) ε hε
    obtain ⟨D,hD⟩ := Finite.bddAbove_range N
    refine ⟨D,?_⟩
    intro k l hk hl M hM h p hp
    let i := p.2.1
    have hb : ExpBound T a M (u k (σ i) - u l (σ i)) :=
      fun q hq => h (q.1,σ i,q.2) hq
    have hi := hD ⟨i,rfl⟩
    exact hN i k l (hi.trans hk) (hi.trans hl) M hM hb (p.1,p.2.2) hp

theorem PicardStep.finite (h : ∀ i, PicardStep T a K (fun k => u k i) (fun k => v k i)) :
    PicardStep T a K (chartStack u) (chartStack v) :=
  PicardStep.reindex id h

private theorem weighted_sum {f : J → ℝ × E → F}
    (h : ∀ i, ExpBound T a M (f i)) :
    ExpBound T a (Fintype.card J * M) (fun p => ∑ i, f i p) := by
  intro p hp
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i p hp)

theorem PicardStep.sum {x : ℕ → ℝ × E → F} {y : J → ℕ → ℝ × E → G}
    (h : ∀ j, PicardStep T a K x (y j)) :
    PicardStep T a (Fintype.card J * K) x (fun k p => ∑ j, y j k p) := by
  constructor
  · choose C _ hc using fun i => (h i).1
    obtain ⟨D,hD⟩ := Finite.bddAbove_range C
    refine ⟨Fintype.card J * max 0 D,by positivity,?_⟩
    intro k M hM hm
    have hb (i : J) : ExpBound T a (K*M+max 0 D) (y i k) :=
      (hc i k M hM hm).mono_bound (add_le_add le_rfl
        ((hD ⟨i,rfl⟩).trans (le_max_right _ _)))
    exact (weighted_sum hb).mono_bound (le_of_eq (by ring))
  · intro hu ε hε
    let δ := ε / (Fintype.card J + (1 : ℝ))
    have hd : 0 < δ := by unfold δ; positivity
    choose N hN using fun i => (h i).2 hu δ hd
    obtain ⟨D,hD⟩ := Finite.bddAbove_range N
    refine ⟨D,?_⟩
    intro k l hk hl M hM hm
    have hb (i : J) : ExpBound T a (K*M+δ) (y i k - y i l) :=
      hN i k l ((hD ⟨i,rfl⟩).trans hk) ((hD ⟨i,rfl⟩).trans hl) M hM hm
    have he : (Fintype.card J + (1:ℝ)) * δ = ε :=
      mul_div_cancel₀ ε (by positivity)
    have hle : Fintype.card J * (K*M+δ) ≤ Fintype.card J*K*M+ε := by linarith
    intro p hp
    rw [Pi.sub_apply,← Finset.sum_sub_distrib]
    exact (weighted_sum hb).mono_bound hle p hp

/-- Each row combines all input charts. No regularity or Lipschitz bound on
the changes of coordinates is used beyond the supplied estimates. -/
theorem PicardStep.matrix {y : J → J → ℕ → ℝ × E → G}
    (h : ∀ i j, PicardStep T a K (fun k => u k j) (y i j)) :
    PicardStep T a (Fintype.card J * K) (chartStack u)
      (chartStack (fun k i p => ∑ j, y i j k p)) := by
  exact PicardStep.sum (y := fun j => chartStack (fun k i => y i j k))
    (fun j => PicardStep.reindex (fun _ => j) (fun i => h i j))


section Induction

variable {A B C : ℕ → Type*}
    [∀ n, NormedAddCommGroup (A n)] [∀ n, NormedAddCommGroup (B n)]
    [∀ n, NormedAddCommGroup (C n)]

/-- At every positive order the leading estimate for the heat operators
can be made arbitrarily small in the exponential weight. The two remaining
maps have fixed constants at this order. Thus we keep exactly the same
time strip at all orders. -/
theorem coupledWeightedInduction
    (x : ∀ n, ℕ → ℝ × E → A n) (y : ∀ n, ℕ → ℝ × E → B n)
    (z : ∀ n, ℕ → ℝ × E → C n)
    (hbase : WindowBounded T (x 0) ∧ WindowCauchy T (x 0))
    (hzero : ∀ n, x n 0 = 0)
    (hheat : ∀ n, (∀ j < n, WindowBounded T (x j) ∧ WindowCauchy T (x j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, PicardStep T a ε (x n) (y n))
    (hblock : ∀ n, (∀ j < n, WindowBounded T (y j) ∧ WindowCauchy T (y j)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → PicardStep T a K (y n) (z n))
    (hreaction : ∀ n, 0 < n → (∀ j < n, WindowBounded T (z j) ∧ WindowCauchy T (z j)) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ a, 0 ≤ a → PicardStep T a L (z n) (fun k => x n (k+1))) :
    ∀ n, (WindowBounded T (x n) ∧ WindowCauchy T (x n)) ∧
      (WindowBounded T (y n) ∧ WindowCauchy T (y n)) ∧
      (WindowBounded T (z n) ∧ WindowCauchy T (z n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh := hheat n fun j hj => (ih j hj).1
    obtain ⟨K,hK,hb⟩ := hblock n fun j hj => (ih j hj).2.1
    have hx : WindowBounded T (x n) ∧ WindowCauchy T (x n) := by
      rcases n.eq_zero_or_pos with hn | hn
      · subst n
        exact hbase
      obtain ⟨L,hL,hr⟩ := hreaction n hn fun j hj => (ih j hj).2.2
      let ε := 1 / (2*(L*K+1))
      have hε : 0 < ε := by unfold ε; positivity
      obtain ⟨a,ha,h⟩ := ((eventually_ge_atTop 0).and (hh ε hε)).exists
      have he : 2*(L*K+1)*ε = 1 := mul_div_cancel₀ _ (by positivity)
      have hd : L*(K*ε) ≤ 1/2 := by linarith
      apply PicardStep.iteration ha hd
        ((h.compose (hb a ha) ha hε.le hK).compose (hr a ha) ha (mul_nonneg hK hε.le) hL)
      refine ⟨0,le_rfl,?_⟩
      rw [hzero]
      intro p _
      simp
    obtain ⟨a,ha,h⟩ := ((eventually_ge_atTop 0).and (hh 1 zero_lt_one)).exists
    have hy := h.bounded ha zero_le_one hx.1
    have hcy := h.cauchy ha zero_le_one hx.1 hx.2
    exact ⟨hx,⟨hy,hcy⟩,(hb a ha).bounded ha hK hy,(hb a ha).cauchy ha hK hy hcy⟩

end Induction

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
