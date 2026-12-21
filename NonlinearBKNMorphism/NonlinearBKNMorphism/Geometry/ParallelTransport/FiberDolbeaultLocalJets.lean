import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCutoffExtend
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCauchyCutoffJets
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberDolbeaultDerivativeBounds

/-! # Localization of the homotopy and its bounds on all real derivatives

A fixed cutoff extends the data from a neighborhood of a compact stable
region. The correction sees only the values inside this region. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ProperSpace E] {x : E} {ι : Type} {r b L : ℝ}
    (B : Box ι E) (c : Cut r b L) {Ω U : Set E}

section Congruence

omit [ProperSpace E] in
theorem update_congr (hΩ : Stable B b Ω) (hx : x ∈ Ω) (i : ι) {u u' g g' : E → ℂ}
    (hu : ∀ z : ℂ, x + z • B.axis i ∈ Ω →
      u (x + z • B.axis i) = u' (x + z • B.axis i))
    (hg : EqOn g g' Ω) : update B c i u g x = update B c i u' g' x := by
  apply T_congr
  intro z
  by_cases h : ‖B.proj i (x + z • B.axis i)‖ ≤ b
  · have hy := hΩ i x hx z h
    unfold propagated
    rw [hu z hy,hg hy]
  · obtain ⟨h₀,h₁⟩ := mask_off B c (lt_of_not_ge h)
    simp only [propagated,h₀,h₁,zero_mul]

omit [ProperSpace E] in
theorem correction_congr [DecidableEq ι] (hΩ : Stable B b Ω) {G G' : ι → ι → E → ℂ}
    (h : ∀ i j, EqOn (G i j) (G' i j) Ω)
    (l : List ι) (j : ι) : EqOn (correction B c G l j) (correction B c G' l j) Ω := by
  induction l with
  | nil => intro _ _; rfl
  | cons i l ih =>
    intro y hy
    rw [correction,correction]
    split
    · rfl
    · exact update_congr B c hΩ hy i (fun _ hz => ih hz) (h i j)

theorem potential_congr (hΩ : Stable B b Ω) {a a' : ι → E → ℂ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (ha' : ∀ i, ContDiff ℝ ∞ (a' i))
    (hh : ∀ i, EqOn (a i) (a' i) Ω)
    {l : List ι} (hl : l.Nodup) (hx : x ∈ Ω) (hi : Inner B r l x) :
    potential B c a l x = potential B c a' l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h,hd⟩ := List.nodup_cons.mp hl
    have hm := hi i (by simp)
    rw [potential,potential,improve_eq B c a ha (smooth_potential B c a ha l) i hm,
      improve_eq B c a' ha' (smooth_potential B c a' ha' l) i hm]
    exact update_congr B c hΩ hx i (fun z hz => ih hd hz (inside_slice B hi h z)) (hh i)

end Congruence

/-- A single cut and one pair of operators work at every order. -/
theorem fiberDolbeaultAllJets :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
      ∃ c : Cut r b (C 1 * (b-r)⁻¹),
      ∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]
        (B : Box ι E) (l : List ι), l.Nodup →
        Homotopy B r b (C 1 * (b-r)⁻¹) l (fun a => potential B c a l)
          (fun G => correction B c G l) ∧
        AllJets B r b C l (fun a => potential B c a l) (fun G => correction B c G l) := by
  obtain ⟨C,hn,hC⟩ := cutoff_all_bounds_scaled
  refine ⟨C,hn,?_⟩
  intro r b hr hb hu
  obtain ⟨c,hc⟩ := hC r b hr hb hu
  refine ⟨c,?_⟩
  intro ι E _ _ _ _ _ _ B l hl
  exact ⟨homotopy_pair B c l hl,all_jets B c hc l hl⟩

/-- Smooth input is needed only on U. All constants in the bounds are
independent of both the extension and the distance from Ω to the complement of U. -/
structure LocalJets (B : Box ι E) (r b : ℝ) (C : ℕ → ℝ) (l : List ι)
    (Ω U : Set E) (P : (ι → E → ℂ) → E → ℂ)
    (Q : (ι → ι → E → ℂ) → ι → E → ℂ) : Prop where
  smoothP : ∀ a, (∀ i, ContDiffOn ℝ ∞ (a i) U) → ContDiff ℝ ∞ (P a)
  smoothQ : ∀ G, (∀ i j, ContDiffOn ℝ ∞ (G i j) U) → ∀ j, ContDiff ℝ ∞ (Q G j)
  addP : ∀ a a', (∀ i, ContDiffOn ℝ ∞ (a i) U) → (∀ i, ContDiffOn ℝ ∞ (a' i) U) →
    P (a+a') = P a + P a'
  smulP : ∀ (s : ℂ) a, (∀ i, ContDiffOn ℝ ∞ (a i) U) → P (s • a) = s • P a
  addQ : ∀ G G', (∀ i j, ContDiffOn ℝ ∞ (G i j) U) → (∀ i j, ContDiffOn ℝ ∞ (G' i j) U) →
    Q (G+G') = Q G + Q G'
  smulQ : ∀ (s : ℂ) G, Q (s • G) = s • Q G
  identity : ∀ a, (∀ i, ContDiffOn ℝ ∞ (a i) U) → ∀ x ∈ Ω, Inner B r l x → ∀ j ∈ l,
    bar (B.axis j) (P a) x + Q (curl B a) j x = a j x
  estimates : ∀ (k : ℕ) (D : ℝ), 1 ≤ D → (∀ i, ‖B.proj i‖ ≤ D) →
    ∀ M : ℝ, 0 ≤ M →
    let A := C (k+1) * (b-r)⁻¹ ^ (k+1)
    let N := jetFactor r b A D k ^ l.length * M
    (∀ a, (∀ i, ContDiffOn ℝ ∞ (a i) U) → (∀ i, ∀ y ∈ Ω, Jet k M (a i) y) →
      ∀ x ∈ Ω, Inner B r l x → Jet k N (P a) x) ∧
    (∀ G, (∀ i j, ContDiffOn ℝ ∞ (G i j) U) → (∀ i j, ∀ y ∈ Ω, Jet k M (G i j) y) →
      ∀ j, ∀ x ∈ Ω, Jet k N (Q G j) x)

theorem localize_jets [DecidableEq ι] {C : ℕ → ℝ} {l : List ι}
    (hp : Homotopy B r b L l (fun a => potential B c a l) (fun G => correction B c G l))
    (hj : AllJets B r b C l (fun a => potential B c a l) (fun G => correction B c G l))
    (hΩ : Stable B b Ω) (hK : IsCompact Ω) (hU : IsOpen U) (h : Ω ⊆ U) :
    ∃ P Q, LocalJets B r b C l Ω U P Q := by
  obtain ⟨χ,hχ⟩ := cutoff_extend (F := ℂ) hK hU h
  let e (f : E → ℂ) (x : E) := χ x • f x
  let A (a : ι → E → ℂ) (i : ι) := e (a i)
  let G (g : ι → ι → E → ℂ) (i j : ι) := e (g i j)
  have sm {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (e f) := (hχ f hf).1
  have germ {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ Ω) :
      e f =ᶠ[𝓝 x] f := (hχ f hf).2.2.2 x hx
  have one (x : E) (hx : x ∈ Ω) : χ x = 1 := by
    have he := (germ (f := fun _ => (1:ℂ)) contDiffOn_const x hx).eq_of_nhds
    simpa only [e,Complex.real_smul, mul_one,Complex.ofReal_eq_one] using he
  refine ⟨fun a => potential B c (A a) l, fun g => correction B c (G g) l, ?_⟩
  constructor
  · exact fun a ha => hp.smoothP (A a) (fun i => sm (ha i))
  · exact fun g hg => hp.smoothQ (G g) (fun i j => sm (hg i j))
  · intro a a' ha ha'
    have eq : A (a+a') = A a + A a' := by
      funext i x
      exact smul_add (χ x) (a i x) (a' i x)
    rw [eq]
    exact hp.addP _ _ (fun i => sm (ha i)) (fun i => sm (ha' i))
  · intro s a ha
    have eq : A (s • a) = s • A a := by
      funext i x
      exact smul_comm (χ x) s (a i x)
    rw [eq]
    exact hp.smulP _ _ (fun i => sm (ha i))
  · intro g g' hg hg'
    have eq : G (g+g') = G g + G g' := by
      funext i j x
      exact smul_add (χ x) (g i j x) (g' i j x)
    rw [eq]
    exact hp.addQ _ _ (fun i j => sm (hg i j)) (fun i j => sm (hg' i j))
  · intro s g
    have eq : G (s • g) = s • G g := by
      funext i j x
      exact smul_comm (χ x) s (g i j x)
    rw [eq]
    exact hp.smulQ _ _
  · intro a ha x hx hi j hj
    have ce (i j : ι) : EqOn (G (curl B a) i j) (curl B (A a) i j) Ω := by
      intro y hy
      unfold G e curl A bar
      rw [one y hy,one_smul,dbar_congr_germ (germ (ha j) y hy),
        dbar_congr_germ (germ (ha i) y hy)]
    rw [correction_congr B c hΩ ce l j hx]
    exact (hp.identity (A a) (fun i => sm (ha i)) x hi j hj).trans
      (germ (ha j) x hx).eq_of_nhds
  · intro k D hd hB M hM
    obtain ⟨p,q⟩ := hj k D hd hB Ω hΩ M hM
    exact ⟨fun a ha hb => p (A a) (fun i => sm (ha i))
      (fun i y hy => (hb i y hy).congr (germ (ha i) y hy).symm),
      fun g hg hb => q (G g) (fun i j => sm (hg i j))
      (fun i j y hy => (hb i j y hy).congr (germ (hg i j) y hy).symm)⟩


/-- A quantitative local Dolbeault homotopy on a compact stable region,
with a common pair of operators for every order of real differentiation. -/
theorem fiberDolbeaultLocalJets :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]
        (B : Box ι E) (l : List ι), l.Nodup →
        ∀ Ω U, Stable B b Ω → IsCompact Ω → IsOpen U → Ω ⊆ U →
          ∃ P Q, LocalJets B r b C l Ω U P Q := by
  obtain ⟨C,hC,h⟩ := fiberDolbeaultAllJets
  refine ⟨C,hC,?_⟩
  intro r b hr hb hu ι E _ _ _ _ _ _ B l hl Ω U hΩ hK hU hsub
  obtain ⟨c,hc⟩ := h r b hr hb hu
  obtain ⟨hp,hj⟩ := hc ι E B l hl
  exact localize_jets B c hp hj hΩ hK hU hsub


end NzLean.HolomorphicConnections.FiberHomotopy
