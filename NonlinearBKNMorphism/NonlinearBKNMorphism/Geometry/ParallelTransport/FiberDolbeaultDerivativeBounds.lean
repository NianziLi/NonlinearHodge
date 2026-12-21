import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCauchyTranslationJets

/-! # Same-order bounds for both operators of the fiber Dolbeault homotopy

The estimates concern the full real Fréchet derivatives of the outputs.
In particular they include all derivatives in any transverse parameters.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.FiberHomotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ProperSpace E] {f g : E → ℂ} {x : E}
    {ι : Type} {r b L : ℝ} (B : Box ι E) (c : Cut r b L)
    {k : ℕ} {A D M : ℝ} {Ω : Set E}

/-- Growth in one direction when the cutoff derivatives through order
k+1 are bounded by A, and the projections have norm at most D. -/
def jetFactor (r b A D : ℝ) (k : ℕ) :=
  1 + 2*(b+r) * (2 * (2^k * (A * D^k)))

theorem jetFactor_ge_one (c : Cut r b L) (hA : 0 ≤ A) (hD : 1 ≤ D) (k : ℕ) :
    1 ≤ jetFactor r b A D k := by
  have hr := c.small
  have hb := hr.trans c.gap
  have hd := zero_le_one.trans hD
  exact le_add_of_nonneg_right (by positivity)

omit [ProperSpace E] in
private theorem jet_propagated (hD : 1 ≤ D) (hB : ∀ i, ‖B.proj i‖ ≤ D)
    (hc : ∀ z, Jet (k+1) A c.χ z) (i : ι)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : Jet k M f x) (hv : Jet k M g x) :
    Jet k (2 * (2^k * (A * D^k)) * M) (propagated B c i f g) x := by
  have hm : Jet k (A * D^k) (mask B c i) x :=
    jet_proj c.smooth hD _ (hB i)
      (fun n hn => hc _ _ (hn.trans (Nat.le_succ k)))
  have hd : Jet k (A * D^k) (bar (B.axis i) (mask B c i)) x := by
    have eq : bar (B.axis i) (mask B c i) = bar 1 c.χ ∘ B.proj i := by
      funext y
      rw [bar_mask, B.own]
      rfl
    rw [eq]
    exact jet_proj (smooth_bar c.smooth _) hD _ (hB i) (jet_bar_one c.smooth (hc _))
  have sm := mask_smooth B c i
  have sd := smooth_bar sm (B.axis i)
  rw [mul_assoc (2:ℝ) (2^k * (A * D^k)) M, two_mul]
  exact Jet.add (sd.mul hf) (sm.mul hg) (Jet.mul sd hf hd hu) (Jet.mul sm hg hm hv)

theorem jet_update (hA : 0 ≤ A) (hD : 1 ≤ D) (hB : ∀ i, ‖B.proj i‖ ≤ D)
    (hc : ∀ z, Jet (k+1) A c.χ z) (hΩ : Stable B b Ω) (hx : x ∈ Ω)
    (hM : 0 ≤ M) (i : ι) (m : ℕ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : ∀ z : ℂ, x + z • B.axis i ∈ Ω →
      Jet k (jetFactor r b A D k ^ m * M) f (x + z • B.axis i))
    (hv : ∀ y ∈ Ω, Jet k M g y) :
    Jet k (jetFactor r b A D k ^ (m+1) * M) (update B c i f g) x := by
  let N := jetFactor r b A D k ^ m * M
  have hm : M ≤ N := le_mul_of_one_le_left hM (one_le_pow₀ (jetFactor_ge_one c hA hD k))
  have hn := hM.trans hm
  have hd := zero_le_one.trans hD
  let C := 2 * (2^k * (A * D^k))
  have hp : 0 ≤ C*N := by unfold C; positivity
  have key (z : ℂ) : Jet k (C*N) (propagated B c i f g) (x + z • B.axis i) := by
    let y := x + z • B.axis i
    by_cases h : ‖B.proj i y‖ ≤ b
    · have hy := hΩ i x hx z h
      exact jet_propagated B c hD hB hc i hf hg (hu z hy) ((hv _ hy).mono hm)
    · have he : (fun _ => (0:ℂ)) =ᶠ[𝓝 y] propagated B c i f g := by
        filter_upwards [(B.proj i).continuous.continuousAt.norm.eventually
          (lt_mem_nhds (lt_of_not_ge h))] with w hw
        obtain ⟨m₀,d₀⟩ := mask_off B c (show b < ‖B.proj i w‖ from hw)
        simp only [propagated,m₀,d₀,zero_mul,zero_add]
      exact (jet_zero hp).congr he
  have sm := mask_smooth B c i
  have hs : ContDiff ℝ ∞ (propagated B c i f g) :=
    ((smooth_bar sm (B.axis i)).mul hf).add (sm.mul hg)
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  intro n hl
  refine (norm_jet_T hs hr hp _ _ n (fun z => key z n hl)).trans ?_
  calc
    _ ≤ N + 2 * (b+r) * (C*N) := le_add_of_nonneg_left hn
    _ = jetFactor r b A D k ^ (m+1) * M := by
      rw [pow_succ]
      unfold N C jetFactor
      ring

theorem jet_potential (hA : 0 ≤ A) (hD : 1 ≤ D) (hB : ∀ i, ‖B.proj i‖ ≤ D)
    (hc : ∀ z, Jet (k+1) A c.χ z) (hΩ : Stable B b Ω) (hM : 0 ≤ M)
    (a : ι → E → ℂ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ∀ j, ∀ y ∈ Ω, Jet k M (a j) y)
    {l : List ι} (hl : l.Nodup) (hx : x ∈ Ω) (h : Inner B r l x) :
    Jet k (jetFactor r b A D k ^ l.length * M) (potential B c a l) x := by
  induction l generalizing x with
  | nil =>
    simp only [potential,List.length_nil,pow_zero,one_mul]
    exact jet_zero hM
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    have hu := smooth_potential B c a ha l
    have bd := jet_update B c hA hD hB hc hΩ hx hM i l.length hu (ha i)
      (fun z hz => ih hd hz (inside_slice B h hi z)) (hb i)
    intro n hn
    rw [potential, jet_cylinder_congr c.small (B.proj i) (smooth_improve B c a ha hu i)
      (smooth_update B c hu (ha i) i) (fun _ => improve_eq B c a ha hu i) (h i (by simp))]
    exact bd n hn

variable [DecidableEq ι]

theorem jet_correction (hA : 0 ≤ A) (hD : 1 ≤ D) (hB : ∀ i, ‖B.proj i‖ ≤ D)
    (hc : ∀ z, Jet (k+1) A c.χ z) (hΩ : Stable B b Ω) (hM : 0 ≤ M)
    (G : ι → ι → E → ℂ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (hb : ∀ i j, ∀ y ∈ Ω, Jet k M (G i j) y)
    (l : List ι) (j : ι) (hx : x ∈ Ω) :
    Jet k (jetFactor r b A D k ^ l.length * M) (correction B c G l j) x := by
  have hj := zero_le_one.trans (jetFactor_ge_one c hA hD k)
  induction l generalizing x with
  | nil => exact jet_zero (mul_nonneg (pow_nonneg hj _) hM)
  | cons i l ih =>
    rw [correction]
    split
    · exact jet_zero (mul_nonneg (pow_nonneg hj _) hM)
    · exact jet_update B c hA hD hB hc hΩ hx hM i l.length
        (smooth_correction B c G hG l j) (hG i j) (fun _ hz => ih hz) (hb i j)

/-- Bounds for all orders on one pair of operators. The constants C
control the scaled real derivatives of the cutoff. -/
def AllJets (B : Box ι E) (r b : ℝ) (C : ℕ → ℝ) (l : List ι)
    (P : (ι → E → ℂ) → E → ℂ) (Q : (ι → ι → E → ℂ) → ι → E → ℂ) : Prop :=
  ∀ (k : ℕ) (D : ℝ), 1 ≤ D → (∀ i, ‖B.proj i‖ ≤ D) →
    ∀ Ω, Stable B b Ω → ∀ M : ℝ, 0 ≤ M →
    let A := C (k+1) * (b-r)⁻¹ ^ (k+1)
    let N := jetFactor r b A D k ^ l.length * M
    (∀ a, (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ∀ y ∈ Ω, Jet k M (a i) y) →
      ∀ x ∈ Ω, Inner B r l x → Jet k N (P a) x) ∧
    (∀ G, (∀ i j, ContDiff ℝ ∞ (G i j)) → (∀ i j, ∀ y ∈ Ω, Jet k M (G i j) y) →
      ∀ j, ∀ x ∈ Ω, Jet k N (Q G j) x)

theorem all_jets {C : ℕ → ℝ}
    (hc : ∀ (k n : ℕ), n ≤ k → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ n c.χ z‖ ≤ C k * (b-r)⁻¹ ^ k)
    (l : List ι) (hl : l.Nodup) :
    AllJets B r b C l (fun a => potential B c a l) (fun G => correction B c G l) := by
  intro k D hD hB Ω hΩ M hM
  have hA := (norm_nonneg _).trans (hc (k+1) 0 (Nat.zero_le _) 0)
  have he (z : ℂ) : Jet (k+1) (C (k+1) * (b-r)⁻¹ ^ (k+1)) c.χ z :=
    fun n hn => hc _ n hn z
  exact ⟨fun a ha hb _ hx hi => jet_potential B c hA hD hB he hΩ hM a ha hb hl hx hi,
    fun G hG hb j _ hx => jet_correction B c hA hD hB he hΩ hM G hG hb l j hx⟩


end NzLean.HolomorphicConnections.FiberHomotopy
