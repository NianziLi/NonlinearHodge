import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberLocalSmoothing

/-! # Interior interpolation of real Fréchet derivatives

The bounds use arbitrary low and high derivative orders, and a common
scale chosen from the size of the two bounds and the available margin.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {κ χ : E → ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K U : Set E} {f : E → F} {x : E} {D h a : ℝ} {j k i : ℕ}

private theorem step_arithmetic (hh : 0 < h) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hi : i+1 ≤ k) :
    h^(k-(i+1)) * (a/h^k) + 2^(k-(i+1)) * (D/h) * ((1+2^k*D)^i*a/h^i) ≤
      (1+2^k*D)^(i+1)*a/h^(i+1) := by
  have h₁ : h^(k-(i+1)) * (a/h^k) = a/h^(i+1) := by
    have eq : h^k = h^(k-(i+1))*h^(i+1) := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [eq]
    field_simp
  have h₂ : a ≤ (1+2^k * D)^i*a :=
    le_mul_of_one_le_left ha (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [h₁]
  calc
    _ ≤ (1+2^k*D)^i*a/h^(i+1) + 2^k * (D/h) * ((1+2^k*D)^i*a/h^i) := by
      refine add_le_add (div_le_div_of_nonneg_right h₂ (by positivity)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 from one_le_two) (Nat.sub_le _ _))
          (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ,pow_succ]; field_simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem interpolation_aux (hm : ∀ l, LocalSmoothing μ κ χ h D l K U)
    (ho : IsOpen U) (hk : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : 0 < h) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (h₀ : ∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ a)
    (h₁ : ∀ y ∈ K, ‖iteratedFDeriv ℝ (j+k) f y‖ ≤ a/h^k)
    (hi : i ≤ k) (hx : closedBall x (i*k*h) ⊆ K) :
    ‖iteratedFDeriv ℝ (j+i) f x‖ ≤ (1+2^k*D)^i*a/h^i := by
  induction i generalizing x with
  | zero =>
    have hx' := hx (mem_closedBall_self (by simp))
    simpa only [Nat.add_zero,pow_zero,one_mul,div_one] using h₀ x hx'
  | succ i ih =>
    let l := k-(i+1)
    have hle : (l : ℝ)*h ≤ k*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k (i+1)) hh.le
    have sub : closedBall x (l*h) ⊆ K :=
      (closedBall_subset_closedBall (hle.trans (by
        rw [Nat.cast_succ,add_mul,one_mul,add_mul]
        exact le_add_of_nonneg_left (by positivity)))).trans hx
    have sm := hm l
    have hf' := hf.contDiffAt (ho.mem_nhds (hk (sub (mem_closedBall_self (by positivity)))))
    have hs := (sm.smooth _ hf).contDiffAt (x := x)
    have sb := sm.estimates _ hf x sub
    have lo (y : E) (hy : y ∈ closedBall x (l*h)) :
        ‖iteratedFDeriv ℝ (j+i) f y‖ ≤ (1+2^k*D)^i*a/h^i := by
      apply ih ((Nat.le_succ i).trans hi)
      refine (closedBall_subset_closedBall' ?_).trans hx
      rw [Nat.cast_succ,add_mul,one_mul,add_mul]
      exact add_le_add le_rfl ((mem_closedBall.mp hy).trans hle)
    have high (y : E) (hy : y ∈ closedBall x (l*h)) :
        ‖iteratedFDeriv ℝ (l+(j+i+1)) f y‖ ≤ a/h^k := by
      rw [show l+(j+i+1)=j+k by unfold l; omega]
      exact h₁ y (sub hy)
    have hlow := sb.gain (j+i) _ (by positivity : 0 ≤ (1+2^k*D)^i*a/h^i) lo
    have hhigh := sb.error (j+i+1) _ (by positivity : 0 ≤ a/h^k) high
    rw [iteratedFDeriv_sub_apply (hf'.of_le (by simp)) (hs.of_le (by simp))] at hhigh
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add hhigh hlow).trans (step_arithmetic hh hd ha hi))

/-- A single constant works for all orders and all Banach targets.
The region of dependence for interpolation from derivative orders j
and j+k can always be taken to have radius k² h. -/
theorem fiberJetInterpolation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K U : Set E, IsCompact K → IsOpen U → K ⊆ U →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → F), ContDiffOn ℝ ∞ f U →
    ∀ (j k : ℕ) (h a : ℝ), 0 < h → 0 ≤ a →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ a) →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ (j+k) f y‖ ≤ a/h^k) →
    ∀ x : E, closedBall x ((k:ℝ)^2*h) ⊆ K → ∀ i ≤ k,
      ‖iteratedFDeriv ℝ (j+i) f x‖ ≤ (1+2^k*D)^i*a/h^i := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨D,hD,h⟩ := fiberLocalSmoothing (Measure.addHaar : Measure E)
  refine ⟨D,hD,?_⟩
  intro K U hK ho hk F _ _ _ f hf j k t a ht ha h₀ h₁ x hx i hi
  obtain ⟨χ,_,_,_,_,_,_,hc⟩ := h K U hK ho hk
  obtain ⟨κ,_,hm⟩ := hc t ht
  refine interpolation_aux hm ho hk hf ht hD ha h₀ h₁ hi
    ((closedBall_subset_closedBall ?_).trans hx)
  rw [sq]
  gcongr


end NzLean.HolomorphicConnections.FiberSmoothing
