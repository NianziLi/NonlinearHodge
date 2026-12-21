import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberJetInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Composition of jets at an interior scale

We center at the evaluation point and rescale both source and target.
This yields uniform composition estimates with no power loss in the
scale, including when that scale is chosen by interpolation.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {M N t : ℝ} {k : ℕ}

private theorem open_smooth_at (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ s : Set E, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ k f s := by
  obtain ⟨s,hs,hf⟩ := hf.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨u,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp hs
  exact ⟨u,ho,hx,hf.mono hu⟩

def zoom (f : E → F) (x : E) (t : ℝ) (z : E) : F := t⁻¹ • (f (x + t • z) - f x)

theorem zoom_zero (f : E → F) (x : E) (t : ℝ) : zoom f x t 0 = 0 := by simp [zoom]

theorem zoom_comp (g : F → G) (f : E → F) (x : E) (ht : 0 < t) :
    zoom (g ∘ f) x t = zoom g (f x) t ∘ zoom f x t := by
  ext z
  simp [zoom,smul_inv_smul₀ ht.ne',add_sub_cancel]

theorem zoom_smooth (hf : ContDiffAt ℝ ∞ f x) (t : ℝ) :
    ContDiffAt ℝ ∞ (zoom f x t) 0 := by
  have h : ContDiffAt ℝ ∞ f (x + t • (0:E)) := by simpa using hf
  exact ((h.comp (0:E) (contDiffAt_const.add
    (contDiffAt_const.smul contDiffAt_id))).sub contDiffAt_const).const_smul _

theorem zoom_fderiv (hf : ContDiffAt ℝ ∞ f x) (ht : 0 < t) :
    fderiv ℝ (zoom f x t) =ᶠ[𝓝 0] fun z => fderiv ℝ f (x + t • z) := by
  let A := t • ContinuousLinearMap.id ℝ E
  have h : Tendsto (fun z => x + A z) (𝓝 0) (𝓝 x) := by
    simpa [Pi.add_def] using ((continuous_const (y := x)).add A.continuous).tendsto (0:E)
  filter_upwards [h.eventually ((hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
    (by simp))] with z hz
  have hv := ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (A.hasFDerivAt.const_add x)).sub_const (f x)
  change fderiv ℝ (t⁻¹ • (fun y => f (x + A y) - f x)) z = fderiv ℝ f (x + A z)
  refine (hv.const_smul t⁻¹).fderiv.trans ?_
  ext v
  simp [A,inv_smul_smul₀ ht.ne']

theorem slide_norm (hf : ContDiffAt ℝ ∞ f x) (ht : 0 < t) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => f (x + t • z)) 0‖ =
      t^k * ‖iteratedFDeriv ℝ k f x‖ := by
  obtain ⟨U,ho,hx,hu⟩ := open_smooth_at hf k
  let V := (fun z => x + z) ⁻¹' U
  let A := t • ContinuousLinearMap.id ℝ E
  let u : E → F := fun z => f (x + z)
  have ov : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have oa : IsOpen (A ⁻¹' V) := ov.preimage A.continuous
  have hh : ContDiffOn ℝ k u V :=
    hu.comp (contDiffOn_const.add contDiffOn_id) (fun _ hz => hz)
  have hz : A 0 ∈ V := by simpa [V] using hx
  have ex := A.iteratedFDerivWithin_comp_right hh ov.uniqueDiffOn oa.uniqueDiffOn
    hz (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k oa (show 0 ∈ A ⁻¹' V from hz),
    iteratedFDerivWithin_of_isOpen k ov hz] at ex
  change ‖iteratedFDeriv ℝ k (u ∘ A) 0‖ = _
  rw [ex,map_zero]
  have eq : (iteratedFDeriv ℝ k u 0).compContinuousLinearMap (fun _ => A) =
      t^k • iteratedFDeriv ℝ k u 0 := by
    ext v
    simpa [A] using (iteratedFDeriv ℝ k u 0).map_smul_univ (fun _ => t) v
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  unfold u
  rw [iteratedFDeriv_comp_add_left,add_zero]

theorem zoom_norm (hf : ContDiffAt ℝ ∞ f x) (ht : 0 < t) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) (zoom f x t) 0‖ =
      t^k * ‖iteratedFDeriv ℝ (k+1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv (f := f),
    ((zoom_fderiv hf ht).iteratedFDeriv ℝ k).eq_of_nhds]
  exact slide_norm (hf.fderiv_right (by simp)) ht k

/-- Bound all derivatives up to order k at a single point. -/
def Jet (f : E → F) (x : E) (k : ℕ) (M : ℝ) : Prop :=
  ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ M

theorem Jet.mono (h : Jet f x k M) {j : ℕ} (hj : j ≤ k) (hn : M ≤ N) :
    Jet f x j N := fun i hi => (h i (hi.trans hj)).trans hn

theorem Jet.comp (h : Jet g (f x) k N) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf' : Jet f x k M) (hm : 1 ≤ M) (hn : 0 ≤ N) :
    Jet (g ∘ f) x k (k.factorial * N * M^k) := by
  obtain ⟨s,os,xs,hs⟩ := open_smooth_at hf k
  obtain ⟨u,ou,xu,hu⟩ := open_smooth_at hg k
  obtain ⟨v,hv,ov,xv⟩ := _root_.mem_nhds_iff.mp (inter_mem (os.mem_nhds xs)
    (hf.continuousAt.preimage_mem_nhds (ou.mem_nhds xu)))
  have hfv := hs.mono (show v ⊆ s from fun y hy => (hv hy).1)
  have mfu : MapsTo f v u := fun y hy => (hv hy).2
  intro i hi
  rw [← iteratedFDerivWithin_of_isOpen i ov xv]
  refine (norm_iteratedFDerivWithin_comp_le hu hfv (by exact_mod_cast hi)
    ou.uniqueDiffOn ov.uniqueDiffOn mfu xv (C := N) (D := M) ?_ ?_).trans ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j ou xu]
    exact h j (hj.trans hi)
  · intro j hj hji
    rw [iteratedFDerivWithin_of_isOpen j ov xv]
    exact (hf' j (hji.trans hi)).trans (le_self_pow₀ hm (by omega))
  · gcongr

def ScaledJet (f : E → F) (x : E) (k : ℕ) (t M : ℝ) : Prop :=
  Jet (zoom f x t) 0 k M

theorem ScaledJet.comp (h : ScaledJet g (f x) k t N) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf' : ScaledJet f x k t M) (ht : 0 < t)
    (hm : 1 ≤ M) (hn : 0 ≤ N) :
    ScaledJet (g ∘ f) x k t (k.factorial * N * M^k) := by
  unfold ScaledJet at *
  rw [zoom_comp _ _ _ ht]
  apply Jet.comp _ (zoom_smooth hf t) _ hf' hm hn
  · rw [zoom_zero]; exact h
  · rw [zoom_zero]; exact zoom_smooth hg t

theorem ScaledJet.bound (h : ScaledJet f x (k+1) t M) (hf : ContDiffAt ℝ ∞ f x)
    (ht : 0 < t) (i : ℕ) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ (i+1) f x‖ ≤ M/t^i := by
  rw [le_div_iff₀' (by positivity),← zoom_norm hf ht]
  exact h _ (Nat.succ_le_succ hi)

theorem Jet.toScaled (h : Jet f x k M) (hf : ContDiffAt ℝ ∞ f x)
    (ht : 0 < t) (ht' : t ≤ 1) : ScaledJet f x k t M := by
  intro i hi
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,zoom_zero,norm_zero]
    exact (norm_nonneg _).trans (h 0 hi)
  | succ i =>
    rw [zoom_norm hf ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht')).trans (h _ hi)

theorem compact_jet {K : Set E} (hc : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, Jet f x k M := by
  have h (i : ℕ) : ∃ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ N :=
    hc.exists_bound_of_continuousOn (fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose C hC using h
  obtain ⟨M,hM⟩ := ((Set.finite_Iic k).image C).bddAbove
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro x hx i hi
  exact (hC i x hx).trans ((hM ⟨i,hi,rfl⟩).trans (le_max_right _ _))

/-- Rescale all intermediate jets from two endpoint estimates. -/
theorem scaledInterpolation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K U : Set E, IsCompact K → IsOpen U → K ⊆ U →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → F), ContDiffOn ℝ ∞ f U →
    ∀ t a : ℝ, 0 < t → 0 ≤ a →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ 1 f y‖ ≤ a) →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ (k+1) f y‖ ≤ a/t^k) →
    ∀ x : E, closedBall x ((k:ℝ)^2*t) ⊆ K → ScaledJet f x (k+1) t (C*a) := by
  obtain ⟨D,hD,H⟩ := fiberJetInterpolation E
  have h : 1 ≤ 1+2^k*D := le_add_of_nonneg_right (by positivity)
  refine ⟨(1+2^k*D)^k,one_le_pow₀ h,?_⟩
  intro K U hK ho hk F _ _ _ f hf t a ht ha h₀ h₁ x hx i hi
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,zoom_zero,norm_zero]
    positivity
  | succ i =>
    have hx' := hf.contDiffAt (ho.mem_nhds (hk (hx (mem_closedBall_self (by positivity)))))
    rw [zoom_norm hx' ht]
    rw [Nat.add_comm k] at h₁
    have hi' := Nat.le_of_succ_le_succ hi
    have H' := H K U hK ho hk F f hf 1 k t a ht ha h₀ h₁ x hx i hi'
    rw [Nat.add_comm 1,le_div_iff₀' (by positivity)] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hi') ha)


end NzLean.HolomorphicConnections.FiberSmoothing
