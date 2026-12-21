import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberSmoothingIteration
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCutoffExtend

/-! # Arbitrary-order smoothing with a prescribed radius of dependence

The same kernel and cutoff work for all real Banach target spaces.
The derivative cost is of order 1/h, while k-fold cancellation gives
an approximation error of order h^k in each real derivative separately.
-/

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.FiberHomotopy

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h D M : ℝ} {κ χ : E → ℝ} {f : E → F} {x : E} {K U : Set E} {k : ℕ}

def cut (χ : E → ℝ) (f : E → F) (x : E) : F := χ x • f x

def localS (μ : Measure E) (κ χ : E → ℝ) (k : ℕ) (f : E → F) :=
  regularize μ κ k (cut χ f)

def Extension (K U : Set E) (χ : E → ℝ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], ∀ f : E → F,
    ContDiffOn ℝ ∞ f U → ContDiff ℝ ∞ (cut χ f) ∧ HasCompactSupport (cut χ f) ∧
    ∀ x ∈ K, cut χ f =ᶠ[𝓝 x] f

/-- Three estimates with the same domain of dependence. -/
structure SmoothBounds (h D : ℝ) (k : ℕ) (f u : E → F) (x : E) : Prop where
  error : ∀ (j : ℕ) (M : ℝ), 0 ≤ M →
    (∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ (k+j) f y‖ ≤ M) →
      ‖iteratedFDeriv ℝ j (f-u) x‖ ≤ h^k * M
  gain : ∀ (j : ℕ) (M : ℝ), 0 ≤ M →
    (∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ j f y‖ ≤ M) →
      ‖iteratedFDeriv ℝ (j+1) u x‖ ≤ 2^k * (D/h) * M
  same : ∀ (j : ℕ) (M : ℝ), 0 ≤ M →
    (∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ j f y‖ ≤ M) →
      ‖iteratedFDeriv ℝ j u x‖ ≤ (1+2^k) * M

/-- Linearity and functoriality in the target. The derivative identity
holds on every point whose closed k h ball is inside K. -/
structure LocalSmoothing (μ : Measure E) (κ χ : E → ℝ) (h D : ℝ) (k : ℕ)
    (K U : Set E) : Prop where
  smooth : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F),
    ContDiffOn ℝ ∞ f U → ContDiff ℝ ∞ (localS μ κ χ k f)
  add : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F),
    ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      localS μ κ χ k (f+g) = localS μ κ χ k f + localS μ κ χ k g
  post : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (f : E → F)
    (L : F →L[ℝ] G), ContDiffOn ℝ ∞ f U →
      localS μ κ χ k (L ∘ f) = L ∘ localS μ κ χ k f
  deriv : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F),
    ContDiffOn ℝ ∞ f U → ∀ x, closedBall x (k*h) ⊆ K →
      fderiv ℝ (localS μ κ χ k f) x = localS μ κ χ k (fderiv ℝ f) x
  localizes : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F)
    (x : E), EqOn f g (closedBall x (k*h)) →
      localS μ κ χ k f x = localS μ κ χ k g x
  estimates : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F), ContDiffOn ℝ ∞ f U → ∀ x, closedBall x (k*h) ⊆ K →
      SmoothBounds h D k f (localS μ κ χ k f) x

theorem localize (hk : Kernel μ h D κ) (hD : 0 ≤ D)
    (ho : IsOpen U) (he : Extension K U χ) (k : ℕ) :
    LocalSmoothing μ κ χ h D k K U := by
  constructor
  · intro F _ _ f hf
    exact hk.smooth_regularize (he f hf).1 k
  · intro F _ _ f g hf hg
    have eq : cut χ (f+g) = cut χ f + cut χ g := by
      funext y
      exact smul_add (χ y) (f y) (g y)
    unfold localS
    rw [eq,hk.regularize_add (he f hf).1 (he g hg).1]
  · intro F G _ _ _ _ _ _ f L hf
    have eq : cut χ (L ∘ f) = L ∘ cut χ f := by
      funext y
      exact (map_smul L (χ y) (f y)).symm
    unfold localS
    rw [eq,hk.regularize_comp (he f hf).1]
  · intro F _ _ f hf x hx
    obtain ⟨sm,hc,eq⟩ := he f hf
    have hf' := hf.fderiv_of_isOpen (m := ∞) ho (by simp)
    unfold localS
    rw [hk.fderiv_regularize sm hc k]
    refine hk.regularize_congr k ?_
    intro y hy
    exact (eq y (hx hy)).fderiv_eq.trans ((he _ hf').2.2 y (hx hy)).eq_of_nhds.symm
  · intro F _ _ f g x heq
    refine hk.regularize_congr k ?_
    intro y hy
    unfold cut
    rw [heq hy]
  · intro F _ _ _ f hf x hx
    obtain ⟨sm,hc,eq⟩ := he f hf
    have transfer (j : ℕ) (M : ℝ) (hb : ∀ y ∈ closedBall x (k*h),
        ‖iteratedFDeriv ℝ j f y‖ ≤ M) :
        ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ j (cut χ f) y‖ ≤ M := by
      intro y hy
      rw [((eq y (hx hy)).iteratedFDeriv ℝ j).eq_of_nhds]
      exact hb y hy
    constructor
    · intro j M hM hb
      have hp := hk.pos
      have eq' : (cut χ f - localS μ κ χ k f) =ᶠ[𝓝 x] (f - localS μ κ χ k f) :=
        (eq x (hx (mem_closedBall_self (by positivity)))).sub (EventuallyEq.rfl)
      rw [← (eq'.iteratedFDeriv ℝ j).eq_of_nhds]
      exact hk.regularize_error sm hc hM k j (transfer _ M hb)
    · intro j M hM hb
      exact hk.regularize_gain sm hc hD hM k j (transfer j M hb)
    · intro j M hM hb
      exact hk.regularize_bound sm hc hM k j (transfer j M hb)

/-- One scale-independent derivative constant and one cutoff on K work
simultaneously for every order k, scale h and target space. -/
theorem fiberLocalSmoothing (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K U : Set E, IsCompact K → IsOpen U → K ⊆ U →
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], ∀ f : E → F,
        ContDiffOn ℝ ∞ f U →
        ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) ∧
        tsupport (fun x => χ x • f x) ⊆ U ∧
        ∀ x ∈ K, (fun y => χ y • f y) =ᶠ[𝓝 x] f) ∧
      ∀ h : ℝ, 0 < h → ∃ κ : E → ℝ,
        Kernel μ h D κ ∧ ∀ k : ℕ, LocalSmoothing μ κ χ h D k K U := by
  obtain ⟨D,hD,h⟩ := kernel_scale_family μ
  refine ⟨D,hD,?_⟩
  intro K U hK ho hu
  obtain ⟨χ,hs,hrange,hχ⟩ := cutoff_extend_all hK ho hu
  have he := hχ (fun _ => (1:ℝ)) contDiffOn_const
  simp only [smul_eq_mul,mul_one] at he
  have ext : Extension K U χ := by
    intro F _ _ f hf
    obtain ⟨sm,hc,_,eq⟩ := hχ f hf
    exact ⟨sm,hc,eq⟩
  refine ⟨χ,hs,hrange,he.2.1,he.2.2.1,he.2.2.2,hχ,?_⟩
  intro r hr
  obtain ⟨κ,hκ⟩ := h r hr
  exact ⟨κ,hκ,localize hκ hD ho ext⟩


end NzLean.HolomorphicConnections.FiberSmoothing
