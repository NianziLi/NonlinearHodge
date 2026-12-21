import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialTranslation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledPicard
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBlockJet
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatReactionJet
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatReactionSmooth
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetLimit

open scoped BoundedContinuousFunction
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F G J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype J]


/-- Gather the order n derivatives of a family of chart iterates into
one space-time field, with charts in the spatial variable. -/
def chartLayer (u : ℕ → J → ℝ × E → F) (n : ℕ) :=
  chartStack (fun k i => dX n (u k i))

variable {T : ℝ}

private theorem chartLayer_zero_norm (u : ℝ × E → F) (p : ℝ × E) :
    ‖dX 0 u p‖ = ‖u p‖ := norm_iteratedFDeriv_zero

private theorem chartLayer_zero_diff (u v : ℝ × E → F) (p : ℝ × E) :
    ‖dX 0 u p - dX 0 v p‖ = ‖u p - v p‖ := by
  have h : dX 0 u p - dX 0 v p = dX 0 (u-v) p := by
    ext m
    simp [dX,iteratedFDeriv_zero_apply]
  rw [h,chartLayer_zero_norm]
  rfl

omit [Fintype J] in
theorem chartLayer_initial {u : ℕ → J → ℝ × E → F}
    (hu : ∀ i p, u 0 i p = 0) (n : ℕ) : chartLayer u n 0 = 0 := by
  funext p
  change iteratedFDeriv ℝ n (fun x => u 0 p.2.1 (p.1,x)) p.2.2 = 0
  simp only [hu]
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    ext m
    simp
  · rw [iteratedFDeriv_const_of_ne hn.ne']
    rfl

theorem chartLayer_base {u : ℕ → J → (ℝ × E) →ᵇ F} {v : J → (ℝ × E) →ᵇ F}
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ k, ‖u k‖ ≤ R)
    (hu : Tendsto u atTop (𝓝 v)) :
    WindowBounded T (chartLayer (fun k i => ⇑(u k i)) 0) ∧
    WindowCauchy T (chartLayer (fun k i => ⇑(u k i)) 0) := by
  obtain ⟨⟨M,hM,hm⟩,hc⟩ := windowStack_convergence hR hb hu T
  constructor
  · refine ⟨M,hM,fun k p hp => ?_⟩
    simp only [chartLayer,chartStack,chartLayer_zero_norm]
    exact hm k p hp
  · intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun k l hk hl p hp => ?_⟩
    simp only [Pi.sub_apply,chartLayer,chartStack,chartLayer_zero_diff]
    exact hN k l hk hl p hp


private theorem layerBlocks (B : J → J → E → F →L[ℝ] G)
    (φ : J → J → E → E) (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    (hcompact : ∀ i j, HasCompactSupport (B i j))
    (hφ : ∀ i j x, x ∈ tsupport (B i j) → ContDiffAt ℝ ∞ (φ i j) x)
    (u : ℕ → J → ℝ × E → F)
    (hu : ∀ k i t, ContDiff ℝ ∞ (fun x => u k i (t,x)))
    (n : ℕ) (hl : ∀ m < n, WindowBounded T (chartLayer u m) ∧
        WindowCauchy T (chartLayer u m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → PicardStep T a K (chartLayer u n)
      (chartLayer (fun k i p => ∑ j, B i j p.2 (u k j (p.1,φ i j p.2))) n) := by
  let y (i j : J) (k : ℕ) (p : ℝ × E) := B i j p.2 (u k j (p.1,φ i j p.2))
  have hy (i j : J) (k : ℕ) (t : ℝ) : ContDiff ℝ ∞ (fun x => y i j k (t,x)) :=
    block_slice_smooth (hB i j) (hφ i j) (u := u k j) (hu k j) t
  have he (i j : J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → PicardStep T a K
      (fun k => dX n (u k j)) (fun k => dX n (y i j k)) :=
    block_picard_step (hB i j) (hcompact i j) (hφ i j)
      (u := fun k => u k j) (fun k => hu k j)
      (fun m hm => ⟨(hl m hm).1.component j,(hl m hm).2.component j⟩)
  choose K _ hK using he
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun q : J × J => K q.1 q.2)
  refine ⟨Fintype.card J * max 0 L,by positivity,?_⟩
  intro a ha
  have hs (i j : J) : PicardStep T a (max 0 L)
      (fun k => dX n (u k j)) (fun k => dX n (y i j k)) :=
    (hK i j a ha).enlarge ((hL ⟨(i,j),rfl⟩).trans (le_max_right _ _))
  have hev : chartLayer (fun k i p => ∑ j, B i j p.2 (u k j (p.1,φ i j p.2))) n =
      chartStack (fun k i p => ∑ j, dX n (y i j k) p) := by
    funext k p
    exact iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := n)
      (f := fun j x => y p.2.1 j k (p.1,x))
      (fun j _ => (hy p.2.1 j k p.1).contDiffAt.of_le (by simp))
  rw [hev]
  exact PicardStep.matrix (u := fun k i => dX n (u k i))
    (y := fun i j k => dX n (y i j k)) hs

private theorem layerReaction [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {center : J → E} {r : J → ℝ} (N : J → E → F → G)
    (hN : ∀ i, ContDiff ℝ ∞ (Function.uncurry (N i)))
    (hN₀ : ∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0)
    (u : ℕ → J → ℝ × E → F)
    (hu : ∀ k i t, ContDiff ℝ ∞ (fun x => u k i (t,x)))
    (n : ℕ) (hn : 0 < n) (hl : ∀ m < n, WindowBounded T (chartLayer u m) ∧
        WindowCauchy T (chartLayer u m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → PicardStep T a K (chartLayer u n)
      (chartLayer (fun k i p => N i p.2 (u k i p)) n) := by
  have he (i : J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → PicardStep T a K
      (fun k => dX n (u k i)) (fun k => dX n (fun p => N i p.2 (u k i p))) :=
    reactionJet (hN i) (hN₀ i) (u := fun k => u k i) (fun k => hu k i) hn
      (fun m hm => ⟨(hl m hm).1.component i,(hl m hm).2.component i⟩)
  choose K _ hK using he
  obtain ⟨L,hL⟩ := Finite.bddAbove_range K
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro a ha
  exact PicardStep.finite (u := fun k i => dX n (u k i))
    (v := fun k i => dX n (fun p => N i p.2 (u k i p)))
    (fun i => (hK i a ha).enlarge ((hL ⟨i,rfl⟩).trans (le_max_right _ _)))


/-- Spatial regularity for a finite system with arbitrary chartwise heat
operators admitting translated smoothness and leading-coefficient decay.
Only the zero-order approximations are assumed to converge. -/
theorem chartPicardRegularity [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [CompleteSpace F] (hT : 0 < T)
    (P : J → (ℝ × E → F) → ℝ × E → G)
    (hp : ∀ i (u : ℝ × E → F),
      SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z)) →
      SmoothBoundedFamily (fun z : E => fun p : ℝ × E => P i u (p.1,p.2+z)))
    (hd : ∀ i (n : ℕ) (u : ℕ → ℝ × E → F),
      (∀ k, SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u k (p.1,p.2+z))) →
      (∀ j < n, WindowBounded T (fun k => dX j (u k)) ∧
        WindowCauchy T (fun k => dX j (u k))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, PicardStep T a ε
        (fun k => dX n (u k)) (fun k => dX n (P i (u k))))
    (B : J → J → E → G →L[ℝ] G) (φ : J → J → E → E)
    (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    (hcompact : ∀ i j, HasCompactSupport (B i j))
    (hφ : ∀ i j x, x ∈ tsupport (B i j) → ContDiffAt ℝ ∞ (φ i j) x)
    {center : J → E} {r : J → ℝ} (N : J → E → G → F)
    (hN : ∀ i, ContDiff ℝ ∞ (Function.uncurry (N i)))
    (hN₀ : ∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0)
    {u : J → (ℝ × E) →ᵇ F} (v : ℕ → J → (ℝ × E) →ᵇ F)
    (hv : v 0 = 0)
    (hstep : ∀ k i t x, v (k+1) i (t,x) = N i x
      (∑ j, B i j x (P j (v k j) (t,φ i j x))))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ k, ‖v k‖ ≤ R) (ht : Tendsto v atTop (𝓝 u)) :
    ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      u i (max 0 (min T p.1),p.2+z)) := by
  let X := fun k i => ⇑(v k i)
  let Y := fun k i => P i (X k i)
  let Z := fun k i (p : ℝ × E) => ∑ j, B i j p.2 (Y k j (p.1,φ i j p.2))
  have hz (k : ℕ)
      (hs : ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E => Y k i (p.1,p.2+z)))
      (i : J) : SmoothBoundedFamily (fun z : E => fun p : ℝ × E => Z k i (p.1,p.2+z)) :=
    SmoothBoundedFamily.sum (fun j (z : E) (p : ℝ × E) =>
      B i j (p.2+z) (Y k j (p.1,φ i j (p.2+z))))
      (fun j => block_smooth_bounded_family (hB i j) (hcompact i j) (hφ i j)
        (u := Y k j) (hs j))
  have he (k : ℕ) (i : J) : X (k+1) i = fun p => N i p.2 (Z k i p) :=
    funext fun p => hstep k i p.1 p.2
  have hx (k : ℕ) (i : J) :
      SmoothBoundedFamily (fun z : E => fun p : ℝ × E => X k i (p.1,p.2+z)) := by
    induction k generalizing i with
    | zero =>
      unfold X
      rw [hv]
      exact ⟨fun _ => 0,contDiff_const,fun _ _ => rfl⟩
    | succ k ih =>
      rw [he]
      exact reactionSmooth (hN i) (hN₀ i) (u := Z k i)
        (hz k (fun j => hp j _ (ih j)) i)
  have hy (k : ℕ) (i : J) :
      SmoothBoundedFamily (fun z : E => fun p : ℝ × E => Y k i (p.1,p.2+z)) :=
    hp i _ (hx k i)
  have hc (n : ℕ) : WindowCauchy T (chartLayer X n) := by
    have h₀ : ∀ i p, X 0 i p = 0 := by
      unfold X
      rw [hv]
      exact fun _ _ => rfl
    have hheat (m : ℕ)
        (hl : ∀ l < m, WindowBounded T (chartLayer X l) ∧ WindowCauchy T (chartLayer X l))
        (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ a : ℝ in atTop, PicardStep T a ε (chartLayer X m) (chartLayer Y m) := by
      have hh (i : J) : ∀ᶠ a : ℝ in atTop, PicardStep T a ε
          (fun k => dX m (X k i)) (fun k => dX m (Y k i)) :=
        hd i m (fun k => X k i) (fun k => hx k i)
          (fun l hl' => ⟨(hl l hl').1.component i,(hl l hl').2.component i⟩) ε hε
      filter_upwards [eventually_all.mpr hh] with a ha
      exact PicardStep.finite (u := fun k i => dX m (X k i))
        (v := fun k i => dX m (Y k i)) ha
    have hblock := layerBlocks (T := T) B φ hB hcompact hφ Y
      (fun k i => (spatialSmooth (u := Y k i) (hy k i)).2)
    have hreaction := layerReaction (T := T) N hN hN₀ Z
      (fun k i => (spatialSmooth (u := Z k i) (hz k (hy k) i)).2)
    have hstep' (m : ℕ) : chartLayer (fun k i p => N i p.2 (Z k i p)) m =
        fun k => chartLayer X m (k+1) := by
      funext k p
      exact congrArg (fun g : ℝ × E → F => dX m g (p.1,p.2.2)) (he k p.2.1).symm
    exact (coupledWeightedInduction (chartLayer X) (chartLayer Y) (chartLayer Z)
      (chartLayer_base hR hb ht) (chartLayer_initial h₀) hheat hblock
      (fun m hm hl => by rw [← hstep']; exact hreaction m hm hl) n).1.2
  intro i
  apply smoothWindowLimit hT (u := fun k => X k i) (v := u i)
    (fun k => hx k i) (fun n => (hc n).component i)
  intro p _
  exact ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto _).comp
    ((tendsto_pi_nhds.mp ht) i)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
