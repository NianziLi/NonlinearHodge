import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPicardStep
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetDecay

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem jetBoundOnCompact {f : E → F} {s : Set E} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  let c := fun i x => ‖iteratedFDeriv ℝ i f x‖
  have hcont : ContinuousOn (fun x => ∑ i ∈ Finset.range (n+1), c i x) s :=
    continuousOn_finsetSum _ fun i _ x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (k:=i) (by simp)).norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hs.bddAbove_image hcont
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x hx i hi
  have hb : ∑ j ∈ Finset.range (n+1), c j x ≤ C := hC ⟨x,hx,rfl⟩
  exact (Finset.single_le_sum (f:=fun j => c j x) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (hb.trans (le_max_right _ _))

variable {B : E → F →L[ℝ] Z} {φ : E → E}

omit [NormedSpace ℝ E] in
private theorem block_off_support {x : E} (hx : x ∉ tsupport B) (f : E → F) :
    (fun y => B y (f (φ y))) =ᶠ[𝓝 x] (0 : E → Z) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [hy]
  rfl

/-- A compactly localized change of coordinates need only be smooth on the
support of its coefficient. -/
theorem block_slice_smooth (hB : ContDiff ℝ ∞ B)
    (hφ : ∀ x ∈ tsupport B, ContDiffAt ℝ ∞ φ x) {u : ℝ × E → F}
    (hu : ∀ t : ℝ, ContDiff ℝ ∞ (fun x => u (t,x))) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => B x (u (t,φ x))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport B
  · exact hB.contDiffAt.clm_apply ((hu t).contDiffAt.comp x (hφ x hx))
  exact contDiffAt_const.congr_of_eventuallyEq
    (block_off_support (φ:=φ) hx (fun y => u (t,y)))

/-- Pointwise bound in terms of the source jet at the image point. The
coefficient and the coordinate map enter only through a uniform constant. -/
theorem block_jet_bound (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (hφ : ∀ x ∈ tsupport B, ContDiffAt ℝ ∞ φ x) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E) (f : E → F), ContDiff ℝ ∞ f →
      ∀ {C : ℝ}, 0 ≤ C → (∀ j ≤ n, ‖iteratedFDeriv ℝ j f (φ x)‖ ≤ C) →
      ‖iteratedFDeriv ℝ n (fun y => B y (f (φ y))) x‖ ≤ K * C := by
  obtain ⟨A,hA,hA'⟩ := jetBoundOnCompact (f:=B) (s:=tsupport B) hc
    (fun _ _ => hB.contDiffAt) n
  obtain ⟨D,hD,hD'⟩ := jetBoundOnCompact (s:=tsupport B) hc hφ n
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let k := fun i => (n.choose i : ℝ) * A * ((n-i).factorial : ℝ) * D ^ (n-i)
  let K := ∑ i ∈ Finset.range (n+1), k i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by unfold k; positivity
  refine ⟨K,hK,?_⟩
  intro x f hf C hC hj
  by_cases hx : x ∈ tsupport B
  · obtain ⟨U,hU,hφU⟩ := (hφ x hx).contDiffOn (m:=n) (by simp) (by simp)
    let s := interior U
    have hs : IsOpen s := isOpen_interior
    have hsx : x ∈ s := mem_interior_iff_mem_nhds.mpr hU
    have hn : (n : ℕ∞ω) ≤ ∞ := by simp
    have hφs : ContDiffOn ℝ n φ s := hφU.mono interior_subset
    have hfs : ContDiffOn ℝ n (f ∘ φ) s := (hf.of_le hn).comp_contDiffOn hφs
    have h := norm_iteratedFDerivWithin_clm_apply ((hB.of_le hn).contDiffOn)
      hfs hs.uniqueDiffOn hsx (n:=n) le_rfl
    rw [iteratedFDerivWithin_of_isOpen n hs hsx] at h
    refine h.trans ?_
    unfold K
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hcomp := norm_iteratedFDerivWithin_comp_le (n:=n-i) (C:=C) (D:=D)
      (hf.of_le hn).contDiffOn hφs (by exact_mod_cast Nat.sub_le n i)
      uniqueDiffOn_univ hs.uniqueDiffOn (fun _ _ => mem_univ _) hsx
      (fun j h => by
        rw [iteratedFDerivWithin_univ]
        exact hj j (h.trans (Nat.sub_le _ _)))
      (fun j h₁ h₂ => by
        rw [iteratedFDerivWithin_of_isOpen j hs hsx]
        exact (hD' x hx j (h₂.trans (Nat.sub_le _ _))).trans
          (le_self_pow₀ hD (by omega)))
    rw [iteratedFDerivWithin_of_isOpen i hs hsx]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hA' x hx i hi') (Nat.cast_nonneg _))
      hcomp (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA₀)).trans_eq ?_
    unfold k
    ring
  · rw [((block_off_support (φ:=φ) hx f).iteratedFDeriv ℝ n).self_of_nhds,
      iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg hK hC

private theorem weighted_block_jet_bound (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (hφ : ∀ x ∈ tsupport B, ContDiffAt ℝ ∞ φ x) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T a : ℝ}, 0 ≤ a →
      ∀ (u : ℝ × E → F), (∀ t, ContDiff ℝ ∞ (fun x => u (t,x))) →
      ∀ {M D : ℝ}, 0 ≤ M → 0 ≤ D → ExpBound T a M (dX n u) →
      (∀ j < n, ExpBound T 0 D (dX j u)) →
      ExpBound T a (K*M+K*D) (dX n (fun p : ℝ × E => B p.2 (u (p.1,φ p.2)))) := by
  obtain ⟨K,hK,h⟩ := block_jet_bound hB hc hφ n
  refine ⟨K,hK,?_⟩
  intro T a ha u hu M D hM hD hm hd p hp
  let w := Real.exp (-a*p.1)
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hp.1)
  have H := h p.2 (fun x => u (p.1,x)) (hu p.1)
    (C:=(M+D)/w) (div_nonneg (add_nonneg hM hD) hw.le) (by
      intro i hi
      rw [le_div_iff₀ hw,mul_comm]
      rcases hi.eq_or_lt with rfl | hi'
      · exact (hm (p.1,φ p.2) hp).trans (le_add_of_nonneg_right hD)
      have h₁ : ‖dX i u (p.1,φ p.2)‖ ≤ D := by simpa using hd i hi' (p.1,φ p.2) hp
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans
        (h₁.trans (le_add_of_nonneg_left hM)))
  refine (mul_le_mul_of_nonneg_left H hw.le).trans_eq ?_
  field_simp

private theorem lower_block_bounds {n : ℕ} {T : ℝ} {u : ℕ → ℝ × E → F}
    (hl : ∀ j < n, WindowBounded T (fun i => dX j (u i))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ j < n, ExpBound T 0 D (dX j (u i)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := ih fun j hj => hl j (Nat.lt_succ_of_lt hj)
    obtain ⟨M,_,hm⟩ := hl n (Nat.lt_succ_self _)
    refine ⟨max D M,hD.trans (le_max_left _ _),?_⟩
    intro i j hj p hp
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact (hm i p hp).trans (le_max_right _ _)
    exact (hd i j hj' p hp).trans (le_max_left _ _)

private theorem lower_block_cauchy {n : ℕ} {T : ℝ} {u : ℕ → ℝ × E → F}
    (hl : ∀ j < n, WindowCauchy T (fun i => dX j (u i))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i k : ℕ, N ≤ i → N ≤ k →
      ∀ j < n, ExpBound T 0 δ (dX j (u i) - dX j (u k)) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih fun j hj => hl j (Nat.lt_succ_of_lt hj)
    obtain ⟨M,hM⟩ := hl n (Nat.lt_succ_self _) δ hδ
    refine ⟨max N M,?_⟩
    intro i k hi hk j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact hM i k ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hk)
    exact hN i k ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hk) j hj'

private theorem block_dX_sub (n : ℕ) {u v : ℝ × E → F}
    (hu : ∀ t, ContDiff ℝ ∞ (fun x => u (t,x)))
    (hv : ∀ t, ContDiff ℝ ∞ (fun x => v (t,x))) :
    dX n (u - v) = dX n u - dX n v := by
  funext p
  exact iteratedFDeriv_sub_apply (i:=n) ((hu p.1).contDiffAt.of_le (by simp))
    ((hv p.1).contDiffAt.of_le (by simp))

/-- The transition block is linear. Its top spatial derivative has a
weight-independent coefficient; the remaining terms are controlled by
the finitely many lower derivatives, also for differences of iterates. -/
theorem block_picard_step (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (hφ : ∀ x ∈ tsupport B, ContDiffAt ℝ ∞ φ x)
    {u : ℕ → ℝ × E → F} (hu : ∀ i t, ContDiff ℝ ∞ (fun x => u i (t,x)))
    {n : ℕ} {T : ℝ}
    (hl : ∀ j < n, WindowBounded T (fun i => dX j (u i)) ∧
      WindowCauchy T (fun i => dX j (u i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 0 ≤ a →
      PicardStep T a K (fun i => dX n (u i))
        (fun i => dX n (fun p : ℝ × E => B p.2 (u i (p.1,φ p.2)))) := by
  obtain ⟨K,hK,h⟩ := weighted_block_jet_bound hB hc hφ n
  refine ⟨K,hK,?_⟩
  intro a ha
  constructor
  · obtain ⟨D,hD,hd⟩ := lower_block_bounds (u:=u) (n:=n) (T:=T) (fun j hj => (hl j hj).1)
    exact ⟨K*D,mul_nonneg hK hD,fun i M hM hm => h ha (u i) (hu i) hM hD hm (hd i)⟩
  intro _ ε hε
  let δ := ε / (K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he : K * δ ≤ ε := by
    calc
      K * δ ≤ (K+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨N,hN⟩ := lower_block_cauchy (u:=u) (n:=n) (T:=T) (fun j hj => (hl j hj).2) hδ
  refine ⟨N,?_⟩
  intro i k hi hk M hM hm
  let f := u i - u k
  have hf (t : ℝ) : ContDiff ℝ ∞ (fun x => f (t,x)) := (hu i t).sub (hu k t)
  have top : ExpBound T a M (dX n f) := by
    rw [show f = u i - u k from rfl,block_dX_sub n (hu i) (hu k)]
    exact hm
  have low (j : ℕ) (hj : j < n) : ExpBound T 0 δ (dX j f) := by
    rw [show f = u i - u k from rfl,block_dX_sub j (hu i) (hu k)]
    exact hN i k hi hk j hj
  have bound := h ha f hf hM hδ.le top low
  let v := fun j (p : ℝ × E) => B p.2 (u j (p.1,φ p.2))
  have hv (j : ℕ) (t : ℝ) : ContDiff ℝ ∞ (fun x => v j (t,x)) :=
    block_slice_smooth hB hφ (hu j) t
  have eq : (fun p : ℝ × E => B p.2 (f (p.1,φ p.2))) = v i - v k :=
    funext fun p => map_sub (B p.2) _ _
  rw [eq,block_dX_sub n (hv i) (hv k)] at bound
  exact fun p hp => (bound p hp).trans (add_le_add_right he _)


open scoped BoundedContinuousFunction

private def blockConst (X : Type*) [TopologicalSpace X] :
    Z →L[ℝ] (X →ᵇ Z) := by
  let L : Z →ₗ[ℝ] (X →ᵇ Z) :=
    { toFun := BoundedContinuousFunction.const X
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
  refine L.mkContinuous 1 ?_
  intro z
  rw [one_mul]
  exact BoundedContinuousFunction.norm_const_le z

private def blockDiagonal :
    ((ℝ × E) →ᵇ ((ℝ × E) →ᵇ Z)) →L[ℝ] ((ℝ × E) →ᵇ Z) := by
  let d (f : (ℝ × E) →ᵇ ((ℝ × E) →ᵇ Z)) : (ℝ × E) →ᵇ Z :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => f p (p.1,0))
      (continuous_eval.comp (f.continuous.prodMk (continuous_fst.prodMk continuous_const)))
      ‖f‖ (fun p => ((f p).norm_coe_le_norm _).trans (f.norm_coe_le_norm p))
  let L : ((ℝ × E) →ᵇ ((ℝ × E) →ᵇ Z)) →ₗ[ℝ] ((ℝ × E) →ᵇ Z) :=
    { toFun := d
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
  refine L.mkContinuous 1 ?_
  intro v
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p =>
    ((v p).norm_coe_le_norm _).trans (v.norm_coe_le_norm p)

/-- Smooth translation in the uniform norm survives a localized transition.
Evaluate the translated input at a variable shift, then translate this
compactly supported function with values in bounded continuous functions. -/
theorem block_smooth_bounded_family [FiniteDimensional ℝ E]
    (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (hφ : ∀ x ∈ tsupport B, ContDiffAt ℝ ∞ φ x)
    {u : ℝ × E → F} (hu : SmoothBoundedFamily (fun a : E => fun p : ℝ × E =>
      u (p.1,p.2+a))) :
    SmoothBoundedFamily (fun a : E => fun p : ℝ × E =>
      B (p.2+a) (u (p.1,φ (p.2+a)))) := by
  obtain ⟨U,hU,he⟩ := hu
  let L : (F →L[ℝ] Z) →L[ℝ] ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ Z) :=
    fieldApplication.comp (blockConst (ℝ × E))
  let W := fun x => L (B x) (U (φ x))
  have hzero (x) (hx : B x = 0) : W x = 0 := by simp [W,hx]
  have hw : ContDiff ℝ ∞ W := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport B
    · exact (L.contDiff.comp hB).contDiffAt.clm_apply (hU.contDiffAt.comp x (hφ x hx))
    · have eq : W =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy using hzero y hy
      exact contDiffAt_const.congr_of_eventuallyEq eq
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport B) from hc).exists_bound_of_continuousOn
    continuous_id.continuousOn
  have htail : ∃ c : (ℝ × E) →ᵇ Z, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → W x = c := by
    refine ⟨0,C+1,?_⟩
    intro x hx
    apply hzero
    by_contra hb
    have h := hC x (subset_tsupport B hb)
    change ‖x‖ ≤ C at h
    linarith
  obtain ⟨V,hV,hv⟩ := smoothTranslation W hw htail (x:=fun p : ℝ × E => p.2) continuous_snd
  let J := blockDiagonal (E:=E) (Z:=Z)
  refine ⟨J ∘ V,J.contDiff.comp hV,?_⟩
  intro a p
  change V a p (p.1,0) = _
  rw [hv]
  change B (p.2+a) (U (φ (p.2+a)) (p.1,0)) = _
  simp only [he,zero_add]
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
