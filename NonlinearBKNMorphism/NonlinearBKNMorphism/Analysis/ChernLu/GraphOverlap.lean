import NonlinearBKNMorphism.Analysis.ChernLu.GraphTensor

/-!
# The extension defect on overlapping product charts

The only gluing information is the coordinate rule for the graph,
horizontal splitting, and vertical metric. Differentiating the graph
identity gives the homogeneous transformation of the defect.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Graph

open Complex Filter Bochner _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 300000

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (g : Graph E M V) (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "U" => Model E
local notation "c" => chartAt E
local notation "T" => unitary Ω hΩ
local notation "B" => unitaryFrame Ω hΩ
local notation "F" => Columns (Index E) V

def dFiber (p : M) (K : E × V → V) (x : E) : V →L[ℂ] V :=
  (fderiv ℂ K (g.u p x)).comp (ContinuousLinearMap.inr ℂ E V)

/-- Coordinate invariance of the original input on overlaps. The
fiber change K may depend on both the base and fiber variables. -/
structure Change (p q : M) (K : E × V → V) (x : E) : Prop where
  hol : ContDiffAt ℂ 2 K (g.u p x)
  section_eq : K (g.u p x) = g.φ q (Frame.transition (c q) p x)
  lift_eq : ∀ v, fderiv ℂ K (g.u p x) (v, g.H p (g.u p x) v) =
    g.H q (g.u q (Frame.transition (c q) p x)) (fderiv ℂ (Frame.transition (c q) p) x v)
  metric_eq : ∀ a b, (g.metric p).pair (g.u p x) a b =
    (g.metric q).pair (g.u q (Frame.transition (c q) p x)) (g.dFiber p K x a) (g.dFiber p K x b)

def Compatible : Prop :=
  ∀ p q, p ∈ (c q).source → ∃ K : E × V → V, ∀ᶠ x in 𝓝 (c p p), g.Change p q K x

theorem columns_apply (p : M) (x v : E) :
    eval (g.columns Ω hΩ p x) (T p v) = fderiv ℂ (g.φ p) x v - g.H p (g.u p x) v := by
  let Z := (fderiv ℂ (g.φ p) x - g.H p (g.u p x)).comp (T p).symm.toContinuousLinearMap
  have he (i : Index E) : eval (g.columns Ω hΩ p x) (axes E i) = Z (axes E i) := by
    rw [eval_basis]
    simp only [Z, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, unitary_symm_axis]
    rfl
  have hh : eval (g.columns Ω hΩ p x) = Z := by
    apply ContinuousLinearMap.ext
    intro y
    rw [← (axes E).sum_repr y]
    simp only [map_sum,map_smul,he]
  rw [hh]
  simp only [Z,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, _root_.sub_apply]

variable {g} {p q : M} {K : E × V → V} {x : E}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M] in
theorem Change.pairing (h : g.Change p q K x) (hx : x ∈ (c p).target)
    (hy : Frame.transition (c q) p x ∈ (c q).target) (a b : V) :
    inner ℂ (g.fiber p (g.u p x) a) (g.fiber p (g.u p x) b) =
    inner ℂ (g.fiber q (g.u q (Frame.transition (c q) p x)) (g.dFiber p K x a))
      (g.fiber q (g.u q (Frame.transition (c q) p x)) (g.dFiber p K x b)) := by
  unfold u
  rw [fiber, fiber, LocalMetric.gram _ _ _ (g.image p x hx),
    LocalMetric.gram _ _ _ (g.image q _ hy)]
  exact h.metric_eq _ _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M] in
theorem Change.inj (h : g.Change p q K x) (hx : x ∈ (c p).target)
    (hy : Frame.transition (c q) p x ∈ (c q).target) :
    Function.Injective (g.dFiber p K x) := by
  intro a b hab
  have he := h.pairing hx hy (a-b) (a-b)
  rw [map_sub (g.dFiber p K x),hab,sub_self,map_zero,inner_zero_left,
    inner_self_eq_zero, map_eq_zero_iff _ (g.fiber p (g.u p x)).injective] at he
  exact sub_eq_zero.mp he

theorem Change.columns_eq (h : g.Change p q K x) (hx : x ∈ (c p).target)
    (hq : (c p).symm x ∈ (c q).source)
    (hu : K ∘ g.u p =ᶠ[𝓝 x] g.φ q ∘ Frame.transition (c q) p) :
    g.columns Ω hΩ q (Frame.transition (c q) p x) =
      tensor (lift (baseChange Ω hΩ p q x)) (lift (g.dFiber p K x)) (g.columns Ω hΩ p x) := by
  let P := Frame.transition (c q) p
  have hy : P x ∈ (c q).target := (c q).map_source hq
  have hP : DifferentiableAt ℂ P x :=
    mdifferentiableAt_iff_differentiableAt.mp ((chart_hol q hq).comp x (symm_hol p hx))
  have hd := hu.fderiv_eq (𝕜 := ℂ)
  have hp := (g.hol p x hx).differentiableAt (by simp)
  rw [fderiv_comp _ (h.hol.differentiableAt (by norm_num))
    ((g.hol_u hx).differentiableAt (by simp)),
    fderiv_comp _ ((g.hol q _ hy).differentiableAt (by simp)) hP] at hd
  apply tensor_eq
  intro w
  obtain ⟨v,rfl⟩ := (T p).surjective w
  rw [lift_apply (baseChange_inj Ω hΩ hx hq), lift_apply (h.inj hx hy)]
  have he : baseChange Ω hΩ p q x (T p v) = T q (fderiv ℂ P x v) := by
    simp only [baseChange,P,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [he, columns_apply, columns_apply]
  have hv : fderiv ℂ K (g.u p x) (v, fderiv ℂ (g.φ p) x v) =
      fderiv ℂ (g.φ q) (P x) (fderiv ℂ P x v) := by
    have hd' := DFunLike.congr_fun hd v
    have hp' : fderiv ℂ (g.u p) x = (ContinuousLinearMap.id ℂ E).prod (fderiv ℂ (g.φ p) x) :=
      ((hasFDerivAt_id x).prodMk hp.hasFDerivAt).fderiv
    rw [hp'] at hd'
    exact hd'
  rw [← hv, ← h.lift_eq v, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self]
  rfl

theorem Compatible.overlap (h : g.Compatible) (p q : M) (hp : p ∈ (c q).source) :
    let P := Frame.transition (c q) p
    ∃ H : E → F ≃L[ℂ] F, ∀ᶠ x in 𝓝 (c p p), DifferentiableAt ℂ (op H) x ∧
      Chern.gram (g.J Ω hΩ p) x = Chern.gram (Chern.compareFrame (g.J Ω hΩ q) H P) x ∧
      g.columns Ω hΩ q (P x) = H x (g.columns Ω hΩ p x) := by
  let P := Frame.transition (c q) p
  obtain ⟨K,hK⟩ := h p q hp
  have hn : ∀ᶠ x in 𝓝 (c p p), x ∈ (c p).target ∧ (c p).symm x ∈ (c q).source := by
    filter_upwards [in_target p, (near_center p).eventually ((c q).open_source.mem_nhds hp)]
      with x hx hq using ⟨hx,hq⟩
  have hi : ∀ᶠ x in 𝓝 (c p p), Function.Injective (g.dFiber p K x) := by
    filter_upwards [hn,hK] with x hx hk using hk.inj hx.1 ((c q).map_source hx.2)
  have hu : K ∘ g.u p =ᶠ[𝓝 (c p p)] g.φ q ∘ P := hK.mono fun _ h' => h'.section_eq
  refine ⟨moving (lift ∘ baseChange Ω hΩ p q) (lift ∘ g.dFiber p K),?_⟩
  filter_upwards [hn,hK,hi.eventually_nhds,hu.eventuallyEq_nhds] with x hx hk hix hux
  have hd : DifferentiableAt ℂ (g.dFiber p K) x :=
    (((hk.hol.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp x
      ((g.hol_u hx.1).differentiableAt (by simp))).clm_comp (differentiableAt_const _)
  refine ⟨hol_moving (baseChange_hol Ω hΩ hx.1 hx.2) (lift_hol hd hix), ?_,
    Change.columns_eq Ω hΩ hk hx.1 hx.2 hux⟩
  funext a b
  apply gram (L := lift (baseChange Ω hΩ p q x)) (K := lift (g.dFiber p K x))
    (A' := tangent Ω hΩ q (P x)) (D' := g.fiber q (g.u q (P x)))
  · intro v w
    rw [lift_apply (baseChange_inj Ω hΩ hx.1 hx.2), lift_apply (baseChange_inj Ω hΩ hx.1 hx.2)]
    exact tangent_overlap Ω hΩ hx.1 hx.2 _ _
  intro v w
  rw [lift_apply hix.self_of_nhds, lift_apply hix.self_of_nhds]
  exact hk.pairing hx.1 ((c q).map_source hx.2) v w

theorem Compatible.norm (h : g.Compatible) : g.NormGerm Ω hΩ := by
  intro p
  filter_upwards [in_target p] with y hy
  let t := (c p).symm y
  obtain ⟨H,hH⟩ := h.overlap Ω hΩ t p ((c p).map_target hy)
  obtain ⟨-,he,hc⟩ := hH.self_of_nhds
  rw [Frame.transition_center, show c p t = y from (c p).right_inv hy] at hc
  have hp : Chern.gram (g.J Ω hΩ t) (c t t) (g.columns Ω hΩ t (c t t)) (g.columns Ω hΩ t (c t t)) =
      Chern.gram (g.J Ω hΩ p) y (g.columns Ω hΩ p y) (g.columns Ω hΩ p y) := by
    rw [hc, he]
    simp only [Chern.gram,Chern.compareFrame,ContinuousLinearEquiv.trans_apply,
      Frame.transition_center,show c p t = y from (c p).right_inv hy]
  change inner ℂ (g.alpha Ω hΩ t (c t t)) (g.alpha Ω hΩ t (c t t)) =
    inner ℂ (g.alpha Ω hΩ p y) (g.alpha Ω hΩ p y) at hp
  change ∑ i, ‖g.alpha Ω hΩ t (c t t) i‖ ^ 2 = _
  rw [← PiLp.norm_sq_eq_of_L2, norm_eq_sqrt_re_inner (𝕜 := ℂ) (g.alpha Ω hΩ t _),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (g.alpha Ω hΩ p _), hp]

def Compatible.charts (h : g.Compatible) :
    Frame.HolomorphicCharts (g.frame Ω hΩ (h.norm Ω hΩ)) where
  J := g.J Ω hΩ
  φ := g.φ
  Γ := g.Γ Ω hΩ
  graph := fun _ => EventuallyEq.rfl
  columns := fun _ _ _ => rfl
  hol := fun p x hx => (g.hol p x hx).of_le (by simp)
  split := fun _ _ hx => g.smooth_Γ Ω hΩ hx
  chern := fun _ _ hx => g.frame_chern Ω hΩ _ hx
  overlap := h.overlap Ω hΩ

end NonlinearBKNMorphism.ChernLu.HomChart.Graph

