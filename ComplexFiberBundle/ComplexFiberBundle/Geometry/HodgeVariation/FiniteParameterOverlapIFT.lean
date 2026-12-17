import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

section
variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ι : Type*} {F : W × X → E} {x : X} {w : W}

private theorem analytic_finite {f : W → E} (hf : ContDiffAt ℂ 1 f w) :
    AnalyticAt ℂ f w := by
  obtain ⟨U,hU,ho,hw⟩ := _root_.eventually_nhds_iff.mp (hf.eventually (by simp))
  exact differentiableOn_analyticOnNhd ho (f := f) (fun t ht =>
    ((hU t ht).differentiableAt one_ne_zero).differentiableWithinAt) w hw

omit [CompleteSpace E] in
theorem projected_implicit_c1 (hf : ContDiffAt ℂ 1 F (w,x)) (h₀ : F (w,x) = 0)
    (A : E →L[ℂ] X) (ha : Function.LeftInverse A (vertical F w x)) :
    ∃ s : W → X, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, A (F (t,s t)) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), A (F z) = 0 ↔ s z.1 = z.2 := by
  let G := A ∘ F
  have hg : ContDiffAt ℂ 1 G (w,x) :=
    A.contDiff.contDiffAt.comp _ hf
  have hv : vertical G w x = ContinuousLinearMap.id ℂ X := by
    have hd : fderiv ℂ G (w,x) = A.comp (fderiv ℂ F (w,x)) :=
      (A.hasFDerivAt.comp _ (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [vertical,hd]
    ext y
    exact ha y
  have hi : (vertical G w x).IsInvertible := by
    rw [hv]
    exact ⟨ContinuousLinearEquiv.refl ℂ X,rfl⟩
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have hG₀ : G (w,x) = 0 := by simp [G,h₀]
  refine ⟨hg.implicitFunction hn hi,hg.implicitFunction_apply_self hn hi,
    analytic_finite (hg.contDiffAt_implicitFunction hn hi),?_,?_⟩
  · have h := hg.eventually_apply_implicitFunction hn hi
    rw [hG₀] at h
    exact h
  · have h := hg.eventually_apply_eq_iff_implicitFunction hn hi
    rw [hG₀] at h
    exact h

/-- Solve the full system. The compatibility relations may vary, and
their common kernel is required to lie in the vertical image only
at the center. -/
theorem constrained_implicit_c1 (hf : ContDiffAt ℂ 1 F (w,x)) (h₀ : F (w,x) = 0)
    (hi : Function.Injective (vertical F w x))
    (ht : ∃ T : E →L[ℂ] X, IsCompactOperator (remainder (vertical F w x) T))
    (Q : ι → W × X → E →L[ℂ] ℂ)
    (hc : ∀ i, ContinuousAt (Q i) (w,x))
    (hq : ∀ i, ∀ᶠ z in 𝓝 (w,x), Q i z (F z) = 0)
    (hs : ∀ v, (∀ i, Q i (w,x) v = 0) → ∃ u, vertical F w x u = v) :
    ∃ s : W → X, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, F (t,s t) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), F z = 0 ↔ s z.1 = z.2 := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨A,_,hA⟩ := generalized_inverse (vertical F w x) T hT
  obtain ⟨s,hw,hsm,hproj,hsol⟩ := projected_implicit_c1 hf h₀ A (hA hi)
  let U : W → W × X := fun t => (t,s t)
  have hu : AnalyticAt ℂ U w :=
    (contDiffAt_id.prodMk (hsm.contDiffAt (n := ω))).analyticAt
  have he : U w = (w,x) := by simp [U,hw]
  have htu : Tendsto U (𝓝 w) (𝓝 (w,x)) := by
    have h := hu.continuousAt.tendsto
    rwa [he] at h
  have hf' : AnalyticAt ℂ (F ∘ U) w :=
    analytic_finite ((show ContDiffAt ℂ 1 F (U w) by rwa [he]).comp _ hu.contDiffAt)
  have hz : ∀ᶠ t in 𝓝 w, F (t,s t) = 0 := by
    refine analytic_residual hf' A (fun i => Q i ∘ U) ?_
      (fun i => htu.eventually (hq i)) hproj ?_
    · intro i
      have h : ContinuousAt (Q i) (U w) := by rw [he]; exact hc i
      exact h.comp hu.continuousAt
    · intro v hv hv'
      simp only [Function.comp_apply,he] at hv'
      obtain ⟨u,rfl⟩ := hs v hv'
      rw [hA hi u] at hv
      rw [hv,map_zero]
  refine ⟨s,hw,hsm,hz,?_⟩
  filter_upwards [hsol,(continuous_fst.tendsto (w,x)).eventually hz] with z ha hb
  refine ⟨fun h => ha.mp (by rw [h,map_zero]),fun h => ?_⟩
  rwa [h] at hb

end

variable {W E V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  {κ : Type*}

/-- Solve the nonlinear matching equations for a finite collection
of holomorphic charts. The vertical derivative is required to be
injective and to cover the central tangent cocycles. The actual
triple identities are nonlinear and are only required as germs,
separately for each point of each triple overlap. -/
theorem solve_overlap_c1
    {F : W × Unknown ι B → E} {w : W} {x : Unknown ι B}
    (hf : ContDiffAt ℂ 1 F (w,x)) (h₀ : F (w,x) = 0)
    (P : ∀ i, J i → Piece E)
    (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
    (K : Unknown ι B →L[ℂ] E) (hc : IsCompactOperator K)
    (he : ∀ (u : Unknown ι B) i j z, z ∈ Disk → z ∈ tsupport (P i j).χ →
      (P i j).data z (vertical F w x u + K u) = eval z (u.1 i))
    (hi : Function.Injective (vertical F w x))
    (C : κ → Triple V F (w,x))
    (hs : ∀ v, (∀ k, (C k).Closed v) → ∃ u, vertical F w x u = v) :
    ∃ s : W → Unknown ι B, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, F (t,s t) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), F z = 0 ↔ s z.1 = z.2 := by
  have ht := (overlap_estimate P hu (vertical F w x) K hc he).1
  choose Q hQ hQ' hQ'' using fun k => (C k).compatibility h₀
  exact constrained_implicit_c1 hf h₀ hi ht Q hQ hQ'
    (fun v hv => hs v fun k => (hQ'' k v).mp (hv k))

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

open ComplexFiberBundle.Geometry.Mabuchi

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

/-- Restrict the range of a complex differentiable map to a closed subspace,
keeping the derivative continuous in the induced operator norm. -/
theorem subspace_c1 (V : Submodule ℂ E) (hc : IsClosed (V : Set E))
    {f : X → V} (hf : ContDiffAt ℂ 1 (fun t => (f t).val) x) :
    ContDiffAt ℂ 1 f x := by
  let : IsClosed (V : Set E) := hc
  obtain ⟨U,hU,ho,hx⟩ := _root_.eventually_nhds_iff.mp (hf.eventually (by simp))
  let g := fun t => (f t).val
  have der (t : X) (ht : t ∈ U) :
      HasFDerivAt g (V.subtypeL.comp (fderiv ℂ f t)) t ∧ DifferentiableAt ℂ f t := by
    have hg : HasFDerivAt g (fderiv ℂ g t) t := ((hU t ht).differentiableAt one_ne_zero).hasFDerivAt
    have hq : V.mkQL ∘ g = fun _ => 0 := funext fun z =>
      (Submodule.Quotient.mk_eq_zero V).mpr (f z).property
    have hv := V.mkQL.hasFDerivAt.comp t hg
    rw [hq] at hv
    have hz := hv.unique (hasFDerivAt_const _ _)
    have hm (v : X) : fderiv ℂ g t v ∈ V :=
      (Submodule.Quotient.mk_eq_zero V).mp (DFunLike.congr_fun hz v)
    let A := (fderiv ℂ g t).codRestrict V hm
    have hA : HasFDerivAt f A t := by
      rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
      intro ε hε
      exact (Asymptotics.isLittleO_iff.mp hg.isLittleO) hε
    rw [hA.fderiv]
    exact ⟨hg,hA.differentiableAt⟩
  apply contDiffAt_one_iff.mpr
  refine ⟨fderiv ℂ f,U,ho.mem_nhds hx,?_,fun t ht => (der t ht).2.hasFDerivAt⟩
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fderiv ℂ g) t from (hU t ht).continuousAt_fderiv one_ne_zero) ε hε
  refine ⟨δ,hδ,fun y hy hy' => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show ‖fderiv ℂ g y - fderiv ℂ g t‖ < ε from
    by rw [← dist_eq_norm]; exact h hy')
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [(der y hy).1.fderiv,(der t ht).1.fderiv]
  exact ((V.subtypeL.comp (fderiv ℂ f y)) - V.subtypeL.comp (fderiv ℂ f t)).le_opNorm v

variable {K : Set ℂ} [CompactSpace ↥K]

/-- Uniform differentiability on compact parameter sets with an arbitrary
Banach parameter. -/
theorem uniform_c1 {g : X → C(↥K,ℂ)} {G : X × ℂ → ℂ}
    (hg : ∀ᶠ t in 𝓝 x, ∀ z : ↥K, g t z = G (t,z.val))
    (hG : ∀ z ∈ K, ContDiffAt ℂ 1 G (x,z)) : ContDiffAt ℂ 1 g x := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hn : ∀ᶠ t in 𝓝 x, ∀ z ∈ K, ContDiffAt ℂ 1 G (t,z) :=
    hk.eventually_forall_of_forall_eventually fun z hz => (hG z hz).eventually (by simp)
  obtain ⟨U,hU,ho,hx⟩ := _root_.eventually_nhds_iff.mp (hn.and hg)
  let D := fun (t : X) (z : ↥K) =>
    (fderiv ℂ G (t,z.val)).comp (ContinuousLinearMap.inl ℂ X ℂ)
  have hc : ContinuousOn (Function.uncurry D) (U ×ˢ univ) := by
    intro q hq
    have hl := ((hU q.1 hq.1).1 _ q.2.property).continuousAt_fderiv one_ne_zero
    have hs : ContinuousAt (fun p : X × ↥K => (p.1,p.2.val)) q :=
      continuousAt_fst.prodMk (continuousAt_subtype_val.comp continuousAt_snd)
    exact ((hl.comp (f := fun p : X × ↥K => (p.1,p.2.val)) hs).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inl ℂ X ℂ))).continuousWithinAt
  let A : X → C(↥K,X →L[ℂ] ℂ) := fun t => ContinuousMap.mkD (D t) 0
  have ha : ContinuousOn A U := ContinuousMap.continuousOn_mkD_of_uncurry D 0 hc
  have he (t : X) (ht : t ∈ U) (z : ↥K) : A t z = D t z :=
    ContinuousMap.mkD_apply_of_continuous (continuousOn_univ.mp (hc.uncurry_left t ht))
  apply contDiffAt_one_iff.mpr
  refine ⟨applyFamily ∘ A,U,ho.mem_nhds hx,applyFamily.continuous.comp_continuousOn ha,?_⟩
  intro t ht
  have hd : ContinuousOn (Function.uncurry (fun t z => (D t z).restrictScalars ℝ)) (U ×ˢ univ) :=
    (ContinuousLinearMap.restrictScalarsL ℂ X ℂ ℝ ℂ).continuous.comp_continuousOn hc
  have hv (y) (hy : y ∈ U) (z : ↥K) :
      HasFDerivAt (fun t => g t z) ((D y z).restrictScalars ℝ) y := by
    apply HasFDerivAt.restrictScalars
    have h := ((hU y hy).1 _ z.property).differentiableAt one_ne_zero
    apply (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℂ) y z.val)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hy] with a ha
    exact (hU a ha).2 z
  obtain ⟨L,hL,hv'⟩ := hasFDerivAt_on_compact_parameter ho hd hv ht
  have hL' : L = (applyFamily (A t)).restrictScalars ℝ := by
    ext v z
    rw [hv']
    change D t z v = A t z v
    rw [he t ht]
  rw [hL'] at hL
  rw [hasFDerivAt_iff_isLittleO]
  exact hL.isLittleO

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
