import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMaximum

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic

set_option maxHeartbeats 2400000

universe u

section Descent
variable {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
  {π : D → S} {I : Set ℝ}

/-- A continuous fiberwise constant function descends jointly in
space and time, even at the left endpoint. No global continuous
section of the covering is needed. -/
theorem descend_scalar (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    (f : D × ℝ → ℝ) (hc : ContinuousOn f (univ ×ˢ I))
    (hd : ∀ x y t, t ∈ I → π x = π y → f (x,t) = f (y,t)) :
    ∃ w : S × ℝ → ℝ, ContinuousOn w (univ ×ˢ I) ∧
      ∀ d t, t ∈ I → w (π d,t) = f (d,t) := by
  choose σ hσ using surj
  let w := fun p : S × ℝ => f (σ p.1,p.2)
  have hw (d t) (ht : t ∈ I) : w (π d,t) = f (d,t) := hd _ _ _ ht (hσ _)
  refine ⟨w,?_,hw⟩
  rintro ⟨x,t⟩ ht
  obtain ⟨e,he,hmap⟩ := hπ.isLocalHomeomorph (σ x)
  have hx : x ∈ e.target := by
    have hm := e.map_source he
    rw [← hmap,hσ] at hm
    exact hm
  let v := fun q : S × ℝ => (e.symm q.1,q.2)
  have hv : ContinuousAt v (x,t) :=
    ((e.continuousAt_symm hx).comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
  have hm : MapsTo v (univ ×ˢ I) (univ ×ˢ I) := fun _ h => ⟨mem_univ _,h.2⟩
  have hi := (hc _ (hm ht)).comp hv.continuousWithinAt hm
  have eq (z : S × ℝ) (hz : z.1 ∈ e.target) (ht' : z.2 ∈ I) : w z = f (v z) := by
    exact hd _ _ _ ht' ((hσ z.1).trans (by rw [hmap,e.right_inv hz]))
  apply hi.congr_of_eventuallyEq _ (eq _ hx ht.2)
  filter_upwards [eventually_mem_nhdsWithin,
    ((continuousAt_fst (p := (x,t))).eventually (e.open_target.eventually_mem hx)).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
  exact eq z hz' hz.2

/-- Joint continuity up to the initial slice and compactness give
one initial upper bound at the same nearby time for all points. -/
theorem uniform_initial [CompactSpace S] {s T : ℝ} {w : S × ℝ → ℝ}
    (hc : ContinuousOn w (univ ×ˢ Ico s T)) (hst : s < T)
    {M : ℝ} (hM : ∀ x, w (x,s) < M) :
    ∀ᶠ t in 𝓝 s, t ∈ Ico s T → ∀ x, w (x,t) < M := by
  have hp : ∀ᶠ t in 𝓝 s, ∀ x ∈ (univ : Set S), t ∈ Ico s T → w (x,t) < M := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => t ∈ Ico s T → w (x,t) < M) ?_
    intro x _
    have h : ∀ᶠ q in 𝓝[univ ×ˢ Ico s T] (x,s), w q < M :=
      (hc (x,s) ⟨mem_univ _,le_rfl,hst⟩).tendsto.eventually (gt_mem_nhds (hM x))
    have h' := (continuous_swap.tendsto (s,x)).eventually (eventually_nhdsWithin_iff.mp h)
    exact h'.mono fun q hq ht => hq ⟨mem_univ _,ht⟩
  exact hp.mono fun _ h ht x => h x (mem_univ _) ht

end Descent

variable {S : ComplexManifold.{u}} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

theorem scalarHeat_translate {w : S.carrier × ℝ → ℝ} {s t C : ℝ} {y : S.carrier}
    (h : ScalarHeatPoint S C w y (s+t)) :
    ScalarHeatPoint S C (fun q => w (q.1,s+q.2)) y t := by
  obtain ⟨x,Γ,e,hx,hd,he⟩ := h
  let c := chartAt S.model x
  let B := fun z : S.model × ℝ => w (c.symm z.1,z.2)
  let a : S.model × ℝ := (0,s)
  let z := (c y,t)
  have ha : a + z = (c y,s+t) := Prod.ext (zero_add _) rfl
  have Eq : (fun p : S.model × ℝ => w (c.symm p.1,s+p.2)) = fun p => B (a+p) := by
    funext p
    simp [B,a]
  refine ⟨x,Γ,e,hx,?_⟩
  change ContDiffAt ℝ 2 (fun p : S.model × ℝ => w (c.symm p.1,s+p.2)) z ∧
    scalarHeatOperator Γ (fun p : S.model × ℝ => w (c.symm p.1,s+p.2)) z e ≤ C * w (y,s+t)
  rw [Eq]
  constructor
  · have h : ContDiffAt ℝ 2 B (a+z) := by rw [ha]; exact hd
    exact h.comp (f := fun p => a+p) z (contDiffAt_const.add contDiffAt_id)
  · change scalarHeatOperator Γ B (c y,s+t) e ≤ C * w (y,s+t) at he
    unfold scalarHeatOperator at he ⊢
    have hf (v : S.model) :
        fderiv ℝ (fun q => fderiv ℝ B (a+q) (v,0)) z =
          fderiv ℝ (fun q => fderiv ℝ B q (v,0)) (a+z) :=
      fderiv_comp_add_left (f := fun q => fderiv ℝ B q (v,0)) a
    simp only [fderiv_comp_add_left,hf,ha]
    exact he

variable [CompactSpace S.carrier]

/-- Extension of the heat estimate to a continuous initial slice
at an arbitrary real time. The scalar differential inequality is
assumed only for interior times. -/
theorem continuousScalarHeatEstimate {w : S.carrier × ℝ → ℝ} {s T C M : ℝ}
    (hc : ContinuousOn w (univ ×ˢ Ico s T)) (hM : ∀ x, w (x,s) ≤ M)
    (hp : ∀ y t, t ∈ Ioo s T → ScalarHeatPoint S C w y t)
    (x : S.carrier) (t : ℝ) (ht : t ∈ Ico s T) :
    w (x,t) ≤ M * Real.exp (C*(t-s)) := by
  rcases ht.1.eq_or_lt with he|hst
  · rw [← he,sub_self,mul_zero,Real.exp_zero,mul_one]
    exact hM x
  by_contra! hbad
  obtain ⟨m,hm,hm'⟩ := exists_between ((lt_div_iff₀ (Real.exp_pos _)).mpr hbad)
  have hin := uniform_initial hc (hst.trans ht.2) (fun y => (hM y).trans_lt hm)
  have hlim : Tendsto (fun r : ℝ => s+r) (𝓝[>] 0) (𝓝 s) := by
    simpa using ((continuous_const.add continuous_id).tendsto (0:ℝ)
      (f := fun r : ℝ => s+r)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  let F := fun r : ℝ => m * Real.exp (C*((t-s)-r))
  have hF : Continuous F := by unfold F; fun_prop
  have hF₀ : F 0 < w (x,t) := by
    unfold F
    rw [sub_zero]
    exact (lt_div_iff₀ (Real.exp_pos _)).mp hm'
  have near : ∀ᶠ r in 𝓝[>] 0, F r < w (x,t) :=
    ((hF.tendsto 0).eventually (gt_mem_nhds hF₀)).filter_mono nhdsWithin_le_nhds
  have hα : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := eventually_mem_nhdsWithin
  have hβ : ∀ᶠ r in 𝓝[>] (0:ℝ), r < t-s :=
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hst))
  obtain ⟨a,ha,ha',hin',hsmall⟩ :=
    (hα.and (hβ.and ((hlim.eventually hin).and near))).exists
  have ha0 : 0 < a := ha
  have hat : a < t-s := ha'
  have htime : s+a ∈ Ico s T := ⟨le_add_of_nonneg_right ha0.le,by linarith [ht.2]⟩
  apply (not_le.mpr hsmall)
  have hs := scalarHeatEstimate (S := S) (T := T-s) (C := C) (M := m)
    (b := fun p => w (p.1,s+p.2)) (fun y r h => scalarHeat_translate
      (hp y (s+r) ⟨by linarith [h.1],by linarith [h.2]⟩)) ha0
    (fun y => (hin' htime y).le) x hat.le (by linarith [ht.2])
  simpa only [add_sub_cancel,F] using hs

variable {D : Type*} [TopologicalSpace D] {π : D → S.carrier}

/-- Comparison on a covering space for equivariant data. Only
the scalar function must be constant on projection fibers. -/
theorem continuousHeatComparison (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {s T : ℝ} (f : D × ℝ → ℝ) (hc : ContinuousOn f (univ ×ˢ Ico s T))
    (hd : ∀ x y t, t ∈ Ico s T → π x = π y → f (x,t) = f (y,t))
    (h0 : ∀ x, f (x,s) ≤ 0)
    (hp : ∀ w : S.carrier × ℝ → ℝ, (∀ d t, t ∈ Ioo s T → w (π d,t) = f (d,t)) →
      ∀ y t, t ∈ Ioo s T → ScalarHeatPoint S 0 w y t) :
    ∀ x t, t ∈ Ioo s T → f (x,t) ≤ 0 := by
  obtain ⟨w,hw,he⟩ := descend_scalar hπ surj f hc hd
  intro x t ht
  have hz (y) : w (y,s) ≤ 0 := by
    obtain ⟨z,rfl⟩ := surj y
    rw [he z s ⟨le_rfl,ht.1.trans ht.2⟩]
    exact h0 z
  have ht' : t ∈ Ico s T := ⟨ht.1.le,ht.2⟩
  have h := continuousScalarHeatEstimate hw hz (hp w
    (fun d r h => he d r ⟨h.1.le,h.2⟩)) (π x) t ht'
  simpa only [he _ _ ht',zero_mul] using h

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
