import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatShiftedControl

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
    [T2Space S] [BorelSpace S] {ν : Measure S} [IsFiniteMeasure ν] {e q : S × ℝ → ℝ}

private lemma intSlab {f : S × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ Ioi 0)) (a b : ℝ) (ha : 0 < a) :
    Integrable f (ν.prod (volume.restrict (Ioo a b))) := by
  have h : IntegrableOn f (univ ×ˢ Icc a b) (ν.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
      (hf.mono fun z hz => ⟨hz.1,ha.trans_le hz.2.1⟩)
  have h' : IntegrableOn f (univ ×ˢ Ioo a b) (ν.prod volume) :=
    h.mono_set (fun z hz => ⟨hz.1,hz.2.1.le,hz.2.2.le⟩)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h'

private lemma intSlice {f : S × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ Ioi 0)) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => f (x,a)) ν := by
  rw [← integrableOn_univ]
  exact ContinuousOn.integrableOn_compact isCompact_univ
    (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _,ha⟩)

/-- On a compact base, the integrated time variation determines the
full dissipation law on each positive slab. -/
theorem dissipation_of_variation
    (pe : ∀ z, 0 ≤ e z) (pq : ∀ z, 0 ≤ q z)
    (he : ContinuousOn e (univ ×ˢ Ioi 0)) (hq : ContinuousOn q (univ ×ˢ Ioi 0))
    (hd : ContinuousOn (fun z : S × ℝ => deriv (fun r => e (z.1,r)) z.2) (univ ×ˢ Ioi 0))
    (hdt : ∀ x t, 0 < t → DifferentiableAt ℝ (fun r => e (x,r)) t)
    (hbal : ∀ t, 0 < t → (∫ x, deriv (fun r => e (x,r)) t ∂ν) =
      -2 * ∫ x, q (x,t) ∂ν) : Dissipation ν e q := by
  refine ⟨pe,pq,fun a b ha _ => ⟨intSlab he a b ha,intSlab hq a b ha⟩,?_⟩
  intro a b ha hab
  let F := fun z : S × ℝ => deriv (fun r => e (z.1,r)) z.2
  have hf : Integrable F (ν.prod (volume.restrict (Ioo a b))) := intSlab hd a b ha
  have ht (x : S) : (∫ t in Ioo a b, F (x,t)) = e (x,b) - e (x,a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => e (x,t))
    · intro t ht
      rw [uIcc_of_le hab.le] at ht
      exact (hdt x t (ha.trans_le ht.1)).hasDerivAt
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      exact ContinuousOn.integrableOn_compact isCompact_Icc
        (hd.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ h => ⟨mem_univ _, ha.trans_le h.1⟩)
  have heq : (∫ z, F z ∂(ν.prod (volume.restrict (Ioo a b)))) =
      baseEnergy ν e b - baseEnergy ν e a := by
    rw [integral_prod F hf]
    simp_rw [ht]
    exact integral_sub (intSlice he (ha.trans hab)) (intSlice he ha)
  have hw : (∫ z, F z ∂(ν.prod (volume.restrict (Ioo a b)))) =
      -2 * ∫ z, q z ∂(ν.prod (volume.restrict (Ioo a b))) := by
    rw [integral_prod_symm F hf,integral_prod_symm q (intSlab hq a b ha),← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t h => hbal t (ha.trans h.1)
  linarith [heq.symm.trans hw]

private lemma timePatch {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 1 < r ∧ t - r ∈ Ioo (-1:ℝ) 1 := by
  by_cases h : 1 < t
  · exact ⟨t,h,by simp⟩
  · exact ⟨1+t/2,by linarith,by constructor <;> linarith⟩

omit [CompactSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S] in
private lemma unshiftContinuous {f : S × ℝ → ℝ}
    (hf : ∀ r : ℝ, 1 < r →
        ContinuousOn (fun z : S × ℝ => f (z.1,z.2+r)) (univ ×ˢ Ioo (-1:ℝ) 1)) :
    ContinuousOn f (univ ×ˢ Ioi 0) := by
  rintro ⟨x,t⟩ ht
  obtain ⟨r,hr,htr⟩ := timePatch (t := t) ht.2
  have h := (hf r hr).continuousAt (x := (x,t-r))
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,htr⟩)
  have hc : ContinuousAt (fun z : S × ℝ => (z.1,z.2-r)) (x,t) := by fun_prop
  have h' := h.comp (x := (x,t)) (f := fun z : S × ℝ => (z.1,z.2-r)) hc
  simpa [Function.comp_def] using h'.continuousWithinAt (s := univ ×ˢ Ioi 0)

theorem dissipation_of_windows
    (pe : ∀ z, 0 ≤ e z) (pq : ∀ z, 0 ≤ q z)
    (H : ∀ r : ℝ, 1 < r →
      ContinuousOn (fun z : S × ℝ => e (z.1,z.2+r)) (univ ×ˢ Ioo (-1:ℝ) 1) ∧
      ContinuousOn (fun z : S × ℝ => q (z.1,z.2+r)) (univ ×ˢ Ioo (-1:ℝ) 1) ∧
      ContinuousOn (fun p : S × ℝ => deriv (fun s => e (p.1,s+r)) p.2)
        (univ ×ˢ Ioo (-1:ℝ) 1) ∧
      (∀ x t, t ∈ Ioo (-1:ℝ) 1 → DifferentiableAt ℝ (fun s => e (x,s+r)) t) ∧
      ∀ t ∈ Ioo (-1:ℝ) 1, (∫ s, deriv (fun a => e (s,a+r)) t ∂ν) =
        -2 * (∫ s, q (s,t+r) ∂ν)) : Dissipation ν e q := by
  have hd (x : S) (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (fun s => e (x,s)) t := by
    obtain ⟨r,hr,htr⟩ := timePatch ht
    have h₁ := (H r hr).2.2.2.1 x _ htr
    have h₂ : DifferentiableAt ℝ (fun s : ℝ => s-r) t := by fun_prop
    have h₃ := h₁.comp t h₂
    simpa [Function.comp_def] using h₃
  have heq (x : S) (r t : ℝ) (hr : 1 < r) (ht : t ∈ Ioo (-1:ℝ) 1) :
      deriv (fun a => e (x,a+r)) t = deriv (fun a => e (x,a)) (t+r) := by
    have h₁ := (hd x (t+r) (by linarith [ht.1])).hasDerivAt
    have h₂ := h₁.comp t ((hasDerivAt_id' t).add_const r)
    simpa [Function.comp_def] using h₂.deriv
  refine dissipation_of_variation pe pq (unshiftContinuous fun r hr => (H r hr).1)
    (unshiftContinuous fun r hr => (H r hr).2.1) ?_ hd ?_
  · apply unshiftContinuous
    intro r hr
    exact (H r hr).2.2.1.congr fun z hz => (heq z.1 r z.2 hr hz.2).symm
  · intro t ht
    obtain ⟨r,hr,htr⟩ := timePatch ht
    have h := (H r hr).2.2.2.2 (t-r) htr
    simp_rw [fun x => heq x r (t-r) hr htr, sub_add_cancel] at h
    exact h

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
