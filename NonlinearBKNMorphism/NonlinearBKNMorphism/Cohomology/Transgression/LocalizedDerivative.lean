import NonlinearBKNMorphism.Cohomology.Transgression.PartitionDerivative
import NonlinearBKNMorphism.Cohomology.Transgression.ChartPushforward
import NonlinearBKNMorphism.Cohomology.Transgression.SliceDerivative

/-!
# The differential of a chart pushforward

Localize a form, multiply by the locally constant sign of the
orientation, and differentiate each vertical integral. All terms
are compactly supported, including those with differentiated weights.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)
    {l : ℕ} (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (a : Fin l → B)

def signedForm (i : Fin P.count) (t : B × V) :=
  P.orientation e O i t • P.localizedForm γ i t

def derivativeCoeff (u : Fin (l+1) → B) (i : Fin P.count) (t : B × V) :=
  relativeEval e u (extDeriv (P.signedForm e O γ i) t)

theorem signedForm_supported (i : Fin P.count) :
    HasCompactSupport (P.signedForm e O γ i) ∧
      tsupport (P.signedForm e O γ i) ⊆ (P.patch i).chart.target := by
  have he : tsupport (P.signedForm e O γ i) ⊆ tsupport (P.localizedForm γ i) :=
    closure_mono fun t ht => by
      intro hn
      apply ht
      rw [signedForm, hn, smul_zero]
  exact ⟨(P.localizedForm_supported γ i).1.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (P.localizedForm_supported γ i).2⟩

theorem derivativeCoeff_supported (u : Fin (l+1) → B) :
    P.Supported (P.derivativeCoeff e O γ u) := by
  intro i
  let H := P.signedForm e O γ i
  have he : tsupport (P.derivativeCoeff e O γ u i) ⊆ tsupport H := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro t ht
    by_contra hn
    have hz : extDeriv H t = 0 := by
      have h0 : H =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      rw [h0.extDeriv_eq,
        extDeriv, fderiv_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ (n := 2*k+l))
    exact ht (congrArg (relativeEval e u) hz)
  exact ⟨(P.signedForm_supported e O γ i).1.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (P.signedForm_supported e O γ i).2⟩

variable {P e O γ}

theorem Orients.signedForm_smooth (ho : P.Orients e O) (hg : P.RegularForm γ)
    (i : Fin P.count) (t : B × V) (hy : t.1 ∈ q.target) :
    ContDiffAt ℝ ∞ (P.signedForm e O γ i) t := by
  by_cases ht : t ∈ (P.patch i).chart.target
  · exact (ho.regular i t ht hy).smul (hg.localizedForm_smooth i).contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => ht ((P.signedForm_supported e O γ i).2 h)))

theorem Orients.derivativeCoeff_smooth (ho : P.Orients e O) (hg : P.RegularForm γ)
    (u : Fin (l+1) → B) : P.SmoothAbove (P.derivativeCoeff e O γ u) := by
  intro i t hy
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ (n := 2*k+l)
  have hd := L.contDiff.contDiffAt.comp t
    ((ho.signedForm_smooth hg i t hy).fderiv_right (m := ∞) (by simp))
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ
    (slots (fun j => (0,e j)) (fun i => (u i,0)))).contDiff.contDiffAt.comp t hd

theorem Orients.derivativeCoeff_eq (ho : P.Orients e O)
    (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (u : Fin (l+1) → B) (i : Fin P.count) (t : B × V)
    (ht : t ∈ (P.patch i).chart.target) (hy : t.1 ∈ q.target) :
    P.derivativeCoeff e O γ u i t =
      P.orientation e O i t * relativeEval e u (extDeriv (P.localizedForm γ i) t) := by
  have h : P.signedForm e O γ i =ᶠ[𝓝 t] P.orientation e O i t • P.localizedForm γ i := by
    filter_upwards [ho.locally_constant i ht hy] with z hz
    rw [signedForm, Pi.smul_apply,hz]
  rw [derivativeCoeff,h.extDeriv_eq,extDeriv_smul]
  rfl

variable [BorelSpace V] [ν.IsAddHaarMeasure]

/-- Differentiate the finite sum of localized fiber integrals. -/
theorem Orients.chartPush_derivative (ho : P.Orients e O) (hg : P.RegularForm γ)
    {y : B} (hy : y ∈ q.target) (u : Fin (l+1) → B) :
    extDeriv (P.chartPush e O γ) y u = P.integrate (P.derivativeCoeff e O γ u) y := by
  let F (a : Fin l → B) (i : Fin P.count) := slice ν (P.localize (P.formCoeff e O γ a) i)
  have he (a : Fin l → B) : (fun z => P.chartPush e O γ z a) =ᶠ[𝓝 y]
      fun z => ∑ i, F a i z := by
    filter_upwards [q.open_target.mem_nhds hy] with z hz
    exact ho.chartPush_apply a hg hz
  have hf (a : Fin l → B) (i : Fin P.count) : DifferentiableAt ℝ (F a i) y :=
    ((slice_smooth (ν := ν) ((P.localize_supported _ i).1) q.open_target
      ((ho.form_regular a hg).localize i)).contDiffAt
        (q.open_target.mem_nhds hy)).differentiableAt (by simp)
  rw [extDeriv_apply (((ho.chartPush_smooth hg).contDiffAt
    (q.open_target.mem_nhds hy)).differentiableAt (by simp))]
  have h (a : Fin l → B) (w : B) :
      fderiv ℝ (fun z => P.chartPush e O γ z a) y w = ∑ i, fderiv ℝ (F a i) y w := by
    rw [(he a).fderiv_eq, fderiv_fun_sum (fun i _ => hf a i),sum_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,h,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold integrate
  apply Finset.sum_congr rfl
  intro i _
  have he' (a : Fin l → B) :
      F a i = slice ν (fun t => relativeEval e a (P.signedForm e O γ i t)) := by
    unfold F
    congr 1
    funext t
    unfold relativeEval signedForm localizedForm localize formCoeff
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    exact mul_left_comm _ _ _
  simp_rw [he']
  exact (slice_extDeriv ν (⇑e) (P.signedForm_supported e O γ i).1
    q.open_target (ho.signedForm_smooth hg i) y hy u).symm

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

