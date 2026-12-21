import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

private lemma apply_inverse {A : Bilinear n} (h : A.IsInvertible) (p : Coord n →L[ℝ] ℝ) :
    A (ContinuousLinearMap.inverse A p) = p := by
  obtain ⟨e,rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply p

/-- The gradient of the family is obtained by applying the inverse
of the two-form to the spatial differential composed with -J. -/
theorem smoothRealGradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (E × ℝ)} (hd : IsOpen D) {η : E → ℝ → Forms n Y}
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    {u : E → ℝ → Y → ℝ}
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => u q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) :
    ∃ W : E → ℝ → Patch n Y → Coord n → Coord n,
      (∀ b t, (b,t) ∈ D → PoissonFieldLaw (W b t)) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => W q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)) ∧
      ∀ b t, (b,t) ∈ D → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
        η b t c x (W b t c x) (Complex.I • v) = fderiv ℝ (u b t ∘ c.param) x v := by
  let J : Coord n →L[ℝ] Coord n :=
    (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  let i := ContinuousLinearMap.inr ℝ (E × ℝ) (Coord n)
  let U := fun (c : Patch n Y) (q : (E × ℝ) × Coord n) => u q.1.1 q.1.2 (c.param q.2)
  let W := fun b t (c : Patch n Y) x =>
    ContinuousLinearMap.inverse (η b t c x) ((fderiv ℝ (U c) ((b,t),x)).comp (i.comp (-J)))
  have hdiff (b t) (hb : (b,t) ∈ D) (c : Patch n Y) (x) (hx : x ∈ c.dom) :
      HasFDerivAt (u b t ∘ c.param) ((fderiv ℝ (U c) ((b,t),x)).comp i) x := by
    have hv : DifferentiableAt ℝ (U c) ((b,t),x) :=
      ((hu c).contDiffAt ((hd.prod c.openDom).mem_nhds ⟨hb,hx⟩)).differentiableAt (by simp)
    have hi : HasFDerivAt (fun y : Coord n => ((b,t),y)) i x :=
      (hasFDerivAt_const (𝕜 := ℝ) (x := x) (b,t)).prodMk (hasFDerivAt_id x)
    exact hv.hasFDerivAt.comp x hi
  have hp (b t) (hb : (b,t) ∈ D) (c : Patch n Y) (x) (hx : x ∈ c.dom) (v) :
      η b t c x (W b t c x) (Complex.I • v) = fderiv ℝ (u b t ∘ c.param) x v := by
    unfold W
    rw [apply_inverse (kahler_invertible (ho b t hb) c hx), (hdiff b t hb c x hx).fderiv]
    change fderiv ℝ (U c) ((b,t),x) (i (-(Complex.I • (Complex.I • v)))) = _
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rfl
  refine ⟨W,?_,?_,hp⟩
  · intro b t hb c d z g hz hw hg he
    let T := fderiv ℝ g z
    have hJ (v : Coord n) : T (Complex.I • v) = Complex.I • T v := by
      unfold T
      rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact map_smul (fderiv ℂ g z) Complex.I v
    have hT (a v : Coord n) :
        η b t c z a (Complex.I • v) = η b t d (g z) (T a) (Complex.I • T v) := by
      rw [(ho b t hb).2 c d z g hz hw hg he, ← hJ]
    have hi : Function.Injective T.toLinearMap := by
      intro a v hav
      change T a = T v at hav
      by_contra hne
      have h := (((ho b t hb).1 c).2.2 z hz).2.2.1 (a-v) (sub_ne_zero.mpr hne)
      rw [hT,map_sub T,hav,sub_self,map_zero] at h
      exact (lt_irrefl (0 : ℝ)) h
    have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hi
    have hchain : HasFDerivAt (u b t ∘ c.param)
        ((fderiv ℝ (u b t ∘ d.param) (g z)).comp T) z := by
      have h := (hdiff b t hb d (g z) hw).differentiableAt.hasFDerivAt
      apply (h.comp z (hg.restrictScalars ℝ).hasFDerivAt).congr_of_eventuallyEq
      filter_upwards [he] with x hx
      exact congrArg (u b t) hx
    have heq (v : Coord n) :
        η b t d (g z) (T (W b t c z)) (Complex.I • v) =
        η b t d (g z) (W b t d (g z)) (Complex.I • v) := by
      obtain ⟨a,rfl⟩ := hsurj v
      rw [← hT,hp b t hb c z hz,hp b t hb d (g z) hw,hchain.fderiv]
      rfl
    change T (W b t c z) = W b t d (g z)
    by_contra hne
    have h := (((ho b t hb).1 d).2.2 (g z) hw).2.2.1
      (T (W b t c z) - W b t d (g z)) (sub_ne_zero.mpr hne)
    rw [map_sub,sub_apply,heq,sub_self] at h
    exact (lt_irrefl (0 : ℝ)) h
  · intro c q hq
    have hn := (hd.prod c.openDom).mem_nhds hq
    have hv : ContDiffAt ℝ ∞ (fderiv ℝ (U c)) q :=
      ((hu c).contDiffAt hn).fderiv_right (by simp)
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (η q.1.1 q.1.2 c q.2) :=
      (kahler_invertible (ho q.1.1 q.1.2 hq.1) c hq.2).contDiffAt_map_inverse
    exact ((hi.comp q ((hs c).contDiffAt hn)).clm_apply
      (hv.clm_comp (contDiffAt_const (c := i.comp (-J))))).contDiffWithinAt

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
