import NonlinearBKNMorphism.Geometry.Coupling.Closed
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitivePoincare

/-!
# Closedness of contraction by the generator of a local family

Pull the two-form back to the product of time with the chart. Its exterior
derivative on one time vector and two space vectors is zero. Invariance
kills the time derivative of the spatial component, leaving symmetry of
the derivative of the contraction. No composition law in time is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Primitive

open Filter Coupling Bochner
open scoped ContDiff Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : E → TwoForm E} {Φ : ℝ × E → E} {η : E → E →L[ℝ] ℝ} {x : E}

/-- Insert a vector into the first slot of a two-form. -/
def insertVector (form : TwoForm E) (v : E) : E →L[ℝ] ℝ :=
  asOne.symm (form.curryLeft v)

theorem insertVector_apply (form : TwoForm E) (u v : E) :
    insertVector form u v = form ![u, v] := by
  change asOne (insertVector form u) ![v] = form ![u, v]
  rw [insertVector, LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem time_deriv {t : ℝ} (h : DifferentiableAt ℝ Φ (t, x)) :
    deriv (fun s => Φ (s, x)) t = fderiv ℝ Φ (t, x) (1, 0) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp t ht).fderiv 1

private theorem space_deriv {t : ℝ} (h : DifferentiableAt ℝ Φ (t, x)) (v : E) :
    fderiv ℝ (fun y => Φ (t, y)) x v = fderiv ℝ Φ (t, x) (0, v) := by
  have hx := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x hx).fderiv v

private theorem insertion_smooth (hΦ : ContDiffAt ℝ ∞ Φ (0, x)) (hΩ : ContDiffAt ℝ ∞ Ω x)
    (hη : ∀ᶠ y in 𝓝 x, ∀ v, η y v = Ω y ![deriv (fun t => Φ (t, y)) 0, v]) :
    ContDiffAt ℝ ∞ η x := by
  let c : TwoForm E →L[ℝ] E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hc : ContDiffAt ℝ ∞ (fun y => (Ω y).curryLeft) x :=
    (show ContDiff ℝ ∞ c from ContinuousLinearMap.contDiff _).contDiffAt.comp x hΩ
  have hs : ContDiffAt ℝ ∞ (fun y : E => ((0 : ℝ), y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Φ (0, y) (1, 0)) x :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp x hs).clm_apply contDiffAt_const
  let L := (asOne (C := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hl : ContDiffAt ℝ ∞ (fun y => insertVector (Ω y) (fderiv ℝ Φ (0, y) (1, 0))) x :=
    L.contDiff.contDiffAt.comp x (hc.clm_apply hd)
  apply hl.congr_of_eventuallyEq
  have he := hs.continuousAt.eventually ((hΦ.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))
  filter_upwards [hη, he] with y hy hdy
  apply ContinuousLinearMap.ext
  intro v
  rw [hy, time_deriv hdy.differentiableAt_one, insertVector_apply]

/-- The mixed component of a closed form on time times space, when the
spatial components are stationary at the indicated point. -/
private theorem mixed_closed {W : ℝ × E → TwoForm (ℝ × E)}
    (hw : DifferentiableAt ℝ W (0, x)) (hc : extDeriv W (0, x) = 0)
    (hη : DifferentiableAt ℝ η x)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v, W (0, y) ![(1, 0), (0, v)] = η y v)
    (ht : ∀ u v : E, ∀ᶠ t : ℝ in 𝓝 0, W (t, x) ![(0, u), (0, v)] = W (0, x) ![(0, u), (0, v)])
    (u v : E) : fderiv ℝ η x u v = fderiv ℝ η x v u := by
  have hz : fderiv ℝ (fun z => W z ![(0, u), (0, v)]) (0, x) (1, 0) = 0 := by
    let L := ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ ![(0, u), (0, v)]
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const x (0 : ℝ))
    have hh : (L ∘ W) ∘ (fun t => (t, x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => L (W (0, x)) := ht u v
    have hc := (L.differentiableAt.comp (0, x) hw).hasFDerivAt.comp (0 : ℝ) h
    have hd := (hc.congr_of_eventuallyEq hh.symm).unique (hasFDerivAt_const _ _)
    exact DFunLike.congr_fun hd 1
  have he (a b : E) :
      fderiv ℝ (fun z => W z ![(1, 0), (0, b)]) (0, x) (0, a) = fderiv ℝ η x a b := by
    let L := ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ ![(1, 0), (0, b)]
    let M := ContinuousLinearMap.apply ℝ ℝ b
    have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have hh : (L ∘ W) ∘ (fun y => (0, y)) =ᶠ[𝓝 x] M ∘ η := hm.mono fun _ hy => hy b
    have hc := (L.differentiableAt.comp (0, x) hw).hasFDerivAt.comp x h
    have hd := (hc.congr_of_eventuallyEq hh.symm).unique (M.hasFDerivAt.comp x hη.hasFDerivAt)
    exact DFunLike.congr_fun hd a
  have h := extDeriv_constant_triple _ hw (1, 0) (0, u) (0, v)
  rw [hc, hz, he, he, zero_sub, neg_add_eq_sub] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Local form of the invariance argument, with the conclusion required
for each preferred chart in `ClosedOne`. -/
theorem invariant_contraction (hΦ : ContDiffAt ℝ ∞ Φ (0, x))
    (h0 : ∀ᶠ y in 𝓝 x, Φ (0, y) = y) (hΩ : ContDiffAt ℝ ∞ Ω x)
    (hc : extDeriv Ω x = 0)
    (hinv : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v, Ω (Φ (t, x))
      ![fderiv ℝ (fun y => Φ (t, y)) x u, fderiv ℝ (fun y => Φ (t, y)) x v] = Ω x ![u, v])
    (hη : ∀ᶠ y in 𝓝 x, ∀ v, η y v = Ω y ![deriv (fun t => Φ (t, y)) 0, v]) :
    ContDiffAt ℝ ∞ η x ∧ ∀ v w, fderiv ℝ η x v w = fderiv ℝ η x w v := by
  let W (z : ℝ × E) := (Ω (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)
  have hd : DifferentiableAt ℝ Ω (Φ (0, x)) := by
    rw [h0.self_of_nhds]
    exact hΩ.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ W (0, x) :=
    (hd.comp _ (hΦ.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
      ((hΦ.fderiv_right (m := 1) (by simp)).differentiableAt_one)
  have hclosed : extDeriv W (0, x) = 0 := by
    unfold W
    rw [extDeriv_pullback hd hΦ (by simp), h0.self_of_nhds, hc]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  have eval (t : ℝ) (y : E) (a b : ℝ × E) :
      W (t, y) ![a, b] = Ω (Φ (t, y)) ![fderiv ℝ Φ (t, y) a, fderiv ℝ Φ (t, y) b] := by
    change Ω _ (fderiv ℝ Φ (t, y) ∘ ![a, b]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have he : ∀ᶠ z in 𝓝 ((0 : ℝ), x), DifferentiableAt ℝ Φ z :=
    ((hΦ.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt_one
  have hs := insertion_smooth hΦ hΩ hη
  refine ⟨hs, mixed_closed hw hclosed (hs.differentiableAt (by simp)) ?_ ?_⟩
  · have hh : ContinuousAt (fun y : E => ((0 : ℝ), y)) x :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hη, hh.eventually he, h0.eventually_nhds] with y hy hdy hzero v
    have hid : (fun z => Φ (0, z)) =ᶠ[𝓝 y] id := hzero
    rw [eval, hy, time_deriv hdy, ← space_deriv hdy, hid.fderiv_eq, fderiv_id,
      ContinuousLinearMap.id_apply, hzero.self_of_nhds]
  · intro u v
    have hh : ContinuousAt (fun t : ℝ => (t, x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hfix : ∀ᶠ t in 𝓝 (0 : ℝ), W (t, x) ![(0, u), (0, v)] = Ω x ![u, v] := by
      filter_upwards [hinv, hh.eventually he] with t ht hd'
      rw [eval, ← space_deriv hd', ← space_deriv hd', ht]
    exact hfix.mono fun _ h => h.trans hfix.self_of_nhds.symm

/-- The contraction as a field of continuous real linear functionals. -/
def flowContraction (Φ : ℝ × E → E) (Ω : E → TwoForm E) (x : E) : E →L[ℝ] ℝ :=
  insertVector (Ω x) (deriv (fun t => Φ (t, x)) 0)

theorem flowContraction_apply (Φ : ℝ × E → E) (Ω : E → TwoForm E) (x v : E) :
    flowContraction Φ Ω x v = Ω x ![deriv (fun t => Φ (t, x)) 0, v] :=
  insertVector_apply _ _ _

theorem flowContraction_closed (hΦ : ContDiffAt ℝ ∞ Φ (0, x))
    (h0 : ∀ᶠ y in 𝓝 x, Φ (0, y) = y) (hΩ : ContDiffAt ℝ ∞ Ω x)
    (hc : extDeriv Ω x = 0)
    (hinv : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v, Ω (Φ (t, x))
      ![fderiv ℝ (fun y => Φ (t, y)) x u, fderiv ℝ (fun y => Φ (t, y)) x v] = Ω x ![u, v]) :
    ContDiffAt ℝ ∞ (flowContraction Φ Ω) x ∧
      ∀ v w, fderiv ℝ (flowContraction Φ Ω) x v w = fderiv ℝ (flowContraction Φ Ω) x w v :=
  invariant_contraction hΦ h0 hΩ hc hinv (Eventually.of_forall (flowContraction_apply Φ Ω))

/-- Being a contraction can be checked in a different family at each
point of each preferred chart. -/
theorem ClosedOne.of_invariant_contraction {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (α : M → E →L[ℝ] ℝ)
    (h : ∀ i z, z ∈ (chartAt E i).target →
      ∃ (Φ : ℝ × E → E) (Ω : E → TwoForm E),
        ContDiffAt ℝ ∞ Φ (0, z) ∧ (∀ᶠ y in 𝓝 z, Φ (0, y) = y) ∧
        ContDiffAt ℝ ∞ Ω z ∧ extDeriv Ω z = 0 ∧
        (∀ᶠ t : ℝ in 𝓝 0, ∀ u v, Ω (Φ (t, z))
          ![fderiv ℝ (fun y => Φ (t, y)) z u, fderiv ℝ (fun y => Φ (t, y)) z v] = Ω z ![u, v]) ∧
        (∀ᶠ y in 𝓝 z, ∀ v, plotOne α (chartAt E i).symm y v =
          Ω y ![deriv (fun t => Φ (t, y)) 0, v])) : ClosedOne α := by
  intro i z hz
  obtain ⟨Φ, Ω, hΦ, h0, hΩ, hc, hi, hα⟩ := h i z hz
  exact invariant_contraction hΦ h0 hΩ hc hi hα

end NonlinearBKNMorphism.Primitive
