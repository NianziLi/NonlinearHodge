import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BoundedFamily
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BoundedEquation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Rescaling a coefficient along a complex line with smooth parameters -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault
open Filter Set Metric Topology
open scoped BoundedContinuousFunction ContDiff
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

namespace ParametricBar

def cutoff : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem cutoff_one {z : ℂ} (hz : ‖z‖ < 1) : cutoff z = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [mem_closedBall, cutoff] using hz.le)

theorem cutoff_support : Function.support (fun z => cutoff z) ⊆ closedBall 0 2 := by
  rw [cutoff.support_eq]
  exact ball_subset_closedBall

variable {A : E → B →L[ℂ] B} (hA : ContDiff ℝ ∞ A) (v : E)

include hA in
theorem family : SmoothFamily
    (fun q : ℂ × E × ℝ => fun z : ℂ =>
      cutoff (z + q.1) • q.2.2 • A (q.2.1 + q.2.2 • (z + q.1) • v)) :=
  smoothFamily_translate cutoff (fun q : ℂ × E × ℝ =>
    q.2.2 • A (q.2.1 + q.2.2 • q.1 • v))
    cutoff.contDiff cutoff_support (by fun_prop)

/-- The translated, cut off and rescaled coefficient as a bounded function. -/
def coeff (hA : ContDiff ℝ ∞ A) (v : E) (q : ℂ × E × ℝ) : ℂ →ᵇ (B →L[ℂ] B) :=
  (family hA v).lift q

@[simp] theorem coeff_apply (q : ℂ × E × ℝ) (z : ℂ) :
    coeff hA v q z = cutoff (z + q.1) • q.2.2 • A (q.2.1 + q.2.2 • (z + q.1) • v) := rfl

@[simp] theorem coeff_zero (h : ℂ) (p : E) : coeff hA v (h,p,0) = 0 := by
  ext z u
  simp

theorem coeff_translate (h : ℂ) (p : E) (r : ℝ) :
    coeff hA v (h,p,r) = translateBounded h (coeff hA v (0,p,r)) := by
  ext z u
  simp

theorem coeff_smooth [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (coeff hA v) :=
  (family hA v).contDiff_lift

theorem coeff_smooth_z (q : ℂ × E × ℝ) :
    ContDiff ℝ ∞ (fun z => coeff hA v q z) := by
  simp only [coeff_apply]
  have hc : ContDiff ℝ ∞ (fun z : ℂ => cutoff (z + q.1)) :=
    cutoff.contDiff.comp (contDiff_id.add contDiff_const)
  exact hc.smul (by fun_prop)

omit [IsScalarTower ℝ ℂ E] in
/-- Uniform control of the shifted point over the compact cutoff disk. -/
theorem near_disk {x : E} {P : E → Prop} (hp : ∀ᶠ p in 𝓝 x, P p) :
    ∀ᶠ q : E × ℝ in 𝓝 (x,0), ∀ z ∈ closedBall (0 : ℂ) 2, P (q.1 + q.2 • z • v) := by
  obtain ⟨s, hs, ho, hx⟩ := _root_.mem_nhds_iff.mp hp
  let shift := fun q : (E × ℝ) × ℂ => q.1.1 + q.1.2 • q.2 • v
  have hc : Continuous shift := by unfold shift; fun_prop
  have hi : {(x, (0 : ℝ))} ×ˢ closedBall (0 : ℂ) 2 ⊆ shift ⁻¹' s := by
    rintro ⟨p,z⟩ ⟨hp, _⟩
    change p = (x,0) at hp
    subst p
    simpa [shift] using hx
  obtain ⟨u,t,hu,_,hxs,hzt,hsu⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) (ho.preimage hc) hi
  filter_upwards [hu.mem_nhds (hxs (mem_singleton _))] with q hq z hz
  exact hs (hsu (show (q,z) ∈ u ×ˢ t from ⟨hq, hzt hz⟩))

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ B] in
theorem barD_eval {f : E → ℂ →ᵇ B} {p : E} (hf : DifferentiableAt ℝ f p) (w : E) (z : ℂ) :
    barD f p w z = barD (fun y => f y z) p w := by
  let L : (ℂ →ᵇ B) →L[ℝ] B := BoundedContinuousFunction.evalCLM ℝ z
  have he : fderiv ℝ (fun y => f y z) p = L.comp (fderiv ℝ f p) :=
    (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  rw [barD, barD, he]
  rfl

theorem barD_real_smul (c : ℝ) {g : E → B} {p : E} (hg : DifferentiableAt ℝ g p) (w : E) :
    barD (fun y => c • g y) p w = c • barD g p w := by
  let L : B →L[ℂ] B := c • ContinuousLinearMap.id ℂ B
  have he := barD_holomorphic_comp (g := L) L.differentiableAt hg w
  rw [L.fderiv] at he
  exact he

theorem coeff_bar [FiniteDimensional ℝ E] (q : ℂ × E × ℝ) (w : E)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 2, barD A (q.2.1 + q.2.2 • z • v) w = 0) :
    barD (fun p => coeff hA v (q.1,p,q.2.2)) q.2.1 w = 0 := by
  have hf : ContDiff ℝ ∞ (fun p => coeff hA v (q.1,p,q.2.2)) :=
    (coeff_smooth hA v).comp (by fun_prop)
  refine DFunLike.ext _ _ (fun z => ?_)
  rw [barD_eval (hf.differentiable (by simp) _)]
  let a := q.2.2 • (z + q.1) • v
  have h : DifferentiableAt ℝ (fun p => A (p + a)) q.2.1 :=
    (hA.differentiable (by simp) _).comp _ (differentiableAt_id.add_const a)
  change barD (fun p => cutoff (z + q.1) • q.2.2 • A (p + a)) q.2.1 w = 0
  have hs : DifferentiableAt ℝ (fun p => q.2.2 • A (p + a)) q.2.1 := h.const_smul q.2.2
  rw [barD_real_smul _ hs, barD_real_smul _ h]
  by_cases hz : z + q.1 ∈ closedBall (0 : ℂ) 2
  · have hj : HasFDerivAt (fun p => p + a) (ContinuousLinearMap.id ℂ E) q.2.1 :=
      (hasFDerivAt_id (𝕜 := ℂ) q.2.1).add_const a
    have ha := barD_comp_holomorphic (f := A) (g := fun p => p + a)
      (hA.differentiable (by simp) _) hj.differentiableAt w
    rw [hj.fderiv] at ha
    change barD (fun p => A (p + a)) q.2.1 w = barD A (q.2.1 + a) w at ha
    rw [ha, show barD A (q.2.1 + a) w = 0 from hw _ hz, smul_zero, smul_zero]
  · rw [show cutoff (z + q.1) = 0 from not_not.mp (fun hh => hz (cutoff_support hh)), zero_smul]

end ParametricBar
end NonlinearBKNMorphism.Dolbeault
