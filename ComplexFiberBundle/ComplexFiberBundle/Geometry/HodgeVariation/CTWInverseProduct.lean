import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {M W Y R : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The joint differential is invertible if the base projection is
submersive and the character readout is bijective on its kernel. -/
theorem coupled_bijective (p : Y →L[ℝ] M) (q : Y →L[ℝ] R) (e : W ≃L[ℝ] R)
    (hp : Function.Surjective p)
    (hi : ∀ v, p v = 0 → q v = 0 → v = 0)
    (hs : ∀ r, ∃ v, p v = 0 ∧ q v = r) :
    Function.Bijective (p.prod (e.symm.toContinuousLinearMap.comp q)) := by
  constructor
  · intro v w h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj
      (show (p v,e.symm (q v)) = (p w,e.symm (q w)) from h)
    apply sub_eq_zero.mp
    exact hi _ (by rw [map_sub,h₁,sub_self]) (by rw [map_sub,e.symm.injective h₂,sub_self])
  · rintro ⟨m,w⟩
    obtain ⟨y,hy⟩ := hp m
    obtain ⟨v,hv,hq⟩ := hs (e w - q y)
    refine ⟨v + y,Prod.ext ?_ ?_⟩
    · change p (v + y) = m
      rw [map_add,hv,zero_add,hy]
    · change e.symm (q (v + y)) = w
      rw [map_add,hq,sub_add_cancel,e.symm_apply_apply]

/-- Center the base chart at its actual value and invert the pair of
the Teichmüller and character readings. Both local inverse laws hold. -/
theorem inverse_product [FiniteDimensional ℝ Y] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ W] (p : Y → M) (q : Y → R) (e : W ≃L[ℝ] R) (y : Y)
    (hp : ContDiffAt ℝ ∞ p y) (hq : ContDiffAt ℝ ∞ q y) (hz : q y = 0)
    (ho : Function.Surjective (fderiv ℝ p y))
    (hi : ∀ v, fderiv ℝ p y v = 0 → fderiv ℝ q y v = 0 → v = 0)
    (hs : ∀ r, ∃ v, fderiv ℝ p y v = 0 ∧ fderiv ℝ q y v = r) :
    ∃ (T : M × W → Y) (d : (M × W) ≃L[ℝ] Y),
      T (0,0) = y ∧ ContDiffAt ℝ ∞ T (0,0) ∧ HasFDerivAt T d.toContinuousLinearMap (0,0) ∧
      (∀ᶠ z in 𝓝 (0,0), p (T z) = p y + z.1 ∧ q (T z) = e z.2) ∧
      (∀ᶠ x in 𝓝 y, T (p x - p y,e.symm (q x)) = x) ∧
      ∀ v, fderiv ℝ p y (d v) = v.1 ∧ fderiv ℝ q y (d v) = e v.2 := by
  let f := fun x => (p x - p y,e.symm (q x))
  let D := (fderiv ℝ p y).prod (e.symm.toContinuousLinearMap.comp (fderiv ℝ q y))
  let A := (LinearEquiv.ofBijective D.toLinearMap (coupled_bijective _ _ e ho hi hs)).toContinuousLinearEquiv
  have df : HasFDerivAt f A.toContinuousLinearMap y :=
    ((hp.differentiableAt (by simp)).hasFDerivAt.sub_const (p y)).prodMk
      (e.symm.hasFDerivAt.comp y (hq.differentiableAt (by simp)).hasFDerivAt)
  have h : ContDiffAt ℝ ∞ f y :=
    (hp.sub contDiffAt_const).prodMk (e.symm.contDiff.contDiffAt.comp y hq)
  have h₀ : f y = (0,0) := by simp [f,hz]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let T := h.localInverse df hn
  have hd := h.hasStrictFDerivAt df hn
  refine ⟨T,A.symm,?_,?_,?_,?_,hd.eventually_left_inverse,?_⟩
  · rw [← h₀]
    exact h.localInverse_apply_image df hn
  · rw [← h₀]
    exact h.to_localInverse df hn
  · rw [← h₀]
    exact hd.to_localInverse.hasFDerivAt
  · rw [← h₀]
    filter_upwards [hd.eventually_right_inverse] with z he
    have ht : (p (T z) - p y,e.symm (q (T z))) = z := he
    constructor
    · have h₁ : p (T z) - p y = z.1 := congrArg Prod.fst ht
      exact sub_eq_iff_eq_add'.mp h₁
    · exact e.symm_apply_eq.mp (congrArg Prod.snd ht)
  · intro v
    have hv : (fderiv ℝ p y (A.symm v),e.symm (fderiv ℝ q y (A.symm v))) = v :=
      A.apply_symm_apply v
    exact ⟨congrArg Prod.fst hv,e.symm_apply_eq.mp (congrArg Prod.snd hv)⟩

/-- Choose a Euclidean vertical model without replacing the norm
or the complex coordinates on the marked de Rham chart itself. -/
def euclideanFiber (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ _

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
