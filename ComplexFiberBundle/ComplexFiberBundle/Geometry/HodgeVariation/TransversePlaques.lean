import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace Isomonodromy
variable {D B W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of the base projection is surjective. A local
coordinate of the space of plaques has surjective derivative and
the two kernels are complementary. -/
def Transverse (p : D →L[ℝ] B) (q : D →L[ℝ] W) : Prop :=
  Function.Surjective p ∧ Function.Surjective q ∧ IsCompl p.ker q.ker

theorem Transverse.bijective {p : D →L[ℝ] B} {q : D →L[ℝ] W}
    (h : Transverse p q) : Function.Bijective (p.prod q) := by
  constructor
  · intro x y he
    have hp : p x = p y := congrArg Prod.fst he
    have hq : q x = q y := congrArg Prod.snd he
    have hk : x-y ∈ p.ker ⊓ q.ker := ⟨by change p (x-y) = 0; rw [map_sub,hp,sub_self],
      by change q (x-y) = 0; rw [map_sub,hq,sub_self]⟩
    rw [h.2.2.inf_eq_bot] at hk
    exact sub_eq_zero.mp hk
  rintro ⟨b,w⟩
  obtain ⟨x,hx⟩ := h.1 b
  obtain ⟨y,hy⟩ := h.2.1 w
  have hk : y-x ∈ p.ker ⊔ q.ker := by rw [h.2.2.sup_eq_top]; trivial
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hk
  have hh : x+u = y-v := by rw [eq_sub_iff_add_eq,add_assoc,he,add_sub_cancel]
  refine ⟨x+u,Prod.ext ?_ ?_⟩
  · change p (x+u) = b
    rw [map_add,show p u = 0 from hu,add_zero,hx]
  · change q (x+u) = w
    rw [hh,map_sub,show q v = 0 from hv,sub_zero,hy]

/-- Project along a smooth foliation to the fiber through a point.
This is local in both the base and the fiber directions. -/
theorem projection [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [FiniteDimensional ℝ W]
    {p : D → B} {q : D → W} {x : D}
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x)
    (ht : Transverse (fderiv ℝ p x) (fderiv ℝ q x)) :
    ∃ r : D → D, r x = x ∧ ContDiffAt ℝ ∞ r x ∧
      ∀ᶠ y in 𝓝 x, p (r y) = p x ∧ q (r y) = q y := by
  let : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  let f := fun y => (p y,q y)
  let e := (LinearEquiv.ofBijective ((fderiv ℝ p x).prod (fderiv ℝ q x)).toLinearMap
    ht.bijective).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : D →L[ℝ] B × W) x :=
    (hp.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hq.differentiableAt (by simp)).hasFDerivAt
  have hf : ContDiffAt ℝ ∞ f x := hp.prodMk hq
  let a := hf.toOpenPartialHomeomorph f hd (by simp)
  have ha : x ∈ a.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  let b := fun y => (p x,q y)
  have hb : ContDiffAt ℝ ∞ b x := contDiffAt_const.prodMk hq
  have hi : ContDiffAt ℝ ∞ a.symm (b x) := by
    have e' : a.symm (b x) = x := a.left_inv ha
    have hd' : HasFDerivAt a (e : D →L[ℝ] B × W) (a.symm (b x)) := by rw [e']; exact hd
    exact a.contDiffAt_symm (a.map_source ha) hd' (by rw [e']; exact hf)
  refine ⟨a.symm ∘ b,a.left_inv ha,hi.comp x hb,?_⟩
  have hm : b x ∈ a.target := a.map_source ha
  filter_upwards [hb.continuousAt (a.open_target.mem_nhds hm)] with y hy
  exact ⟨congrArg Prod.fst (a.right_inv hy),congrArg Prod.snd (a.right_inv hy)⟩

end Isomonodromy

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
