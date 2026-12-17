import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

noncomputable section
open Set Function
open scoped InnerProductSpace
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E N V G H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Adding a finite-dimensional family of transverse directions preserves
closed range. -/
theorem isClosed_range_coprod [NormedSpace ℂ E] [FiniteDimensional ℂ H]
    (U : G →L[ℂ] E) (V : H →L[ℂ] E) (hU : IsClosed (Set.range U)) :
    IsClosed (Set.range (U.coprod V)) := by
  change IsClosed (↑(U.coprod V).range : Set E)
  rw [ContinuousLinearMap.range_coprod]
  exact Submodule.isClosed_sup_finiteDimensional U.range V.range hU

variable [InnerProductSpace ℂ E] [CompleteSpace E] [CompleteSpace N]

/-- Invert a surjection on the orthogonal complement of its kernel. -/
theorem hilbertRightInverse (D : E →L[ℂ] N) (hs : Surjective D) :
    ∃ R : N →L[ℂ] E, ∀ w, D (R w) = w := by
  let K := D.ker
  let P := Kᗮ
  have : CompleteSpace K := D.isClosed_ker.completeSpace_coe
  have : CompleteSpace P := K.isClosed_orthogonal.completeSpace_coe
  have hc : IsCompl K P := K.isCompl_orthogonal
  let T := D.comp P.subtypeL
  have hi : T.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : x.val ∈ K := hx
    have hz : x.val ∈ K ⊓ P := ⟨hx',x.property⟩
    rw [hc.inf_eq_bot] at hz
    exact Subtype.ext (show x.val = 0 from hz)
  have hr : T.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨x,rfl⟩ := hs w
    obtain ⟨a,b,ha,hb,rfl⟩ := K.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
    have ha' : D a = 0 := ha
    refine ⟨⟨b,hb⟩,?_⟩
    rw [map_add,ha',zero_add]
    rfl
  let e := ContinuousLinearEquiv.ofBijective T hi hr
  exact ⟨P.subtypeL.comp e.symm.toContinuousLinearMap, fun w => e.apply_symm_apply w⟩

/-- A parametrization of the kernel and a surjection out of a Hilbert
space give product coordinates with the prescribed two coordinate maps. -/
theorem splitSurjective [CompleteSpace V]
    (D : E →L[ℂ] N) (A : V →L[ℂ] E) (hs : Surjective D)
    (hi : Injective A) (hk : A.range = D.ker) :
    ∃ e : (V × N) ≃L[ℂ] E, (∀ v, e (v,0) = A v) ∧ (∀ v w, D (e (v,w)) = w) := by
  obtain ⟨R,hR⟩ := hilbertRightInverse D hs
  let T := A.coprod R
  have hA (v : V) : D (A v) = 0 := by
    have h : A v ∈ A.range := ⟨v,rfl⟩
    rwa [hk,LinearMap.mem_ker] at h
  have hT (p : V × N) : D (T p) = p.2 := by
    change D (A p.1 + R p.2) = p.2
    rw [map_add,hA,hR,zero_add]
  have inj : T.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    rintro ⟨v,w⟩ ⟨v',w'⟩ he
    have hw : w = w' := (hT (v,w)).symm.trans ((congrArg D he).trans (hT (v',w')))
    subst w'
    change A v + R w = A v' + R w at he
    rw [hi (add_right_cancel he)]
  have sur : T.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    have h : x - R (D x) ∈ A.range := by
      rw [hk]
      change D (x - R (D x)) = 0
      rw [map_sub,hR,sub_self]
    obtain ⟨v,hv⟩ := h
    refine ⟨(v,D x),?_⟩
    change A v + R (D x) = _
    change A v = x - R (D x) at hv
    rw [hv,sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective T inj sur,?_,fun v w => hT (v,w)⟩
  intro v
  change A v + R 0 = A v
  rw [map_zero,add_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
