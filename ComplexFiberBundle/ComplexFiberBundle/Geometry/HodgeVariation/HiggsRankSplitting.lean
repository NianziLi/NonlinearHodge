import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
open Set Filter Metric Module
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {S : Set E} {f : E → F} {x : E}

def opRank (L : E →L[ℝ] F) := finrank ℝ (LinearMap.range L.toLinearMap)

omit [FiniteDimensional ℝ E] in
theorem maximal_derivative (f : E → F) (hs : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S, opRank (fderiv ℝ f x) ≤ opRank (fderiv ℝ f a) := by
  let r := fun x => opRank (fderiv ℝ f x)
  have hf : (r '' S).Finite := by
    refine (Set.finite_Iic (finrank ℝ F)).subset ?_
    rintro _ ⟨x,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := Set.exists_max_image _ id hf (hs.image r)
  exact ⟨x,hx,fun y hy => h _ ⟨y,hy,rfl⟩⟩

omit [FiniteDimensional ℝ E] in
theorem partial_inverse (L : E →L[ℝ] F) :
    ∃ B : F →L[ℝ] E, ∀ z, L (B (L z)) = L z := by
  let A := L.toLinearMap
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨I,hI⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨(R.comp I).toContinuousLinearMap,?_⟩
  intro z
  let v := A.rangeRestrict z
  have hi : I (L z) = v := DFunLike.congr_fun hI v
  change L (R (I (L z))) = _
  rw [hi]
  exact congrArg Subtype.val (show A.rangeRestrict (R v) = v from DFunLike.congr_fun hR v)

omit [FiniteDimensional ℝ F] in
theorem projected_kernel {L T : E →L[ℝ] F} {P : F →L[ℝ] F}
    (h : opRank T ≤ opRank L) (he : P.comp T = L)
    (v : E) (hv : L v = 0) : T v = 0 := by
  have hs : LinearMap.ker T.toLinearMap ≤ LinearMap.ker L.toLinearMap := by
    intro z hz
    change T z = 0 at hz
    change L z = 0
    rw [← he,ContinuousLinearMap.comp_apply,hz,map_zero]
  have heq : LinearMap.ker T.toLinearMap = LinearMap.ker L.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le hs
    have h₁ := T.toLinearMap.finrank_range_add_finrank_ker
    have h₂ := L.toLinearMap.finrank_range_add_finrank_ker
    unfold opRank at h
    omega
  exact show v ∈ LinearMap.ker T.toLinearMap from heq.symm ▸
    (show v ∈ LinearMap.ker L.toLinearMap from hv)

omit [FiniteDimensional ℝ F] in
theorem rank_right (L : E →L[ℝ] F) (D : E →L[ℝ] E) :
    opRank (L.comp D) ≤ opRank L := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨D x,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
