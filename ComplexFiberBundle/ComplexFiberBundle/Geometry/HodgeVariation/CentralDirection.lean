import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicCorrection

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

namespace DiskMotion.LocalDirections

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}


variable [Fintype ι] [T2Space X]

theorem Trivial.coboundary (h : P.Trivial T u v) :
    D.tangentAtlas.delta h.diskCorrection =
      ∑ k, u k • D.cocycle (D.potential_is_primitive (P.a k)) := by
  apply Subtype.ext
  change D.tangentAtlas.coboundary h.diskCorrection = _
  apply D.cochain_ext
  intro i j z hz
  let x := (D.e i).symm z
  have hi := (D.e i).map_target (D.domain i hz.1)
  have hj : x ∈ (D.e j).source := hz.2.1
  have he : (D.e j).symm (D.w i j z) = x := (D.e j).left_inv hj
  have hw := mem_closedBall_zero_iff.mpr (D.overlap_inner i j hz).le
  rw [D.tangentAtlas.formula _ i j hz]
  change eval z (h.diskCorrection i) - D.g i j z * eval (D.w i j z) (h.diskCorrection j) = _
  rw [h.eval_diskCorrection i hz.1,h.eval_diskCorrection j hw,correction,correction,he,
    h.field_transform hi hj]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,smul_eq_mul]
  have hval (k : J) :
      D.tangentAtlas.get i j z (D.cocycle (D.potential_is_primitive (P.a k))).val =
        extend (D.potential (P.a k) i) z -
          D.g i j z * extend (D.potential (P.a k) j) (D.w i j z) :=
    D.difference_at _ hz
  simp only [hval,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  change _ - D.g i j z * P.field u v j x -
      (_ - D.g i j z * P.field u v j x) = _
  rw [sub_sub_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_left_comm _ _ _

theorem Trivial.direction_zero (h : P.Trivial T u v)
    (L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    u = 0 := by
  have he : L (0,u) = L (h.diskCorrection,0) := by
    rw [hL,hL]
    simp [h.coboundary]
  exact congrArg Prod.snd (L.injective he)

end DiskMotion.LocalDirections

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
