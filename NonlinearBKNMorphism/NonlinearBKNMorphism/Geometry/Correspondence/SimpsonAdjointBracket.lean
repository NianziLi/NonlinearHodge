import NonlinearBKNMorphism.Geometry.Correspondence.AdjointGauge
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HolomorphicReductionAction

/-! # Adjoint transport of the Simpson bracket

Differentiate conjugation equivariance of the inverse adjoint action in the
centred identity chart. The derivative has the negative Lie-bracket sign
on both sides.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.DifferentialGeometry.Lemma232 NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics
open scoped ContDiff Topology Manifold

namespace NonlinearBKNMorphism.Dolbeault
universe u

theorem localAd_bracket (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [FiniteDimensional ℂ G.model]
    (g : G.carrier) (u v : G.model) :
    localAd G g (algebraBracket (unitProduct G) u v) =
    algebraBracket (unitProduct G) (localAd G g u) (localAd G g v) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  rw [localAd_eq_adjointD]
  let L := adjointD G g
  let c := conjugationAt G g
  let F := fun z => adjointD G (fromCenter G 1 z)⁻¹
  have hc : HasFDerivAt c L 0 := (conjugation_diff G (holomorphic_product G) g).hasFDerivAt
  have hc0 : c 0 = 0 := by simp only [c,conjugationAt,fromCenter_zero,mul_one,
    mul_inv_cancel,centered_self]
  have ht : Tendsto (fun z => g * fromCenter G 1 z * g⁻¹) (𝓝 0) (𝓝 (g * 1 * g⁻¹)) :=
    (tendsto_const_nhds.mul (fromCenter_limit G 1)).mul tendsto_const_nhds
  rw [mul_one, mul_inv_cancel] at ht
  have he : (fun z => F (c z) (L v)) =ᶠ[𝓝 0] fun z => L (F z v) := by
    filter_upwards [near_source G 1 ht] with z hz
    simp only [F, L, c, conjugationAt, fromCenter_centered G 1 _ hz]
    change (adjointD G _).comp (adjointD G g) v = (adjointD G g).comp (adjointD G _) v
    rw [← adjointD_mul, ← adjointD_mul]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  let D := fderiv ℂ F 0
  let ev := ContinuousLinearMap.apply ℂ G.model (E' := G.model)
  have hf : HasFDerivAt F D 0 := (adjointD_inv_diff G).hasFDerivAt
  have hfc : HasFDerivAt F D (c 0) := by rw [hc0]; exact hf
  have ha : HasFDerivAt (fun z => F (c z) (L v)) ((ev (L v)).comp (D.comp L)) 0 :=
    (ev (L v)).hasFDerivAt.comp 0 (hfc.comp 0 hc)
  have hb : HasFDerivAt (fun z => L (F z v)) (L.comp ((ev v).comp D)) 0 :=
    L.hasFDerivAt.comp 0 ((ev v).hasFDerivAt.comp 0 hf)
  have h := DFunLike.congr_fun (ha.fderiv.symm.trans (he.fderiv_eq.trans hb.fderiv)) u
  change D (L u) (L v) = L (D u v) at h
  unfold D F at h
  rw [fderiv_adjointD_inv, fderiv_adjointD_inv, map_neg, neg_inj] at h
  exact h.symm

end NonlinearBKNMorphism.Dolbeault
