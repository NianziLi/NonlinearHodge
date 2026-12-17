import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNativeDifference

noncomputable section
namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.NativeReconstruction
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} (r : NativeReconstruction D x)

/-- Direct isometry on the intrinsic tangent, requiring no normalized
chart or auxiliary constant metric. -/
theorem twist_metric (h : IsHyperkahlerTangent D x r.A r.B r.metric)
    (v w : NativeVertical D x) :
    r.metric (HitchinTwist.twist r.A r.B v)
      (HitchinTwist.twist r.A r.B w) = r.metric v w := by
  have hs : r.metric v (r.A (r.B w)) = -r.metric (r.A (r.B v)) w := by
    have he := h.AB_orthogonal v (r.A (r.B w))
    rw [h.AB_square,← neg_one_smul ℝ w,h.smul_right,neg_one_mul] at he
    exact he.symm
  change r.metric ((Real.sqrt 2)⁻¹ • (v + r.A (r.B v)))
    ((Real.sqrt 2)⁻¹ • (w + r.A (r.B w))) = _
  rw [h.smul_left,h.smul_right,h.add_left,h.add_right,h.add_right,hs,
    h.AB_orthogonal,← mul_assoc,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The two equations for real lifts, expressed on the native tangent
sequence. The second uses GM minus the symplectic lift. -/
def JointEquations : Prop :=
  (∀ μ : S.model, Splittings.difference (nativeHolPart D x r.gm) r.gm μ =
    Complex.I • r.A (verticalHiggs D x μ)) ∧
  (∀ μ : S.model, Splittings.difference r.symplectic r.gm μ =
    (2 : ℝ) • (verticalHiggs D x μ - r.A (r.B (verticalHiggs D x μ))))

/-- The joint-moduli equations imply all the reciprocal identities
directly. No extension of the quotient map off the solution locus
or smooth family of gauge parameters enters the proof. -/
theorem laws_iff_joint
    (h : IsHyperkahlerTangent D x r.A r.B r.metric)
    (hb : ∀ v, r.B v = Complex.I • v) :
    r.Laws ↔ r.JointEquations := by
  refine ⟨fun hr => ⟨hr.dbar,hr.gm_difference⟩,?_⟩
  rintro ⟨hd,hp⟩
  have hc : Splittings.difference r.symplectic r.gm = r.correction := by
    apply LinearMap.ext
    intro μ
    exact (hp μ).trans (HitchinTwist.two_sqrt_mul_inverse r.A r.B _).symm
  have hg : r.gm = Splittings.translate r.symplectic r.correction := by
    rw [← hc]
    exact (Splittings.translate_difference _ _).symm
  refine ⟨h,hb,HitchinTwist.twist_intertwines r.A r.B h.A_square h.B_square
    h.anticommute,r.twist_metric h,hd,?_,?_,?_,hg⟩
  · intro μ
    erw [hd,← hb,← hb,h.anticommute,neg_neg,h.B_square,map_neg,h.A_square,neg_neg]
  · intro μ
    erw [hc]
    change verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ •
      HitchinTwist.twist r.A r.B ((2 * Real.sqrt 2) •
        HitchinTwist.inverse r.A r.B (verticalHiggs D x μ))
    rw [map_smul,inv_smul_smul₀ (by positivity : (2:ℝ) * Real.sqrt 2 ≠ 0),
      HitchinTwist.twist_inverse r.A r.B h.A_square h.B_square h.anticommute]
  · erw [hg,← Splittings.translate_add,neg_add_cancel,Splittings.translate_zero]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.NativeReconstruction
end
