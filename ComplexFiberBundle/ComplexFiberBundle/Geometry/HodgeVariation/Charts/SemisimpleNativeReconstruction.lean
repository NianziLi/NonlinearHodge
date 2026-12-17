import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleVariationDescent
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleVariationMetric
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleLocalTwist
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleNativeDbar
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleTwistingBundle

/-! # The two intrinsic reconstruction equations on the smooth locus

All operations in the conclusion are on the given tangent sequence.
The smooth-locus geometric hypotheses are in the local chart models.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3400000

universe u v w
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier}

namespace NativeReconstruction

variable (r : NativeReconstruction D x)

def correction : S.model →ₗ[ℝ] NativeVertical D x :=
  (2 * Real.sqrt 2) • ((HitchinTwist.inverse r.A r.B).comp
    (verticalHiggsLinear (D := D) (x := x)))

/-- Pointwise statements in the native tangent sequence. Smoothness
of families of horizontal lifts is treated separately. -/
structure Laws : Prop where
  tangent : IsHyperkahlerTangent D x r.A r.B r.metric
  dolbeault : ∀ v, r.B v = Complex.I • v
  intertwine : ∀ v, HitchinTwist.twist r.A r.B (r.A v) =
    r.B (HitchinTwist.twist r.A r.B v)
  isometric : ∀ v w, r.metric (HitchinTwist.twist r.A r.B v)
    (HitchinTwist.twist r.A r.B w) = r.metric v w
  dbar : ∀ μ, Splittings.difference (nativeHolPart D x r.gm) r.gm μ =
    Complex.I • r.A (verticalHiggs D x μ)
  recover_dbar : ∀ μ, verticalHiggs D x μ =
    -(Complex.I • r.A (Splittings.difference (nativeHolPart D x r.gm) r.gm μ))
  recover_higgs : ∀ μ, verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ •
    HitchinTwist.twist r.A r.B (Splittings.difference r.symplectic r.gm μ)
  recover_symplectic : r.symplectic = Splittings.translate r.gm (-r.correction)
  recover_gm : r.gm = Splittings.translate r.symplectic r.correction

namespace Laws

variable {r} (h : r.Laws)

def twist : NativeVertical D x ≃ₗ[ℝ] NativeVertical D x :=
  HitchinTwist.twistEquiv r.A r.B h.tangent.A_square h.tangent.B_square h.tangent.anticommute

theorem twist_effective :
    (r.A = r.B → h.twist = LinearEquiv.refl ℝ (NativeVertical D x)) ∧
    (Nontrivial (NativeVertical D x) → r.A ≠ r.B) :=
  twistEquiv_effective r.A r.B h.tangent.A_square h.tangent.B_square h.tangent.anticommute

theorem twist_linear (v : NativeVertical D x) : h.twist (r.A v) = Complex.I • h.twist v :=
  (h.intertwine v).trans (h.dolbeault _)

theorem twist_isometry (v w : NativeVertical D x) :
    r.metric (h.twist v) (h.twist w) = r.metric v w := h.isometric v w

include h in
/-- The inverse formula uses the same normalization as the energy form.
In particular, the sign is for the difference GM minus symplectic. -/
theorem gm_difference (μ : S.model) :
    Splittings.difference r.symplectic r.gm μ =
      (2 : ℝ) • (verticalHiggs D x μ - r.A (r.B (verticalHiggs D x μ))) := by
  erw [h.recover_gm,Splittings.difference_translate]
  exact HitchinTwist.two_sqrt_mul_inverse r.A r.B (verticalHiggs D x μ)

include h in
theorem equal_lifts_iff : r.gm = r.symplectic ↔ ∀ μ, verticalHiggs D x μ = 0 := by
  constructor
  · intro he μ
    have hz : Splittings.difference r.symplectic r.gm μ = 0 := by
      rw [he]
      apply Subtype.ext
      exact sub_self _
    erw [h.recover_higgs μ,hz,map_zero,smul_zero]
  · intro hz
    have hc : r.correction = 0 := by
      apply LinearMap.ext
      intro μ
      change (2 * Real.sqrt 2) • HitchinTwist.inverse r.A r.B (verticalHiggs D x μ) = 0
      rw [hz,map_zero,smul_zero]
    erw [h.recover_gm,hc,Splittings.translate_zero]

end Laws

end NativeReconstruction

theorem LocalVariation.laws (m : LocalVariation.{u,v} D x) : m.data.Laws := by
  have ht := localTwist_laws m.a m.hx m.model
  have hs : m.data.symplectic = Splittings.translate m.data.gm (-m.data.correction) := by
    unfold NativeReconstruction.correction
    rw [← neg_smul]
    exact m.symplectic_formula
  refine ⟨m.hyperkahler_tangent,m.complexB_apply,ht.2.2.2.1,ht.2.2.2.2,
    fun μ => native_dbar_lift_difference m.a m.hx m.model μ (m.frame_higgs μ),
    fun μ => native_dbar_recover m.a m.hx m.model μ (m.frame_higgs μ),
    (reconstructedSymplecticLift_spec m.a m.hx m.model m.flat m.frame_higgs).2.1,hs,?_⟩
  erw [hs,← Splittings.translate_add,add_neg_cancel,Splittings.translate_zero]

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

theorem VariationAtlas.laws (x : D.total.carrier) : (a.descend x).Laws := by
  obtain ⟨i,hx⟩ := a.covers x
  rw [a.descend_eq i hx]
  exact (a.chart i x hx).laws

/-- The local equations of the marked smooth-locus atlas determine a
unique family. It satisfies both twisted Simpson equations, including
the inverse identities, independently of any global product marking. -/
theorem theorem_6_32_semisimple_descent :
    ∃! r : ∀ x, NativeReconstruction D x, a.Solves r ∧ ∀ x, (r x).Laws :=
  ⟨a.descend,⟨a.solves,a.laws⟩,fun _ h => a.unique h.1⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
