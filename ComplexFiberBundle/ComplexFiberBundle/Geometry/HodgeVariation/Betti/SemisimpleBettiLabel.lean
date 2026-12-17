import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiAtlas

/-! # A complex target for local Betti first integrals

At the center of a Betti patch, the inverse vertical derivative followed
by the reconstructed twist identifies the Betti coordinates with an
ordinary complex vector space of the fiber dimension.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

universe u v w

variable {S : ComplexManifold.{u}}

/-- The vertical kernel, regarded as a normed subspace of the total model. -/
def LabelModel (D : HiggsMorphisms.Object S) (x : D.total.carrier) : Submodule ℂ D.total.model :=
  LinearMap.ker (show D.total.model →ₗ[ℂ] S.model from
    TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x)

/-- The label manifold lies in the same universe as the total space. -/
def labelSpace (D : HiggsMorphisms.Object S) (x : D.total.carrier) : ComplexManifold.{u} where
  carrier := LabelModel D x
  model := LabelModel D x

theorem labelSpace_finrank (D : HiggsMorphisms.Object S) (x : D.total.carrier) :
    Module.finrank ℂ (labelSpace D x).model =
      Module.finrank ℂ D.total.model - Module.finrank ℂ S.model := by
  let p : D.total.model →ₗ[ℂ] S.model :=
    TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
  have hs : LinearMap.range p = ⊤ := LinearMap.range_eq_top.mpr (D.submersive x)
  have hr := p.finrank_range_add_finrank_ker
  rw [hs, finrank_top] at hr
  change Module.finrank ℂ (LinearMap.ker p) = _
  rw [← hr, Nat.add_sub_cancel_left]

variable {D : HiggsMorphisms.Object S} {ι : Type w}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The fixed linear change of Betti coordinates carries J to
multiplication by i on the complex label space. -/
theorem VariationAtlas.exists_label_equiv (a : VariationAtlas.{u,v,w} D ι)
    (P : BettiPatch D V) {x : D.total.carrier} (hc : a.CompatibleAt P x) :
    ∃ L : V ≃L[ℝ] (labelSpace D x).model, ∀ v, L (P.J v) = Complex.I • L v := by
  let d : (labelSpace D x).model →ₗ[ℝ] V :=
    (P.db x).toLinearMap.comp ((LabelModel D x).subtype.restrictScalars ℝ)
  have bij : Function.Bijective d := by
    obtain ⟨i, hi, ⟨c⟩⟩ := hc
    exact ⟨fun u v => P.db_injective c.mem u v, c.vertical_surjective⟩
  let e := LinearEquiv.ofBijective d bij
  let T : (labelSpace D x).model ≃ₗ[ℝ] (labelSpace D x).model := (a.laws x).twist
  letI : FiniteDimensional ℝ (labelSpace D x).model := FiniteDimensional.trans ℝ ℂ _
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective d bij.2
  refine ⟨(e.symm.trans T).toContinuousLinearEquiv, ?_⟩
  intro z
  obtain ⟨u, rfl⟩ := e.surjective z
  have he : e ((a.descend x).A u) = P.J (e u) := a.compatible_A P hc u
  change T (e.symm (P.J (e u))) = Complex.I • T (e.symm (e u))
  erw [← he, e.symm_apply_apply, e.symm_apply_apply]
  exact (a.laws x).twist_linear u

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
