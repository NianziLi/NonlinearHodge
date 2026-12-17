import ComplexFiberBundle.Geometry.PeriodMaps.FlatSpecialization

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

theorem analytic_unit {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ChartedSpace E S] {s : S}
    {a : AnalyticStalk E s} (ha : analyticValue E s a ≠ 0) : IsUnit a := by
  obtain ⟨u,hu⟩ := (analyticCoordinates E s).representative a
  change (↑u : Germ (𝓝 s) ℂ) = a.val at hu
  have hd : analyticGerms E s ↑u := hu.symm ▸ a.property
  have hn : u s ≠ 0 := by rw [← analyticValue_rep hu.symm]; exact ha
  have h := (analyticGerms_iff E s u).mp hd
  have he := h.self_of_nhds.continuousAt.eventually_ne hn
  let b : AnalyticStalk E s :=
    ⟨↑(fun x => (u x)⁻¹),(analyticGerms_iff E s _).mpr
      ((h.and he).mono fun x h =>
        (contMDiffAt_iff_contDiffAt.mpr (show ContDiffAt ℂ ⊤ (fun z : ℂ => z⁻¹) (u x) from
          contDiffAt_id.inv h.2)).comp x h.1)⟩
  apply isUnit_iff_exists_inv.mpr
  refine ⟨b,Subtype.ext ?_⟩
  change a.val * ↑(fun x => (u x)⁻¹) = (1 : Germ (𝓝 s) ℂ)
  rw [← hu]
  change (↑(fun x => u x * (u x)⁻¹) : Germ (𝓝 s) ℂ) = ↑(fun _ : S => (1 : ℂ))
  exact Germ.coe_eq.mpr (he.mono fun _ hx => mul_inv_cancel₀ hx)

section MatrixCriterion

variable {R M H I J : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup H] [Module ℂ H] [Fintype I] [Fintype J]
  {σ : R →+* ℂ} (f : M →ₛₗ[σ] H) (z : I → M)

def coordMatrix (b : Module.Basis J R M) (z : I → M) : Matrix J I R :=
  fun i j => b.equivFun (z j) i

theorem matrix_formula (b : Module.Basis J R M) (a : I → R) :
    (coordMatrix b z).mulVec a = b.equivFun (∑ j, a j • z j) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,coordMatrix,mul_comm]

theorem coord_image (b : Module.Basis J R M) (a : I → ℂ) :
    ∑ i, (((coordMatrix b z).map σ).mulVec a i) • f (b i) =
      ∑ j, a j • f (z j) := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h : (∑ i, σ (b.equivFun (z j) i) • f (b i)) = f (z j) := by
    simpa only [map_sum,map_smulₛₗ] using congrArg f (b.sum_equivFun (z j))
  rw [← h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (σ (b.equivFun (z j) i) * a j) • f (b i) = _
  rw [mul_comm,mul_smul]

theorem coord_injective (h : Function.Injective (fun a : I → ℂ => ∑ i, a i • f (z i)))
    (b : Module.Basis J R M) :
    Function.Injective ((coordMatrix b z).map σ).mulVec := by
  intro u v he
  apply h
  dsimp only
  rw [← coord_image f z b,← coord_image f z b,he]

theorem square_frame (units : ∀ a, σ a ≠ 0 → IsUnit a)
    (h : Function.Injective (fun a : I → ℂ => ∑ i, a i • f (z i)))
    (b : Module.Basis I R M) :
    Function.Bijective (fun a : I → R => ∑ i, a i • z i) := by
  classical
  let A := coordMatrix b z
  have hi : IsUnit (σ.mapMatrix A) :=
    Matrix.mulVec_injective_iff_isUnit.mp (coord_injective f z h b)
  have hu : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det A).mpr
    apply units
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hi).ne_zero
  have ht : Function.Bijective A.mulVec :=
    ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  have he : (fun a : I → R => ∑ i, a i • z i) = b.equivFun.symm ∘ A.mulVec := by
    funext a
    rw [Function.comp_apply,show A.mulVec a = _ from matrix_formula z b a,
      LinearEquiv.symm_apply_apply]
  rw [he]
  exact b.equivFun.symm.bijective.comp ht

theorem lift_frame (units : ∀ a, σ a ≠ 0 → IsUnit a)
    (h : Function.Bijective (fun a : I → ℂ => ∑ i, a i • f (z i)))
    (hf : ∃ n : ℕ, n ≤ Module.finrank ℂ H ∧ Nonempty (M ≃ₗ[R] (Fin n → R))) :
    Function.Bijective (fun a : I → R => ∑ i, a i • z i) := by
  obtain ⟨n,hn,⟨e⟩⟩ := hf
  let b := Module.Basis.ofEquivFun e
  let L : (I → ℂ) ≃ₗ[ℂ] H := LinearEquiv.ofBijective
    (MovingData.combineSection (fun i => f (z i))) h
  have hi : Function.Injective ((coordMatrix b z).map σ).mulVecLin :=
    coord_injective f z h.injective b
  have hd : Fintype.card I ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  have he : Module.finrank ℂ H = Fintype.card I := by
    rw [← L.finrank_eq]
    simp
  rw [he] at hn
  let u : I ≃ Fin n := Fintype.equivOfCardEq (by simp [le_antisymm hd hn])
  exact square_frame f z units h.injective (b.reindex u.symm)
end MatrixCriterion

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
