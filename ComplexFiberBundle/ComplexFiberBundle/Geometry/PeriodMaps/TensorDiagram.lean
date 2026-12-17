import ComplexFiberBundle.Geometry.PeriodMaps.CechScalarExtensionProductCharts

noncomputable section
open Filter Topology TensorProduct
open scoped Manifold TensorProduct
namespace ComplexFiberBundle.Geometry.PeriodMaps.TensorDiagram
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
  {C : Type*} [TopologicalSpace C] [CompactSpace C] [RegularSpace C]
  {s : S} {t : T}
  {L L' H H' : Type*} [AddCommGroup L] [AddCommGroup L'] [AddCommGroup H] [AddCommGroup H']

/-- Coefficient extension transported through the two comparison maps. -/
def eta [Module (AnalyticStalk E s) H]
    (z : L ≃ₗ[ℤ] CechZ C s) (o : H ≃ₗ[AnalyticStalk E s] CechO E C s) :
    AnalyticStalk E s ⊗[ℤ] L ≃ₗ[AnalyticStalk E s] H :=
  (z.baseChange ℤ _ _ _).trans ((coefficientIso E C s).trans o.symm)

/-- The integral comparison preserves coefficients under pullback. -/
def iota (z : L ≃ₗ[ℤ] CechZ C s) (z' : L' ≃ₗ[ℤ] CechZ C t) : L ≃ₗ[ℤ] L' :=
  z.trans ((integralBaseIso C s t).trans z'.symm)

/-- Comparison for analytic coefficients after extending scalars. -/
def beta [Module (AnalyticStalk E s) H] [Module (AnalyticStalk F t) H']
    [Algebra (AnalyticStalk E s) (AnalyticStalk F t)]
    (o : H ≃ₗ[AnalyticStalk E s] CechO E C s) (o' : H' ≃ₗ[AnalyticStalk F t] CechO F C t) :
    AnalyticStalk F t ⊗[AnalyticStalk E s] H ≃ₗ[AnalyticStalk F t] H' :=
  (o.baseChange _ _ _ _).trans ((holBaseIso E F C s t).trans o'.symm)

theorem eta_tmul [Module (AnalyticStalk E s) H]
    (z : L ≃ₗ[ℤ] CechZ C s) (o : H ≃ₗ[AnalyticStalk E s] CechO E C s)
    (a : AnalyticStalk E s) (x : L) :
    eta z o (a ⊗ₜ[ℤ] x) =
      a • o.symm (holClass E C s (productCechPull (C := C) id continuous_id
        (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) s (z x))) := by
  rw [eta, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    coefficientIso_tmul, map_smul]

theorem iota_apply (g : T → S) (hg : Continuous g) (t : T)
    (z : L ≃ₗ[ℤ] CechZ C (g t)) (z' : L' ≃ₗ[ℤ] CechZ C t) (x : L) :
    iota z z' x =
      z'.symm (productCechPull (C := C) g hg (AddMonoidHom.id ℤ)
        (pullsIntegerGerms g hg) t (z x)) := by
  rw [iota, LinearEquiv.trans_apply, LinearEquiv.trans_apply, integralBaseIso_apply C g hg]

theorem beta_tmul (g : T → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T)
    [Module (AnalyticStalk E (g t)) H] [Module (AnalyticStalk F t) H']
    (o : H ≃ₗ[AnalyticStalk E (g t)] CechO E C (g t))
    (o' : H' ≃ₗ[AnalyticStalk F t] CechO F C t)
    (a : AnalyticStalk F t) (x : H) :
    letI := (pullStalk E F g hg t).toAlgebra
    beta o o' (a ⊗ₜ[AnalyticStalk E (g t)] x) =
      a • o'.symm (holClass F C t (productCechPull (C := C) g hg.continuous
        (AddMonoidHom.id ℂ) (analytic_pull E F g hg) t (o x))) := by
  let _ := (pullStalk E F g hg t).toAlgebra
  rw [beta, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    holBaseIso_tmul E F C g hg, map_smul]

/-- The base change square commutes on the entire iterated tensor product. -/
theorem commutes [Module (AnalyticStalk E s) H] [Module (AnalyticStalk F t) H']
    [Algebra (AnalyticStalk E s) (AnalyticStalk F t)]
    (z : L ≃ₗ[ℤ] CechZ C s) (o : H ≃ₗ[AnalyticStalk E s] CechO E C s)
    (z' : L' ≃ₗ[ℤ] CechZ C t) (o' : H' ≃ₗ[AnalyticStalk F t] CechO F C t)
    (u : AnalyticStalk F t ⊗[AnalyticStalk E s] (AnalyticStalk E s ⊗[ℤ] L)) :
    beta o o' ((eta z o).baseChange _ _ _ _ u) =
      eta z' o' ((iota z z').baseChange ℤ _ _ _
        (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E s)
          (AnalyticStalk F t) (AnalyticStalk F t) L u)) := by
  induction u using TensorProduct.inductionOn with
  | add b c hb hc => simp only [map_add, hb, hc]
  | tmul b v =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | tmul a x =>
      have h := commutesCech E F C s t (b ⊗ₜ[AnalyticStalk E s] (a ⊗ₜ[ℤ] z x))
      simp only [LinearEquiv.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul] at h
      simp only [beta, eta, iota, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul, LinearEquiv.apply_symm_apply]
      exact congrArg o'.symm h

end ComplexFiberBundle.Geometry.PeriodMaps.TensorDiagram
end
