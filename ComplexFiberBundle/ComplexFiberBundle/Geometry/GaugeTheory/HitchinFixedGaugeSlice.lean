import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFixedGaugeCovariance
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinThetaFiberRepresentative

/-! # The fixed-curve solution slice for the complex gauge action -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice.DolbeaultGaugeModel

variable {A H K Y E Q : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group Q]
  (M : DolbeaultGaugeModel A H K Y) (φ : K) (coordinates : E ≃L[ℂ] H × K)

/-- Realize the fixed-curve affine action in Hilbert coordinates. -/
def actInCoordinates (g : Aˣ) (z : E) : E :=
  coordinates.symm (fixedGaugeTransform M.connection M.higgs M.dbarZero φ g (coordinates z))

@[simp] theorem actInCoordinates_one (z : E) : M.actInCoordinates φ coordinates 1 z = z := by
  rw [actInCoordinates, fixedGaugeTransform_one _ _ _ _ _
    (fixedGauge_dbarZero_one M.connection M.dbarZero M.zeroLeibniz), coordinates.symm_apply_apply]

theorem actInCoordinates_mul (g h : Aˣ) (z : E) :
    M.actInCoordinates φ coordinates (g * h) z =
      M.actInCoordinates φ coordinates g (M.actInCoordinates φ coordinates h z) := by
  simp [actInCoordinates, fixedGaugeTransform_mul _ _ _ _ M.zeroLeibniz]

def Equation (z : E) : Y := fixedHiggsEquation M.dbar M.bracket φ (coordinates z)

theorem equation_actInCoordinates_iff (g : Aˣ) (z : E) :
    M.Equation φ coordinates (M.actInCoordinates φ coordinates g z) = 0 ↔
      M.Equation φ coordinates z = 0 := by
  simpa only [Equation, actInCoordinates, coordinates.apply_symm_apply] using
    M.fixedHiggsEquation_gauge_eq_zero_iff φ g (coordinates z)

@[simp] theorem equation_atZero (holomorphic : M.dbar φ = 0) : M.Equation φ coordinates 0 = 0 := by
  simp [Equation, fixedHiggsEquation, holomorphic]

/-- A represented gauge group acts on the fixed-curve solution set. -/
def representedSolutionAction (repr : Q →* Aˣ) :
    MulAction Q (Subtype fun z => M.Equation φ coordinates z = 0) where
  smul g z := ⟨M.actInCoordinates φ coordinates (repr g) z.val,
    (M.equation_actInCoordinates_iff φ coordinates _ _).2 z.property⟩
  one_smul z := by
    apply Subtype.ext
    change M.actInCoordinates φ coordinates (repr 1) z.val = z.val
    simp
  mul_smul g h z := by
    apply Subtype.ext
    change M.actInCoordinates φ coordinates (repr (g * h)) z.val =
      M.actInCoordinates φ coordinates (repr g) (M.actInCoordinates φ coordinates (repr h) z.val)
    rw [map_mul, M.actInCoordinates_mul]

section GaugeChart

variable [CompleteSpace A] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The bounded first variation acts through the infinitesimal
representation of the gauge algebra. -/
def gaugeInCoordinates (infinitesimal : G →L[ℂ] A) : G →L[ℂ] E :=
  coordinates.symm.toContinuousLinearMap.comp
    ((fixedGaugeLinearization M.higgs M.dbarZero φ).comp infinitesimal)

theorem actInCoordinates_contDiffAt
    {n : WithTop ℕ∞} (group : G → Aˣ) (start : group 0 = 1)
    (chartSmooth : ContDiffAt ℂ n (fun u => (group u : A)) 0) :
    ContDiffAt ℂ n (fun p : G × E => M.actInCoordinates φ coordinates (group p.1) p.2) 0 := by
  let args := (ContinuousLinearMap.id ℂ G).prodMap coordinates.toContinuousLinearMap
  have center : args 0 = (0,0) := map_zero _
  have h := fixedGaugeTransform_contDiffAt_parameter M.connection M.higgs M.dbarZero φ
    group start chartSmooth 0
  let transform : G × (H × K) → H × K := fun p =>
    fixedGaugeTransform M.connection M.higgs M.dbarZero φ (group p.1) p.2
  have h' : ContDiffAt ℂ n transform (args 0) := center.symm ▸ h
  have composed := h'.comp (0 : G × E) args.contDiff.contDiffAt
  have outer : ContDiffAt ℂ n coordinates.symm (transform (args 0)) :=
    coordinates.symm.contDiff.contDiffAt
  exact outer.comp (0 : G × E) composed

theorem actInCoordinates_hasFDerivAt
    (group : G → Aˣ) (start : group 0 = 1) (infinitesimal : G →L[ℂ] A)
    (chartDerivative : HasFDerivAt (fun u => (group u : A)) (-infinitesimal) 0) :
    HasFDerivAt (fun p : G × E => M.actInCoordinates φ coordinates (group p.1) p.2)
      ((M.gaugeInCoordinates φ coordinates infinitesimal).coprod (ContinuousLinearMap.id ℂ E)) 0 := by
  let args := (ContinuousLinearMap.id ℂ G).prodMap coordinates.toContinuousLinearMap
  have atOne := fixedGauge_dbarZero_one M.connection M.dbarZero M.zeroLeibniz
  have h := fixedGaugeTransform_hasFDerivAt_parameter M.connection M.higgs M.dbarZero φ
    group start infinitesimal chartDerivative atOne
  rw [← map_zero args] at h
  have inner := h.comp (0 : G × E) args.hasFDerivAt
  refine (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : G × E) inner).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change coordinates.symm (fixedGaugeLinearization M.higgs M.dbarZero φ (infinitesimal p.1) +
    coordinates p.2) = coordinates.symm (fixedGaugeLinearization M.higgs M.dbarZero φ
      (infinitesimal p.1)) + p.2
  rw [map_add, coordinates.symm_apply_apply]

/-- The gauge-direction derivative at the center is obtained by
restricting the full derivative to the first variable. -/
theorem actInCoordinates_hasFDerivAt_gauge
    (group : G → Aˣ) (start : group 0 = 1) (infinitesimal : G →L[ℂ] A)
    (chartDerivative : HasFDerivAt (fun u => (group u : A)) (-infinitesimal) 0) :
    HasFDerivAt (fun u : G => M.actInCoordinates φ coordinates (group u) 0)
      (M.gaugeInCoordinates φ coordinates infinitesimal) 0 := by
  let incl := ContinuousLinearMap.inl ℂ G E
  have h := M.actInCoordinates_hasFDerivAt φ coordinates group start infinitesimal chartDerivative
  rw [← map_zero incl] at h
  refine (h.comp (0 : G) incl.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  change M.gaugeInCoordinates φ coordinates infinitesimal u + 0 = _
  rw [add_zero]

end GaugeChart

section Hilbert

variable {L G : Type*} [NormedAddCommGroup L] [CompleteSpace L]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [CompleteSpace A]
  [InnerProductSpace ℂ L] [CompleteSpace Y]

/-- No separate action-derivative or equation-invariance premise is
needed for a represented gauge chart of the bounded Dolbeault model. -/
theorem exists_gaugeSolutionProduct
    (coordinates : L ≃L[ℂ] H × K)
    (B : HilbertDeformation (𝕜 := ℂ) G L Y)
    (holomorphic : M.dbar φ = 0)
    (group : G → Aˣ) (start : group 0 = 1) (infinitesimal : G →L[ℂ] A)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (chartSmooth : ContDiffAt ℂ n (fun u => (group u : A)) 0)
    (chartDerivative : HasFDerivAt (fun u => (group u : A)) (-infinitesimal) 0)
    (gauge_eq : B.gauge = M.gaugeInCoordinates φ coordinates infinitesimal)
    (residual_eq : B.residual =
      (fixedHiggsLinearization M.dbar M.bracket φ).comp coordinates.toContinuousLinearMap) :
    Nonempty (SolutionProduct n
      (fun p : G × L => M.actInCoordinates φ coordinates (group p.1) p.2)
      (fun z => M.Equation φ coordinates z = 0) 0 B.harmonicInclusion) := by
  refine exists_fixedHiggs_solutionProduct B M.dbar M.bracket φ holomorphic coordinates
    residual_eq hn _ (M.actInCoordinates_contDiffAt φ coordinates group start chartSmooth)
    ?_ (Filter.Eventually.of_forall fun p => M.equation_actInCoordinates_iff φ coordinates
      (group p.1) (B.harmonicInclusion p.2.1 + (p.2.2 : L))) ?_
  · rw [gauge_eq]
    exact M.actInCoordinates_hasFDerivAt φ coordinates group start infinitesimal chartDerivative
  · exact Filter.Eventually.of_forall fun p => by simp [start]

open SemisimpleEnergy in
/-- Realize the Beltrami contraction by a curve of solutions modulo an
actual gauge curve in the represented fixed-curve gauge model. -/
theorem exists_thetaRepresentative
    {Z F V T : Type*}
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    {adj : H ≃ₛₗ[starRingEnd ℂ] K}
    {D : GaugeDeformationComplex (Z := Z) (F := F) adj} (C : JointDeformation D V T)
    (coordinates : L ≃L[ℂ] H × K)
    (B : HilbertDeformation (𝕜 := ℂ) G L Y)
    (holomorphic : M.dbar φ = 0)
    (repr : Q →* Aˣ) (chart : G → Q) (start : chart 0 = 1) (infinitesimal : G →L[ℂ] A)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (chartSmooth : ContDiffAt ℂ n (fun u => (repr (chart u) : A)) 0)
    (chartDerivative : HasFDerivAt (fun u => (repr (chart u) : A)) (-infinitesimal) 0)
    (gauge_eq : B.gauge = M.gaugeInCoordinates φ coordinates infinitesimal)
    (residual_eq : B.residual =
      (fixedHiggsLinearization M.dbar M.bracket φ).comp coordinates.toContinuousLinearMap)
    (residualCoordinates : Y ≃ₗ[ℂ] F)
    (residual_formula : ∀ p,
      residualCoordinates (fixedHiggsLinearization M.dbar M.bracket φ p) = D.doubleOne p)
    {μ : T} (closed : D.doubleOne (C.beltramiHiggs μ) = 0) :
    letI := M.representedSolutionAction φ coordinates repr
    let x : Subtype (fun z => M.Equation φ coordinates z = 0) :=
      ⟨0, M.equation_atZero φ coordinates holomorphic⟩
    Nonempty (OrbitTangentRepresentative (G := Q) x (coordinates.symm (C.beltramiHiggs μ))) := by
  letI := M.representedSolutionAction φ coordinates repr
  let x : Subtype (fun z => M.Equation φ coordinates z = 0) :=
    ⟨0, M.equation_atZero φ coordinates holomorphic⟩
  let group := repr ∘ chart
  let act : G × L → L := fun p => M.actInCoordinates φ coordinates (group p.1) p.2
  have start' : group 0 = 1 := by simp [group, start]
  obtain ⟨P⟩ := M.exists_gaugeSolutionProduct φ coordinates B holomorphic group start'
    infinitesimal hn chartSmooth chartDerivative gauge_eq residual_eq
  have vClosed : B.residual (coordinates.symm (C.beltramiHiggs μ)) = 0 := by
    apply residualCoordinates.injective
    rw [map_zero, residual_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, coordinates.apply_symm_apply, residual_formula]
    exact closed
  have hAct : HasFDerivAt (fun u => act (u,x.val)) B.gauge 0 := by
    rw [gauge_eq]
    exact M.actInCoordinates_hasFDerivAt_gauge φ coordinates group start' infinitesimal chartDerivative
  obtain ⟨a, _, _⟩ := OrbitTangentRepresentative.exists_ofHilbertCocycle
    B x (ContinuousLinearEquiv.refl ℂ L) act chart start
    (Filter.Eventually.of_forall fun _ => rfl) P
    (Filter.Eventually.of_forall fun u => by simp [act, start'])
    (by simpa using hAct) vClosed
  exact ⟨a⟩

end Hilbert

end NonlinearHodge.PaperGeometry.HitchinSlice.DolbeaultGaugeModel
