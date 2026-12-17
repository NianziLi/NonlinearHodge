import ComplexFiberBundle.Geometry.GaugeTheory.HitchinCircleModel
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinSlice
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Phase covariance of harmonic representatives on the Hitchin quotient -/

noncomputable section

open Complex Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential

variable {H K V Z F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}

private theorem phase_mul_conj (t : ℝ) : higgsPhase t * (starRingEnd ℂ) (higgsPhase t) = 1 := by
  rw [Complex.mul_conj', show ‖higgsPhase t‖ = 1 from Complex.norm_exp_ofReal_mul_I t]
  norm_num

/-- Component equations for the deformation operators after multiplying
the Higgs field by a phase and then changing unitary gauge. The prime
operator uses the adjoint Higgs field, hence the conjugate phase. -/
structure PhaseDeformation (source target : GaugeDeformationComplex (Z := Z) (F := F) adj)
    (t : ℝ) where
  degreeOne : H × K →ₗ[ℂ] H × K
  degreeTwo : F →ₗ[ℂ] F
  prime_connection : ∀ β, target.primeOne (degreeOne (β,0)) =
    degreeTwo (source.primeOne (β,0))
  prime_higgs : ∀ ψ, target.primeOne (degreeOne (0,ψ)) =
    (starRingEnd ℂ) (higgsPhase t) • degreeTwo (source.primeOne (0,ψ))
  double_connection : ∀ β, target.doubleOne (degreeOne (β,0)) =
    higgsPhase t • degreeTwo (source.doubleOne (β,0))
  double_higgs : ∀ ψ, target.doubleOne (degreeOne (0,ψ)) =
    degreeTwo (source.doubleOne (0,ψ))

namespace PhaseDeformation

variable {source target : GaugeDeformationComplex (Z := Z) (F := F) adj} {t : ℝ}
  (P : PhaseDeformation source target t)

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] in
theorem transports (u : H × K) :
    target.primeOne (P.degreeOne (phaseConfiguration t u)) = P.degreeTwo (source.primeOne u) ∧
    target.doubleOne (P.degreeOne (phaseConfiguration t u)) =
      higgsPhase t • P.degreeTwo (source.doubleOne u) := by
  have phase_split : phaseConfiguration t u = (u.1,0) + higgsPhase t • ((0,u.2) : H × K) := by
    ext <;> simp [phaseConfiguration]
  have u_split : ((u.1,0) : H × K) + (0,u.2) = u := by ext <;> simp
  constructor
  · rw [phase_split, map_add, map_smul, map_add, map_smul, P.prime_connection, P.prime_higgs,
      smul_smul, phase_mul_conj, one_smul, ← map_add, ← map_add, u_split]
  · rw [phase_split, map_add, map_smul, map_add, map_smul, P.double_connection, P.double_higgs,
      ← smul_add, ← map_add, ← map_add, u_split]

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] in
/-- CTW Proposition 4.14 with zero Beltrami component, transported
through the unitary phase and gauge changes. -/
theorem harmonic (u : H × K) (prime : source.primeOne u = 0) (double : source.doubleOne u = 0) :
    target.primeOne (P.degreeOne (phaseConfiguration t u)) = 0 ∧
      target.doubleOne (P.degreeOne (phaseConfiguration t u)) = 0 := by
  simpa only [prime, double, map_zero, smul_zero] using P.transports u

end PhaseDeformation

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] in
/-- Two representatives in the kernel of the prime operator coincide
if their difference is Dolbeault gauge. This is a consequence of the
mixed kernel condition on a stable Higgs bundle. -/
theorem same_harmonic_of_gauge
    (D : GaugeDeformationComplex (Z := Z) (F := F) adj)
    {u v : H × K} (hu : D.primeOne u = 0) (hv : D.primeOne v = 0)
    (ζ : Z) (gauge : D.doubleZero ζ = u - v) : u = v := by
  have zero : D.primeOne (D.doubleZero ζ) = 0 := by rw [gauge, map_sub, hu, hv, sub_zero]
  have key : ζ = 0 := D.stable ζ (by rw [D.anticommute, zero, neg_zero])
  have h := gauge
  rw [key, map_zero] at h
  exact sub_eq_zero.mp h.symm

private def phaseLinear (t : ℝ) : (H × K) →L[ℝ] H × K :=
  ((ContinuousLinearMap.fst ℂ H K).prod
    (higgsPhase t • ContinuousLinearMap.snd ℂ H K)).restrictScalars ℝ

/-- Differentiating a family of local gauge comparisons. Its derivative
in the gauge parameter gives an orbit tangent, while its derivative in
the configuration variable is the action of the fixed compensating gauge. -/
theorem section_phase_difference
    (configuration : V → H × K) (rotate : V → V) (t : ℝ) (x : V)
    (gauge : Submodule ℝ (H × K)) (fixedGauge : H × K →ₗ[ℂ] H × K)
    (compare : V × (H × K) → H × K)
    (hc : DifferentiableAt ℝ configuration x) (hr : DifferentiableAt ℝ rotate x)
    (hcr : DifferentiableAt ℝ configuration (rotate x))
    (hd : DifferentiableAt ℝ compare (x,phaseConfiguration t (configuration x)))
    (comparison : configuration ∘ rotate =ᶠ[𝓝 x]
      fun y => compare (y,phaseConfiguration t (configuration y)))
    (fixed : ∀ w, fderiv ℝ compare (x,phaseConfiguration t (configuration x)) (0,w) = fixedGauge w)
    (orbit : ∀ v, fderiv ℝ compare (x,phaseConfiguration t (configuration x)) (v,0) ∈ gauge)
    (v : V) :
    fderiv ℝ configuration (rotate x) (fderiv ℝ rotate x v) -
      fixedGauge (phaseConfiguration t (fderiv ℝ configuration x v)) ∈ gauge := by
  let P := phaseLinear (H := H) (K := K) t
  have dP : HasFDerivAt (⇑P) P (configuration x) := P.hasFDerivAt
  have dphase : HasFDerivAt (fun y => phaseConfiguration t (configuration y))
      (P.comp (fderiv ℝ configuration x)) x := dP.comp x hc.hasFDerivAt
  have dinput := (hasFDerivAt_id x).prodMk dphase
  have dcompare := (hd.hasFDerivAt.comp x dinput).congr_of_eventuallyEq comparison
  have dsection := hcr.hasFDerivAt.comp x hr.hasFDerivAt
  have eq := congrArg (fun d : V →L[ℝ] H × K => d v) (dsection.unique dcompare)
  change fderiv ℝ configuration (rotate x) (fderiv ℝ rotate x v) =
    fderiv ℝ compare (x,phaseConfiguration t (configuration x))
      (v, phaseConfiguration t (fderiv ℝ configuration x v)) at eq
  rw [show (v,phaseConfiguration t (fderiv ℝ configuration x v)) =
      (v,0) + (0,phaseConfiguration t (fderiv ℝ configuration x v)) by simp,
    map_add, fixed] at eq
  rw [eq, add_sub_cancel_right]
  exact orbit v

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] in
/-- A unitary gauge change commuting with the bundle adjoint preserves
the configuration symplectic pairing. -/
theorem configurationSymplectic_unitary
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (U : H ≃ₗᵢ[ℂ] H) (W : K →ₗ[ℂ] K) (commutes : ∀ h, W (adj h) = adj (U h))
    (u v : H × K) :
    configurationSymplectic pair (U u.1,W u.2) (U v.1,W v.2) =
      configurationSymplectic pair u v := by
  have inverse (k : K) : adj.symm (W k) = U (adj.symm k) := by
    rw [← adj.apply_symm_apply k, commutes, adj.symm_apply_apply, adj.symm_apply_apply]
  have scaledPair (h : H) (k : K) : I * pair (W k) (U h) = I * pair k h := by
    rw [compatible, compatible, inverse k, U.inner_map_map]
  unfold configurationSymplectic
  change I * (pair (W v.2) (U u.1) - pair (W u.2) (U v.1)) = _
  rw [mul_sub, mul_sub, scaledPair u.1 v.2, scaledPair v.1 u.2]

/-- Local solution and gauge data for the comparison at one rotation
parameter. The comparison is between two sections of the same quotient. -/
structure PhaseQuotientAt {energy : V → ℝ} {A : V → V →L[ℝ] V} {x : V}
    (c : FiberCircleCore (H := H) (K := K) energy A x)
    (source target : GaugeDeformationComplex (Z := Z) (F := F) c.adj) (t : ℝ) where
  deformation : PhaseDeformation source target t
  unitaryConnection : H ≃ₗᵢ[ℂ] H
  higgsGauge : K →ₗ[ℂ] K
  gauge_components : ∀ u, deformation.degreeOne u = (unitaryConnection u.1,higgsGauge u.2)
  gauge_adjoint : ∀ h, higgsGauge (c.adj h) = c.adj (unitaryConnection h)
  compare : V × (H × K) → H × K
  compare_diff : DifferentiableAt ℝ compare (x,phaseConfiguration t (c.configuration x))
  section_eq : (c.configuration ∘ fun y => c.rotate (t,y)) =ᶠ[𝓝 x]
    fun y => compare (y,phaseConfiguration t (c.configuration y))
  fixed : ∀ w, fderiv ℝ compare (x,phaseConfiguration t (c.configuration x)) (0,w) =
    deformation.degreeOne w
  orbit : ∀ v, fderiv ℝ compare (x,phaseConfiguration t (c.configuration x)) (v,0) ∈
    c.gauge (c.rotate (t,x))
  orbit_transport : ∀ w ∈ c.gauge x, deformation.degreeOne (phaseConfiguration t w) ∈
    c.gauge (c.rotate (t,x))
  gauge_image : ∀ w ∈ c.gauge (c.rotate (t,x)), ∃ ζ, target.doubleZero ζ = w

namespace PhaseQuotientAt

variable {energy : V → ℝ} {A : V → V →L[ℝ] V} {x : V}
  {c : FiberCircleCore (H := H) (K := K) energy A x}
  {source target : GaugeDeformationComplex (Z := Z) (F := F) c.adj} {t : ℝ}

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
theorem symplectic (P : PhaseQuotientAt c source target t) (u v : H × K) :
    configurationSymplectic c.pair (P.deformation.degreeOne u) (P.deformation.degreeOne v) =
      configurationSymplectic c.pair u v := by
  rw [P.gauge_components u, P.gauge_components v]
  exact configurationSymplectic_unitary c.pair c.compatible P.unitaryConnection P.higgsGauge
    P.gauge_adjoint u v

/-- Provide the comparison family in the phase-transport model by
solving for the compensating unitary gauge in a local solution product. -/
theorem ofSolutionProduct {G U : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {act : G × (H × K) → H × K} {solution : H × K → Prop}
    {anchor : H × K} {tangent : U →L[ℝ] H × K}
    (P : HitchinSlice.SolutionProduct 2 act solution anchor tangent)
    (act_smooth : ContDiffAt ℝ 2 act (0,anchor))
    (difference : G × G → G) (difference_smooth : ContDiffAt ℝ 2 difference (0,0))
    (difference_zero : difference (0,0) = 0)
    (action_law : ∀ g h z, act (difference (g,h), act (h,z)) = act (g,z))
    (align : H × K → H × K) (align_smooth : ContDiffAt ℝ 2 align (phaseConfiguration t (c.configuration x)))
    (target_at : c.configuration (c.rotate (t,x)) = anchor)
    (phase_at : align (phaseConfiguration t (c.configuration x)) = anchor)
    (target_smooth : ContDiffAt ℝ 2 c.configuration (c.rotate (t,x)))
    (rotate_smooth : ContDiffAt ℝ 2 (fun y => c.rotate (t,y)) x)
    (target_solved : ∀ᶠ y in 𝓝 x, solution (c.configuration (c.rotate (t,y))))
    (phase_solved : ∀ᶠ y in 𝓝 x, solution (align (phaseConfiguration t (c.configuration y))))
    (label : (fun y => (P.coordinates (c.configuration (c.rotate (t,y)))).2) =ᶠ[𝓝 x]
      fun y => (P.coordinates (align (phaseConfiguration t (c.configuration y)))).2)
    (deformation : PhaseDeformation source target t)
    (unitaryConnection : H ≃ₗᵢ[ℂ] H) (higgsGauge : K →ₗ[ℂ] K)
    (gauge_components : ∀ u, deformation.degreeOne u = (unitaryConnection u.1,higgsGauge u.2))
    (gauge_adjoint : ∀ h, higgsGauge (c.adj h) = c.adj (unitaryConnection h))
    (fixed : ∀ w, fderiv ℝ act (0,anchor)
      (0,fderiv ℝ align (phaseConfiguration t (c.configuration x)) w) = deformation.degreeOne w)
    (orbit : ∀ g, fderiv ℝ act (0,anchor) (g,0) ∈ c.gauge (c.rotate (t,x)))
    (orbit_transport : ∀ w ∈ c.gauge x, deformation.degreeOne (phaseConfiguration t w) ∈
      c.gauge (c.rotate (t,x)))
    (gauge_image : ∀ w ∈ c.gauge (c.rotate (t,x)), ∃ ζ, target.doubleZero ζ = w) :
    Nonempty (PhaseQuotientAt c source target t) := by
  let left := c.configuration ∘ fun y => c.rotate (t,y)
  let right := phaseConfiguration t ∘ c.configuration
  have phase_diff : ContDiffAt ℝ 2 (phaseConfiguration t) (c.configuration x) := by
    change ContDiffAt ℝ 2 (⇑(phaseLinear (H := H) (K := K) t)) (c.configuration x)
    exact (phaseLinear (H := H) (K := K) t).contDiff.contDiffAt
  have right_smooth : ContDiffAt ℝ 2 right x := phase_diff.comp x c.configuration_smooth
  have left_smooth : ContDiffAt ℝ 2 left x := target_smooth.comp x rotate_smooth
  obtain ⟨compare, hd, eq, fixedD, orbitD⟩ :=
    P.exists_gauge_comparison act_smooth difference difference_smooth difference_zero action_law
      left right align x target_at phase_at left_smooth (align_smooth.comp x right_smooth)
      align_smooth target_solved phase_solved label _ orbit
  exact ⟨{ deformation := deformation
           unitaryConnection := unitaryConnection
           higgsGauge := higgsGauge
           gauge_components := gauge_components
           gauge_adjoint := gauge_adjoint
           compare := compare
           compare_diff := hd.differentiableAt (by norm_num)
           section_eq := eq
           fixed := fun w => (fixedD w).trans (fixed w)
           orbit := orbitD
           orbit_transport := orbit_transport
           gauge_image := gauge_image }⟩

theorem lift_eq (P : PhaseQuotientAt c source target t)
    (hr : DifferentiableAt ℝ (fun y => c.rotate (t,y)) x)
    (hc : DifferentiableAt ℝ c.configuration (c.rotate (t,x)))
    (hs : ∀ v, fderiv ℝ c.configuration (c.rotate (t,x)) v -
      c.lift (c.rotate (t,x)) v ∈ c.gauge (c.rotate (t,x)))
    (prime : ∀ v, source.primeOne (c.lift x v) = 0)
    (double : ∀ v, source.doubleOne (c.lift x v) = 0)
    (target_prime : ∀ v, target.primeOne (c.lift (c.rotate (t,x)) v) = 0)
    (v : V) :
    c.lift (c.rotate (t,x)) (fderiv ℝ (fun y => c.rotate (t,y)) x v) =
      P.deformation.degreeOne (phaseConfiguration t (c.lift x v)) := by
  let y := c.rotate (t,x)
  let w := fderiv ℝ (fun y => c.rotate (t,y)) x v
  let T := P.deformation.degreeOne
  let Q := phaseLinear (H := H) (K := K) t
  have de := section_phase_difference c.configuration (fun y => c.rotate (t,y)) t x
    (c.gauge y) T P.compare (c.configuration_smooth.differentiableAt (by norm_num)) hr hc
    P.compare_diff P.section_eq P.fixed P.orbit v
  change fderiv ℝ c.configuration y w - T (Q (fderiv ℝ c.configuration x v)) ∈ c.gauge y at de
  have orbit := P.orbit_transport _ (c.section_difference.self_of_nhds v)
  change T (Q (fderiv ℝ c.configuration x v - c.lift x v)) ∈ c.gauge y at orbit
  rw [map_sub, map_sub] at orbit
  have diff := (c.gauge y).add_mem ((c.gauge y).sub_mem de (hs w)) orbit
  have eq : ((fderiv ℝ c.configuration y w - T (Q (fderiv ℝ c.configuration x v))) -
      (fderiv ℝ c.configuration y w - c.lift y w)) +
      (T (Q (fderiv ℝ c.configuration x v)) - T (Q (c.lift x v))) =
        c.lift y w - T (Q (c.lift x v)) := by abel
  rw [eq] at diff
  obtain ⟨ζ, gauge⟩ := P.gauge_image _ diff
  exact same_harmonic_of_gauge target (target_prime w)
    (P.deformation.harmonic (c.lift x v) (prime v) (double v)).1 ζ gauge

end PhaseQuotientAt

variable {energy : V → ℝ} {A : V → V →L[ℝ] V} {x : V}

/-- Supply the harmonic rotation law required by the fiber Kähler
potential from a local comparison of the two solution sections. -/
def FiberCircleCore.withHarmonicPhase (c : FiberCircleCore (H := H) (K := K) energy A x)
    (source : GaugeDeformationComplex (Z := Z) (F := F) c.adj)
    (prime : ∀ v, source.primeOne (c.lift x v) = 0)
    (double : ∀ v, source.doubleOne (c.lift x v) = 0)
    (compatible : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ target, Nonempty (PhaseQuotientAt c source target t) ∧
      ∀ v, target.primeOne (c.lift (c.rotate (t,x)) v) = 0) :
    FiberCircleModel (H := H) (K := K) energy A x where
  toFiberCircleCore := c
  harmonic_rotation := by
    have atZero : c.rotate (0,x) = x := c.atZero.eq_of_nhds
    have time := (rotation_hasDerivAt c.rotate x (c.rotation_smooth.differentiableAt (by norm_num))).continuousAt
    have near : Tendsto (fun t : ℝ => c.rotate (t,x)) (𝓝 0) (𝓝 x) := by
      simpa only [ContinuousAt, atZero] using time
    have nearRot : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c.rotate (t,x) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        ((c.rotation_smooth.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
    have nearConfig : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ c.configuration y :=
      (c.configuration_smooth.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
    filter_upwards [compatible, nearRot, near.eventually nearConfig,
      near.eventually c.section_difference] with t hphase hr hc hs
    obtain ⟨target, ⟨P⟩, ht⟩ := hphase
    have space : DifferentiableAt ℝ (fun y => c.rotate (t,y)) x :=
      hr.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
    exact ⟨P.deformation.degreeOne, P.symplectic, P.lift_eq space hc hs prime double ht⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential
