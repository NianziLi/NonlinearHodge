import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFields
import ComplexFiberBundle.Geometry.GaugeTheory.IsomonodromicGauge
import ComplexFiberBundle.Geometry.ComplexBundles.ProductLeviForm

/-! # The two semisimple reconstruction equations on the smooth locus

The flat product chart has vertical model `V`. The holomorphic Higgs chart
has vertical model `W`, with its complex scalar multiplication. Their change
of coordinates is differentiated before comparing any tangent vectors.
The smooth quotient chart, harmonic representatives, CTW gauge and Hamiltonian
formulas, and Hitchin's fiber potential are inputs from the geometric models.
-/

noncomputable section

open Filter VectorField
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {S V W H K Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

/-- Complex multiplication by i on the base, as a real linear map. -/
def baseJ : S →ₗ[ℝ] S := Complex.I • (LinearMap.id : S →ₗ[ℝ] S)

/-- The real flat lift in Higgs coordinates. Differentiating
`transition b w(b) = constant` determines the vertical coefficient. -/
def flatCoefficient (transition : S → W → V) (s : S) (w : W)
    (t : W ≃L[ℝ] V) : S →ₗ[ℝ] W :=
  -(t.symm.toLinearEquiv.toLinearMap.comp (fderiv ℝ (fun b => transition b w) s).toLinearMap)

variable (energy : S × V → ℝ) (q : S → H × K → W) (transition : S → W → V)
  (field : S → S → W → W)

/-- External inputs at a smooth configuration point. The direction and its
i-multiple are evaluated on the same families of representatives and fields. -/
structure SmoothChartCoreAt (Z : Type*) [AddCommGroup Z] [Module ℂ Z]
    (s : S) (y : H × K) where
  comparison : W ≃L[ℝ] V
  transition_smooth : ContDiffAt ℝ 2 (Function.uncurry transition) (s,q s y)
  vertical_derivative : HasFDerivAt (transition s) comparison.toContinuousLinearMap (q s y)
  quotient_smooth : ContDiffAt ℂ 2 (q s) y
  energy_smooth : ContDiffAt ℝ 2 energy (s,transition s (q s y))
  A : V →L[ℝ] V
  B : V →L[ℝ] V
  AFamily : V → V →L[ℝ] V
  AFamily_at : AFamily (transition s (q s y)) = A
  AFamily_differentiable : DifferentiableAt ℝ AFamily (transition s (q s y))
  A_square : ∀ v, A (A v) = -v
  B_on_chart : ∀ w, B (comparison w) = comparison (Complex.I • w)
  anticommute : ∀ v, B (A v) = -(A (B v))
  A_orthogonal : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b
  B_orthogonal : ∀ a b, @inner ℝ V _ (B a) (B b) = @inner ℝ V _ a b
  contraction : S → K →L[ℂ] H
  contraction_I : ∀ μ, contraction (Complex.I • μ) y.2 = Complex.I • contraction μ y.2
  field_smooth : ∀ μ, DifferentiableAt ℂ (field s μ) (q s y)
  field_descends : ∀ μ, (fun z => fderiv ℂ (q s) z (configurationField (contraction μ) z))
    =ᶠ[𝓝 y] field s μ ∘ q s
  adjoint : H ≃ₛₗ[starRingEnd ℂ] K
  gauge : Z →ₗ[ℂ] H × K
  tangent : ((H × K) ⧸ LinearMap.range gauge) →ₗ[ℂ] W
  tangent_on_configuration : ∀ μ, tangent ((LinearMap.range gauge).mkQ (contraction μ y.2, 0)) =
    fderiv ℂ (q s) y (configurationField (contraction μ) y)
  harmonic : S → H × K
  harmonic_action : ∀ μ,
    A (comparison (antiholomorphicPart (flatCoefficient transition s (q s y) comparison) μ)) =
      comparison (tangent ((LinearMap.range gauge).mkQ
        (harmonicJ adjoint ((2 : ℂ)⁻¹ • (harmonic μ + Complex.I • harmonic (Complex.I • μ))))))

/-- The smooth chart with the fiberwise energy potential. -/
structure SmoothChartDataAt (Z : Type*) [AddCommGroup Z] [Module ℂ Z]
    (s : S) (y : H × K) extends SmoothChartCoreAt energy q transition field Z s y where
  fiber_potential : ∀ a b, productLeviForm energy baseJ AFamily
    (s,transition s (q s y)) (0,a) (0,b) = @inner ℝ V _ (A a) b

/-- The geometric chart and the isomonodromic gauge equation at the
chosen configuration. -/
structure SmoothChartGeometryAt (Z : Type*) [AddCommGroup Z] [Module ℂ Z]
    (s : S) (y : H × K) extends SmoothChartDataAt energy q transition field Z s y where
  gaugeParameter : S → Z
  ctw_gauge : ∀ μ, gauge (gaugeParameter μ) = gaugeRhs adjoint (contraction μ y.2) (harmonic μ)

variable {energy q transition field} in
/-- The chart's gauge equation follows from a family of flat
isomonodromic classes using the same representatives. -/
def SmoothChartDataAt.withIsomonodromy {F : Type*} [AddCommGroup F] [Module ℂ F] {s : S} {y : H × K}
    (c : SmoothChartDataAt energy q transition field Z s y)
    (d : IsomonodromicGaugeFamily (Z := Z) (F := F) c.adjoint (fun μ x => c.contraction μ x.2) y)
    (gauge : (d.complex y).doubleZero = c.gauge)
    (representative : ∀ μ, d.representative μ y = c.harmonic μ) :
    SmoothChartGeometryAt energy q transition field Z s y where
  toSmoothChartDataAt := c
  gaugeParameter := fun μ => d.parameter μ y
  ctw_gauge := fun μ => by
    have h := (d.gaugeEq μ).self_of_nhds
    rw [gauge, representative μ] at h
    exact h

/-- The reconstruction inputs after adjoining the Hamiltonian and energy identities. -/
structure SmoothChartAt (Z : Type*) [AddCommGroup Z] [Module ℂ Z]
    (s : S) (y : H × K) extends SmoothChartGeometryAt energy q transition field Z s y where
  hamiltonian : S → V → ℂ
  hamiltonian_smooth : ∀ μ, DifferentiableAt ℝ (hamiltonian μ) (transition s (q s y))
  ctw_hamiltonian : ∀ μ v, fderiv ℝ (hamiltonian μ) (transition s (q s y)) v =
    hamiltonianForm A.toLinearMap B.toLinearMap (comparison (field s μ (q s y))) v
  ctw_energy_re : ∀ μ, energyRate energy s μ =ᶠ[𝓝 (transition s (q s y))]
    fun z => 4 * (hamiltonian μ z).re
  ctw_energy_im : ∀ μ, energyRate energy s (Complex.I • μ) =ᶠ[𝓝 (transition s (q s y))]
    fun z => -4 * (hamiltonian μ z).im

variable {energy q transition field} {s : S} {y : H × K}
  (c : SmoothChartAt energy q transition field Z s y)

namespace SmoothChartAt

def higgsTangent (μ : S) : V := c.comparison (field s μ (q s y))

def dbarDifference (μ : S) : V :=
  let L := flatCoefficient transition s (q s y) c.comparison
  c.comparison (L μ - holomorphicPart L μ)

def IsSymplecticCorrection (μ : S) (u : V) : Prop :=
  ∀ v, productLeviForm energy baseJ c.AFamily (s,transition s (q s y)) (μ,-u) (0,v) = 0

private theorem B_square (v : V) : c.B (c.B v) = -v := by
  obtain ⟨w,rfl⟩ := c.comparison.surjective v
  rw [c.B_on_chart, c.B_on_chart, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- The derivative of the chart change sends the flat lift to a tangent with
zero vertical part in the isomonodromy chart. -/
theorem flatCoefficient_eq (μ : S) :
    fderiv ℝ (fun b => transition b (q s y)) s μ +
      fderiv ℝ (transition s) (q s y) (flatCoefficient transition s (q s y) c.comparison μ) = 0 := by
  rw [c.vertical_derivative.fderiv]
  let v := fderiv ℝ (fun b => transition b (q s y)) s μ
  change v + c.comparison (-(c.comparison.symm v)) = 0
  rw [map_neg, c.comparison.apply_symm_apply, add_neg_cancel]

/-- CTW's infinitesimal gauge computations identify the antiholomorphic
correction with the same descended field used in the Hamiltonian identity. -/
theorem dbar_eq (μ : S) : c.dbarDifference μ = c.B (c.A (c.higgsTangent μ)) := by
  let L := flatCoefficient transition s (q s y) c.comparison
  let h := c.contraction μ y.2
  have dI := c.ctw_gauge (Complex.I • μ)
  rw [c.contraction_I μ] at dI
  have gaugeEq := ctW_gaugeClass c.adjoint c.gauge h (c.harmonic μ) (c.harmonic (Complex.I • μ))
    (c.gaugeParameter μ) (c.gaugeParameter (Complex.I • μ)) (c.ctw_gauge μ) dI
  have model := c.harmonic_action μ
  rw [gaugeEq, map_smul, c.tangent_on_configuration, (c.field_descends μ).eq_of_nhds] at model
  change c.A (c.comparison (antiholomorphicPart L μ)) = c.comparison (Complex.I • field s μ (q s y))
    at model
  rw [← c.B_on_chart] at model
  change c.comparison (L μ - holomorphicPart L μ) = c.B (c.A (c.comparison (field s μ (q s y))))
  rw [horizontal_minus_holomorphic, c.anticommute, ← model, c.A_square, neg_neg]

/-- The smooth-locus orthogonality predicate is equivalently the
vanishing of the actual bundled energy two-form on every vertical vector. -/
theorem isSymplecticCorrection_iff_energyLeviTwoForm (μ : S) (u : V) :
    let I : S →L[ℝ] S := Complex.I • ContinuousLinearMap.id ℝ S
    c.IsSymplecticCorrection μ u ↔
      ∀ v, energyLeviTwoForm energy I c.AFamily
        (s,transition s (q s y)) (μ,-u) (0,v) = 0 := by
  intro I
  have h (v : V) :
      energyLeviTwoForm energy I c.AFamily (s,transition s (q s y)) (μ,-u) (0,v) =
        productLeviForm energy baseJ c.AFamily (s,transition s (q s y)) (μ,-u) (0,v) :=
    energyLeviTwoForm_apply energy I c.AFamily s (transition s (q s y)) (μ,-u) (0,v)
      c.energy_smooth c.AFamily_differentiable
  simp only [IsSymplecticCorrection,h]

/-- The smooth-locus symplectic equation uses the full energy Levi
form, retaining the actual vertical derivative of `J_A`. -/
theorem symplectic_correction_iff (μ : S) (u : V) :
    c.IsSymplecticCorrection μ u ↔
      u = (2 * Real.sqrt 2) • HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (c.higgsTangent μ) := by
  let x := transition s (q s y)
  have hA : c.AFamily x = c.A := c.AFamily_at
  rw [HitchinTwist.two_sqrt_mul_inverse]
  have h := productLeviForm_reconstruction energy (c.hamiltonian μ) baseJ c.AFamily c.B.toLinearMap
    s μ x u (c.higgsTangent μ) c.energy_smooth c.AFamily_differentiable (c.hamiltonian_smooth μ)
    (by rw [hA]; exact c.A_square) (by rw [hA]; exact c.A_orthogonal)
    (by rw [hA]; exact c.fiber_potential) (by rw [hA]; exact c.ctw_hamiltonian μ)
    (c.ctw_energy_re μ) (c.ctw_energy_im μ)
  rw [hA] at h
  exact h

/-- The explicit inverse-twist correction is the actual symplectic
horizontal solution. -/
theorem inverse_twist_is_horizontal (μ : S) :
    c.IsSymplecticCorrection μ ((2 * Real.sqrt 2) •
      HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (c.higgsTangent μ)) :=
  (c.symplectic_correction_iff μ _).mpr rfl

/-- Twisted Simpson reconstruction in both directions at one smooth point.
The two correction identities, the recovery of the Higgs field, and the Lie
bracket refer to the same chart and base directions. -/
structure Reconstruction : Prop where
  bracket : ∀ μ ν, lieBracket ℂ (field s μ) (field s ν) (q s y) = 0
  intertwines : ∀ v, HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap (c.A v) =
    c.B (HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap v)
  isometry : ∀ v w, @inner ℝ V _ (HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap v)
    (HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap w) = @inner ℝ V _ v w
  normalization : Nontrivial V → ‖c.A - c.B‖ = Real.sqrt 2
  dbar : ∀ μ, c.dbarDifference μ = c.B (c.A (c.higgsTangent μ))
  recover_from_dbar : ∀ μ, c.higgsTangent μ = -(c.B (c.A (c.dbarDifference μ)))
  symplectic_iff : ∀ μ u, c.IsSymplecticCorrection μ u ↔
    u = (2 * Real.sqrt 2) • HitchinTwist.inverse c.A.toLinearMap c.B.toLinearMap (c.higgsTangent μ)
  recover_from_partial : ∀ μ u, c.IsSymplecticCorrection μ u →
    c.higgsTangent μ =
      (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap u

theorem reconstruction : c.Reconstruction := by
  have hn (nontrivial : Nontrivial V) : ‖c.A - c.B‖ = Real.sqrt 2 := by
    letI := nontrivial
    exact HitchinTwist.norm_difference c.A.toLinearMap c.B.toLinearMap c.A_square
      c.B_square c.anticommute c.A_orthogonal c.B_orthogonal c.A c.B rfl rfl
  have partialEq (μ : S) (u : V) (hu : c.IsSymplecticCorrection μ u) :=
    (c.symplectic_correction_iff μ u).mp hu
  refine ⟨fun μ ν => jointHiggs_bracket_zero y c.quotient_smooth (c.contraction μ) (c.contraction ν)
    (c.field_smooth μ) (c.field_smooth ν) (c.field_descends μ) (c.field_descends ν),
    HitchinTwist.twist_intertwines _ _ c.A_square c.B_square c.anticommute,
    HitchinTwist.twist_preserves_inner _ _ c.A_square c.B_square c.anticommute
      c.A_orthogonal c.B_orthogonal, hn, c.dbar_eq, ?_, c.symplectic_correction_iff, ?_⟩
  · intro μ
    rw [c.dbar_eq, c.anticommute (c.B (c.A (c.higgsTangent μ))), c.B_square,
      map_neg, c.A_square, neg_neg, neg_neg]
  · intro μ u hu
    rw [partialEq μ u hu, map_smul, HitchinTwist.twist_inverse _ _ c.A_square c.B_square
      c.anticommute, inv_smul_smul₀ (by positivity : 2 * Real.sqrt 2 ≠ 0)]

/-- On a nonzero vertical space the inverse-twist formula can also be
written with the operator norm of the difference of the structures. -/
theorem recover_from_partial_norm [Nontrivial V] (μ : S) (u : V) (hu : c.IsSymplecticCorrection μ u) :
    c.higgsTangent μ =
      (2 * ‖c.A - c.B‖)⁻¹ • HitchinTwist.twist c.A.toLinearMap c.B.toLinearMap u := by
  rw [c.reconstruction.normalization inferInstance]
  exact c.reconstruction.recover_from_partial μ u hu

end SmoothChartAt

/-- Both formulas and integrability hold in every verified chart of the
smooth family. All charts use the prescribed global energy, quotient maps,
coordinate changes and Higgs fields on the displayed parameter domain. -/
theorem semisimple_family_reconstruction (domain : Set (S × (H × K)))
    (charts : ∀ p ∈ domain, SmoothChartAt energy q transition field Z p.1 p.2) :
    ∀ p (hp : p ∈ domain), (charts p hp).Reconstruction :=
  fun p hp => (charts p hp).reconstruction

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
