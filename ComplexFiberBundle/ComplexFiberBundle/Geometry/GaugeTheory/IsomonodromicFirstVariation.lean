import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHamiltonian
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinAdjoint
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsStokes
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The isomonodromic first variation of Hitchin energy -/

noncomputable section

open Complex Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinMetric

variable (E U F : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The norm expression for energy along a semiharmonic Hitchin path.
The path in the energy norm can be obtained from the Higgs path by
a continuous inclusion from a stronger norm. The bilinear energy
expression need only agree with the metric on the initial and
variation vectors. -/
structure EnergyPathData (energyAlong : ℝ → ℝ) (φ : ℝ → T) (initial velocity : T) where
  model : Linearization E U F
  higgsPath : ℝ → U
  ψ : U
  changeType : U
  path : model.SemiharmonicPath higgsPath ψ changeType
  toL2 : U →L[ℝ] T
  path_eq : φ =ᶠ[𝓝 0] toL2 ∘ higgsPath
  initial_eq : toL2 model.higgs = initial
  velocity_eq : toL2 (ψ + changeType) = velocity
  response : (U →L[ℝ] U) → T →L[ℝ] T →L[ℝ] ℝ
  response_diff : DifferentiableAt ℝ response model.tau
  pair_left : response model.tau velocity initial = @inner ℝ T _ velocity initial
  pair_right : response model.tau initial velocity = @inner ℝ T _ initial velocity
  energy_eq : energyAlong =ᶠ[𝓝 0] fun t => response (path.cartan t) (φ t) (φ t)

/-- A path with the stability data used to derive the stationary
Cartan involution. -/
structure EnergyPath (energyAlong : ℝ → ℝ) (φ : ℝ → T) (initial velocity : T)
    extends EnergyPathData E U F energyAlong φ initial velocity where
  stable : model.StabilityData

variable {E U F} {energyAlong : ℝ → ℝ} {φ : ℝ → T} {initial velocity : T}

/-- Supply a semiharmonic energy path with stability data whose adjoint
identity is computed by the compact-curve Stokes proof. -/
def EnergyPathData.ofIntegratedAdjoint {X A B G 𝔤 : Type*}
    [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ X]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedSpace ℝ G] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (p : EnergyPathData E U F energyAlong φ initial velocity)
    {C : SurfaceStokes.ChartIntegration (X := X) (A := A) (B := B)}
    {oneFormPairing : U →L[ℝ] U →L[ℝ] ℝ} {twoFormTest : E → F →L[ℝ] ℝ}
    (adjoint : AdjointIntegrationData (G := G) (𝔤 := 𝔤) p.model C oneFormPairing twoFormTest)
    (positive : ∀ u, oneFormPairing u u = 0 → u = 0)
    (stable : Function.Injective p.model.Dprime) : EnergyPath E U F energyAlong φ initial velocity where
  toEnergyPathData := p
  stable := adjoint.stabilityData positive stable

/-- The stationary Cartan involution yields the frozen-metric first
variation needed in the derivative of Hitchin energy. -/
theorem EnergyPath.firstOrderData (p : EnergyPath E U F energyAlong φ initial velocity) :
    φ 0 = initial ∧ HasDerivAt φ velocity 0 ∧
    HasDerivAt (fun t => energyAlong t - ‖φ t‖ ^ 2) 0 0 := by
  have atZero : φ 0 = initial := by
    rw [p.path_eq.eq_of_nhds, Function.comp_apply, p.path.higgs_at, p.initial_eq]
  have hφ := p.toL2.hasFDerivAt.comp_hasDerivAt 0 p.path.higgs_variation
  rw [p.velocity_eq] at hφ
  have dφ : HasDerivAt φ velocity 0 := hφ.congr_of_eventuallyEq p.path_eq
  have responseDiff : DifferentiableAt ℝ p.response (p.path.cartan 0) := by
    rw [p.path.compatibility.cartan_at]
    exact p.response_diff
  have dCartan : HasDerivAt p.path.cartan (0 : U →L[ℝ] U) 0 :=
    p.path.cartan_hasDerivAt_zero p.stable
  have dResponse : HasDerivAt (fun t => p.response (p.path.cartan t)) 0 0 := by
    have hd : HasFDerivAt p.response (fderiv ℝ p.response (p.path.cartan 0)) (p.path.cartan 0) :=
      responseDiff.hasFDerivAt
    have h := HasFDerivAt.comp_hasDerivAt (l := p.response)
      (l' := fderiv ℝ p.response (p.path.cartan 0)) (f := p.path.cartan) (0 : ℝ) hd dCartan
    rw [map_zero] at h
    exact h
  have moving := (dResponse.clm_apply dφ).clm_apply dφ
  simp only [ContinuousLinearMap.zero_apply, zero_add, atZero, p.path.compatibility.cartan_at,
    p.pair_left, p.pair_right] at moving
  rw [@real_inner_comm T _ _ initial velocity, ← two_mul] at moving
  have hEnergy := moving.congr_of_eventuallyEq p.energy_eq
  have fixed := dφ.norm_sq
  rw [atZero] at fixed
  exact ⟨atZero, dφ, by simpa only [sub_self] using! hEnergy.sub fixed⟩

end NonlinearHodge.PaperGeometry.HitchinMetric

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {H K Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [AddCommGroup Z] [Module ℂ Z]

/-- The first component of the gauge equation in CTW Lemma 5.12
and Stokes' identity identify the Hitchin energy variation with the
real part of the normalized quadratic Hamiltonian. -/
theorem firstVariation_eq_quadratic
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (contract : K →L[ℂ] H) (gauge : Z →ₗ[ℂ] H × K) (z r : H × K) (ζ : Z)
    (rate : ℝ)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (antiunitary : ∀ h g, @inner ℂ K _ (adj h) (adj g) =
      starRingEnd ℂ (@inner ℂ H _ h g))
    (semiharmonic : rate = 2 * (@inner ℂ K _ z.2 r.2).re)
    (gaugeEq : gauge ζ = gaugeRhs adj (contract z.2) r)
    (stokes : pair z.2 (gauge ζ).1 = 0) :
    rate = 4 * (quadraticHamiltonian pair contract z).re := by
  have hzero : (-I / 2) * (-(pair z.2 (adj.symm r.2)) + pair z.2 (contract z.2)) = 0 := by
    rw [← stokes, gaugeEq]
    change _ = pair z.2 ((-I / 2) • (-adj.symm r.2 + contract z.2))
    rw [map_smul, map_add, map_neg, smul_eq_mul]
  have nonzero : -I / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  have hpair := (mul_eq_zero.mp hzero).resolve_left nonzero
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at hpair
  calc
    rate = 2 * (@inner ℂ K _ z.2 r.2).re := semiharmonic
    _ = 2 * (@inner ℂ K _ r.2 z.2).re := by
      exact congrArg (fun a : ℝ => 2 * a) (@inner_re_symm ℂ K _ _ _ z.2 r.2)
    _ = 2 * (I * pair z.2 (contract z.2)).re := by
      rw [hpair, compatible, ← antiunitary, adj.apply_symm_apply, adj.apply_symm_apply]
    _ = 4 * (quadraticHamiltonian pair contract z).re := by
      simp only [quadraticHamiltonian, Complex.mul_re]
      norm_num [Complex.div_re, Complex.div_im]
      ring

/-- The isomonodromic first variation on the configuration germ needed
for the energy Levi form. The semiharmonic energy derivative and Stokes
identity are inputs on that germ. -/
theorem firstVariation_germ_of_gauge {S V : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (energy : S × V → ℝ) (s μ : S) (chart : H × K → V) (y : H × K)
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (contract : K →L[ℂ] H) (gauge : H × K → Z →ₗ[ℂ] H × K)
    (rep : H × K → H × K) (parameter : H × K → Z)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (antiunitary : ∀ h g, @inner ℂ K _ (adj h) (adj g) =
      starRingEnd ℂ (@inner ℂ H _ h g))
    (semiharmonic : ∀ᶠ z in 𝓝 y, energyRate energy s μ (chart z) =
      2 * (@inner ℂ K _ z.2 (rep z).2).re)
    (gaugeEq : ∀ᶠ z in 𝓝 y, gauge z (parameter z) = gaugeRhs adj (contract z.2) (rep z))
    (stokes : ∀ᶠ z in 𝓝 y, pair z.2 (gauge z (parameter z)).1 = 0) :
    energyRate energy s μ ∘ chart =ᶠ[𝓝 y] fun z => 4 * (quadraticHamiltonian pair contract z).re := by
  filter_upwards [semiharmonic, gaugeEq, stokes] with z d hd sd
  exact firstVariation_eq_quadratic pair adj contract (gauge z) z (rep z) (parameter z) _
    compatible antiunitary d hd sd

section SemiharmonicPath

variable {S V T : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The semiharmonic norm variation in CTW Lemma 5.18. The metric
variation has zero first derivative, and the change of type of the
Higgs field is orthogonal to the original Higgs field. -/
theorem energyRate_of_semiharmonic_path
    (energy : S × V → ℝ) (s μ : S) (v : V) (φ : ℝ → T) (Φ ψ : K)
    (changeType : T) (includeHiggs : K → T)
    (smooth : DifferentiableAt ℝ energy (s,v))
    (atZero : φ 0 = includeHiggs Φ)
    (variation : HasDerivAt φ (includeHiggs ψ + changeType) 0)
    (metric : @inner ℝ T _ (includeHiggs Φ) (includeHiggs ψ) = (@inner ℂ K _ Φ ψ).re)
    (orthogonal : @inner ℝ T _ (includeHiggs Φ) changeType = 0)
    (frozenMetric : HasDerivAt (fun t => energy (s + t • μ,v) - ‖φ t‖ ^ 2) 0 0) :
    energyRate energy s μ v = 2 * (@inner ℂ K _ Φ ψ).re := by
  have line : HasDerivAt (fun t : ℝ => (s + t • μ,v)) (μ,0) 0 := by
    have base : HasDerivAt (fun t : ℝ => s + t • μ) μ 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const μ).const_add s
    exact base.prodMk (hasDerivAt_const 0 v)
  have hE : HasDerivAt (fun t : ℝ => energy (s + t • μ,v)) (energyRate energy s μ v) 0 := by
    have h := smooth.hasFDerivAt
    have h' : HasFDerivAt energy (fderiv ℝ energy (s,v)) ((fun t : ℝ => (s + t • μ,v)) 0) := by
      simpa only [zero_smul, add_zero] using h
    exact h'.comp_hasDerivAt 0 line
  have hnorm := variation.norm_sq
  rw [atZero, inner_add_right, metric, orthogonal, add_zero] at hnorm
  have hd := (frozenMetric.add hnorm).congr_of_eventuallyEq
    (show (fun t : ℝ => energy (s + t • μ,v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => energy (s + t • μ,v) - ‖φ t‖ ^ 2 + ‖φ t‖ ^ 2) from
      Eventually.of_forall fun t => (sub_add_cancel _ _).symm)
  rw [zero_add] at hd
  exact hE.unique hd

end SemiharmonicPath

section Reconstruction

variable {S V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
variable {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}
  {c : SmoothChartGeometryAt energy q transition field Z s y}

/-- The reconstruction chart from the harmonic metric and the
semiharmonic paths, using the gauge equation and Stokes' identity. -/
def QuadraticHamiltonianData.ofSemiharmonicGauge {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (m : HarmonicRepresentativeData c)
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, c.contraction (I • μ) = I • c.contraction μ)
    (symmetric : ∀ μ a b, pair a (c.contraction μ b) = pair b (c.contraction μ a))
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (c.adjoint.symm k)))
    (antiunitary : ∀ h g, @inner ℂ K _ (c.adjoint h) (c.adjoint g) =
      starRingEnd ℂ (@inner ℂ H _ h g))
    (gauge : H × K → Z →ₗ[ℂ] H × K) (rep : S → H × K → H × K)
    (parameter : S → H × K → Z) (φ : S → H × K → ℝ → T)
    (includeHiggs : K → T) (includeChangeType : H → T)
    (metric : ∀ Φ ψ, @inner ℝ T _ (includeHiggs Φ) (includeHiggs ψ) = (@inner ℂ K _ Φ ψ).re)
    (orthogonal : ∀ Φ h, @inner ℝ T _ (includeHiggs Φ) (includeChangeType h) = 0)
    (semiharmonic : ∀ μ, ∀ᶠ z in 𝓝 y,
      φ μ z 0 = includeHiggs z.2 ∧
      HasDerivAt (φ μ z) (includeHiggs (rep μ z).2 + includeChangeType (c.contraction μ z.2)) 0 ∧
      HasDerivAt (fun t => energy (s + t • μ,transition s (q s z)) - ‖φ μ z t‖ ^ 2) 0 0)
    (gaugeEq : ∀ μ, ∀ᶠ z in 𝓝 y,
      gauge z (parameter μ z) = gaugeRhs c.adjoint (c.contraction μ z.2) (rep μ z))
    (stokes : ∀ μ, ∀ᶠ z in 𝓝 y, pair z.2 (gauge z (parameter μ z)).1 = 0) :
    QuadraticHamiltonianData c := by
  refine ofHarmonicRepresentatives m pair contraction_complex symmetric compatible ?_
  intro μ
  refine firstVariation_germ_of_gauge energy s μ (transition s ∘ q s) y pair c.adjoint
    (c.contraction μ) gauge (rep μ) (parameter μ) compatible antiunitary ?_ (gaugeEq μ) (stokes μ)
  have chartContinuous : ContinuousAt (fun z => (s,transition s (q s z))) y :=
    continuousAt_const.prodMk (c.vertical_derivative.continuousAt.comp c.quotient_smooth.continuousAt)
  filter_upwards [chartContinuous.tendsto.eventually (c.energy_smooth.eventually (by norm_num)),
    semiharmonic μ] with z smooth ⟨point, variation, frozenMetric⟩
  exact energyRate_of_semiharmonic_path energy s μ (transition s (q s z)) (φ μ z)
    z.2 (rep μ z).2 _ includeHiggs (smooth.differentiableAt (by norm_num)) point variation
    (metric _ _) (orthogonal _ _) frozenMetric

/-- Reconstruction from semiharmonic paths solving the Hitchin equation.
The first-order metric term in the energy is computed from the
linearized equation and the integrated adjoint identity. -/
def QuadraticHamiltonianData.ofHitchinMetric {E U F T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (m : HarmonicRepresentativeData c)
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, c.contraction (I • μ) = I • c.contraction μ)
    (symmetric : ∀ μ a b, pair a (c.contraction μ b) = pair b (c.contraction μ a))
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (c.adjoint.symm k)))
    (antiunitary : ∀ h g, @inner ℂ K _ (c.adjoint h) (c.adjoint g) =
      starRingEnd ℂ (@inner ℂ H _ h g))
    (gauge : H × K → Z →ₗ[ℂ] H × K) (rep : S → H × K → H × K)
    (parameter : S → H × K → Z) (φ : S → H × K → ℝ → T)
    (includeHiggs : K → T) (includeChangeType : H → T)
    (metric : ∀ Φ ψ, @inner ℝ T _ (includeHiggs Φ) (includeHiggs ψ) = (@inner ℂ K _ Φ ψ).re)
    (orthogonal : ∀ Φ h, @inner ℝ T _ (includeHiggs Φ) (includeChangeType h) = 0)
    (semiharmonic : ∀ μ, ∀ᶠ z in 𝓝 y,
      Nonempty (HitchinMetric.EnergyPath E U F (fun t => energy (s + t • μ,transition s (q s z)))
        (φ μ z) (includeHiggs z.2)
        (includeHiggs (rep μ z).2 + includeChangeType (c.contraction μ z.2))))
    (gaugeEq : ∀ μ, ∀ᶠ z in 𝓝 y,
      gauge z (parameter μ z) = gaugeRhs c.adjoint (c.contraction μ z.2) (rep μ z))
    (stokes : ∀ μ, ∀ᶠ z in 𝓝 y, pair z.2 (gauge z (parameter μ z)).1 = 0) :
    QuadraticHamiltonianData c :=
  ofSemiharmonicGauge m pair contraction_complex symmetric compatible antiunitary gauge rep
    parameter φ includeHiggs includeChangeType metric orthogonal
    (fun μ => (semiharmonic μ).mono fun _ ⟨p⟩ => p.firstOrderData) gaugeEq stokes

/-- A single family of isomonodromic representatives in the flat gauge
quotient gives the gauge corrections for both reconstruction equations. -/
def QuadraticHamiltonianData.ofIsomonodromicFamily {E U F T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (g : SmoothChartDataAt energy q transition field Z s y)
    (d : IsomonodromicGaugeFamily (Z := Z) (F := F) g.adjoint (fun μ x => g.contraction μ x.2) y)
    (atGauge : (d.complex y).doubleZero = g.gauge)
    (atRepresentative : ∀ μ, d.representative μ y = g.harmonic μ)
    (m : HarmonicRepresentativeData (g.withIsomonodromy d atGauge atRepresentative))
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, g.contraction (I • μ) = I • g.contraction μ)
    (symmetric : ∀ μ a b, pair a (g.contraction μ b) = pair b (g.contraction μ a))
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (g.adjoint.symm k)))
    (antiunitary : ∀ h k, @inner ℂ K _ (g.adjoint h) (g.adjoint k) =
      starRingEnd ℂ (@inner ℂ H _ h k))
    (φ : S → H × K → ℝ → T) (includeHiggs : K → T) (includeChangeType : H → T)
    (metric : ∀ Φ ψ, @inner ℝ T _ (includeHiggs Φ) (includeHiggs ψ) = (@inner ℂ K _ Φ ψ).re)
    (orthogonal : ∀ Φ h, @inner ℝ T _ (includeHiggs Φ) (includeChangeType h) = 0)
    (semiharmonic : ∀ μ, ∀ᶠ x in 𝓝 y,
      Nonempty (HitchinMetric.EnergyPath E U F (fun t => energy (s + t • μ,transition s (q s x)))
        (φ μ x) (includeHiggs x.2)
        (includeHiggs (d.representative μ x).2 + includeChangeType (g.contraction μ x.2))))
    (stokes : ∀ μ, ∀ᶠ x in 𝓝 y, pair x.2 ((d.complex x).doubleZero (d.parameter μ x)).1 = 0) :
    QuadraticHamiltonianData (g.withIsomonodromy d atGauge atRepresentative) :=
  ofHitchinMetric m pair contraction_complex symmetric compatible antiunitary
    (fun x => (d.complex x).doubleZero) d.representative d.parameter φ includeHiggs
    includeChangeType metric orthogonal semiharmonic d.gaugeEq stokes

/-- The isomonodromic reconstruction on a compact curve. The gauge
pairing in the energy derivative follows from the chart Stokes
calculation for the holomorphic Higgs field. -/
def QuadraticHamiltonianData.ofCompactSurface {E U F T X A B G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ X]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SmoothChartDataAt energy q transition field Z s y)
    (d : IsomonodromicGaugeFamily (Z := Z) (F := F) g.adjoint (fun μ x => g.contraction μ x.2) y)
    (atGauge : (d.complex y).doubleZero = g.gauge)
    (atRepresentative : ∀ μ, d.representative μ y = g.harmonic μ)
    (m : HarmonicRepresentativeData (g.withIsomonodromy d atGauge atRepresentative))
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, g.contraction (I • μ) = I • g.contraction μ)
    (symmetric : ∀ μ a b, pair a (g.contraction μ b) = pair b (g.contraction μ a))
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (g.adjoint.symm k)))
    (antiunitary : ∀ h k, @inner ℂ K _ (g.adjoint h) (g.adjoint k) =
      starRingEnd ℂ (@inner ℂ H _ h k))
    (φ : S → H × K → ℝ → T) (includeHiggs : K → T) (includeChangeType : H → T)
    (metric : ∀ Φ ψ, @inner ℝ T _ (includeHiggs Φ) (includeHiggs ψ) = (@inner ℂ K _ Φ ψ).re)
    (orthogonal : ∀ Φ h, @inner ℝ T _ (includeHiggs Φ) (includeChangeType h) = 0)
    (semiharmonic : ∀ μ, ∀ᶠ x in 𝓝 y,
      Nonempty (HitchinMetric.EnergyPath E U F (fun t => energy (s + t • μ,transition s (q s x)))
        (φ μ x) (includeHiggs x.2)
        (includeHiggs (d.representative μ x).2 + includeChangeType (g.contraction μ x.2))))
    (integration : SurfaceStokes.ChartIntegration (X := X) (A := A) (B := B))
    (trace : ∀ᶠ x in 𝓝 y, Nonempty
      (SurfaceStokes.HolomorphicGaugeTrace (G := G) integration pair (d.complex x).doubleZero x.2)) :
    QuadraticHamiltonianData (g.withIsomonodromy d atGauge atRepresentative) :=
  ofIsomonodromicFamily g d atGauge atRepresentative m pair contraction_complex symmetric
    compatible antiunitary φ includeHiggs includeChangeType metric orthogonal semiharmonic
    (fun μ => trace.mono fun x ⟨model⟩ => model.gaugePairing_eq_zero (d.parameter μ x))

end Reconstruction

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
