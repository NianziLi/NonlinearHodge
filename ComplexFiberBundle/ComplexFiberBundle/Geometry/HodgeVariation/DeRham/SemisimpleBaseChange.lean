import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleReconstruction
import ComplexFiberBundle.Geometry.Energy.EnergyBaseChange

/-! # Pulling both smooth-locus reconstruction formulas back along a base map -/

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

universe u
variable {P S V W H K Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

/-- The Higgs coefficient under a change of base uses the derivative of
the base map on its tangent argument. -/
def pullField (g : P → S) (field : S → S → W → W) (p μ : P) (w : W) : W :=
  field (g p) (fderiv ℝ g p μ) w

private theorem baseDiff_I {g : P → S} {p : P} (hg : ContDiffAt ℂ 2 g p) (μ : P) :
    fderiv ℝ g p (Complex.I • μ) = Complex.I • fderiv ℝ g p μ := by
  rw [(hg.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
  change fderiv ℂ g p (Complex.I • μ) = Complex.I • fderiv ℂ g p μ
  exact (fderiv ℂ g p).map_smul Complex.I μ

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedSpace ℂ W] in
/-- The vertical coefficient of the flat lift pulls back by the ordinary chain rule. -/
theorem flatCoefficient_pullback (g : P → S) (transition : S → W → V) (p μ : P) (w : W)
    (e : W ≃L[ℝ] V) (hg : DifferentiableAt ℝ g p)
    (ht : DifferentiableAt ℝ (fun s => transition s w) (g p)) :
    flatCoefficient (transition ∘ g) p w e μ =
      flatCoefficient transition (g p) w e (fderiv ℝ g p μ) := by
  have h := (ht.hasFDerivAt.comp p hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun b => (transition ∘ g) b w) p = _ at h
  unfold flatCoefficient
  rw [h]
  rfl

omit [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S] in
private theorem energyRate_pullback_germ {g : P → S} {p : P} {energy : S × V → ℝ} {x : V}
    (hg : DifferentiableAt ℝ g p) (hE : ContDiffAt ℝ 2 energy (g p,x)) (μ : P) :
    energyRate (pullEnergy g energy) p μ =ᶠ[𝓝 x]
      energyRate energy (g p) (fderiv ℝ g p μ) := by
  have H : ContinuousAt (fun z : V => (g p,z)) x := continuousAt_const.prodMk continuousAt_id
  have near := H.tendsto.eventually (hE.eventually (by simp))
  exact near.mono fun z hz => energyRate_pullback g energy p μ z hg (hz.differentiableAt (by norm_num))

namespace SmoothChartAt

variable {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
variable {field : S → S → W → W} {g : P → S} {p : P} {y : H × K}
variable (c : SmoothChartAt energy q transition field Z (g p) y)

/-- The same geometric data give a smooth chart model for the pullback.
The gauge, Hamiltonian and Levi identities are transported along the
derivative of the holomorphic base map. -/
def pullback (hg : ContDiffAt ℂ 2 g p) :
    SmoothChartAt (pullEnergy g energy) (q ∘ g) (transition ∘ g) (pullField g field) Z p y := by
  have hr := hg.restrict_scalars ℝ
  have hdr := hr.differentiableAt (by norm_num)
  let w := q (g p) y
  let x := transition (g p) w
  have ht : DifferentiableAt ℝ (fun s => transition s w) (g p) :=
    (c.transition_smooth.comp (g p) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have he (μ : P) := flatCoefficient_pullback g transition p μ w c.comparison hdr ht
  refine {
    comparison := c.comparison
    transition_smooth := c.transition_smooth.comp (p,w) ((hr.comp (p,w) contDiffAt_fst).prodMk contDiffAt_snd)
    vertical_derivative := c.vertical_derivative
    quotient_smooth := c.quotient_smooth
    energy_smooth := c.energy_smooth.comp (p,x) ((hr.comp (p,x) contDiffAt_fst).prodMk contDiffAt_snd)
    A := c.A
    B := c.B
    AFamily := c.AFamily
    AFamily_at := c.AFamily_at
    AFamily_differentiable := c.AFamily_differentiable
    A_square := c.A_square
    B_on_chart := c.B_on_chart
    anticommute := c.anticommute
    A_orthogonal := c.A_orthogonal
    B_orthogonal := c.B_orthogonal
    fiber_potential := by
      intro a b
      change productLeviForm (pullEnergy g energy) baseJ c.AFamily (p,x) (0,a) (0,b) = _
      rw [productLeviForm_pullback_vertical g energy baseJ baseJ c.AFamily p x b (0,a) hr
        c.energy_smooth c.AFamily_differentiable (baseDiff_I hg),map_zero]
      exact c.fiber_potential a b
    contraction := fun μ => c.contraction (fderiv ℝ g p μ)
    contraction_I := ?_
    field_smooth := fun μ => c.field_smooth (fderiv ℝ g p μ)
    field_descends := fun μ => c.field_descends (fderiv ℝ g p μ)
    adjoint := c.adjoint
    gauge := c.gauge
    tangent := c.tangent
    tangent_on_configuration := fun μ => c.tangent_on_configuration (fderiv ℝ g p μ)
    harmonic := c.harmonic ∘ fderiv ℝ g p
    gaugeParameter := c.gaugeParameter ∘ fderiv ℝ g p
    ctw_gauge := fun μ => c.ctw_gauge (fderiv ℝ g p μ)
    harmonic_action := ?_
    hamiltonian := c.hamiltonian ∘ fderiv ℝ g p
    hamiltonian_smooth := fun μ => c.hamiltonian_smooth (fderiv ℝ g p μ)
    ctw_hamiltonian := fun μ => c.ctw_hamiltonian (fderiv ℝ g p μ)
    ctw_energy_re := ?_
    ctw_energy_im := ?_ }
  · intro μ
    rw [baseDiff_I hg]
    exact c.contraction_I (fderiv ℝ g p μ)
  · intro μ
    let L := flatCoefficient (transition ∘ g) p w c.comparison
    let L' := flatCoefficient transition (g p) w c.comparison
    have h : antiholomorphicPart L μ = antiholomorphicPart L' (fderiv ℝ g p μ) := by
      unfold antiholomorphicPart
      rw [he μ,he (Complex.I • μ),baseDiff_I hg]
    change c.A (c.comparison (antiholomorphicPart L μ)) =
      c.comparison (c.tangent ((LinearMap.range c.gauge).mkQ
        (harmonicJ c.adjoint ((2 : ℂ)⁻¹ •
          (c.harmonic (fderiv ℝ g p μ) + Complex.I • c.harmonic (fderiv ℝ g p (Complex.I • μ)))))))
    rw [h,baseDiff_I hg]
    exact c.harmonic_action (fderiv ℝ g p μ)
  · intro μ
    exact (energyRate_pullback_germ hdr c.energy_smooth μ).trans (c.ctw_energy_re _)
  · intro μ
    have h := energyRate_pullback_germ hdr c.energy_smooth (Complex.I • μ)
    rw [baseDiff_I hg μ] at h
    exact h.trans (c.ctw_energy_im _)

/-- Both semisimple reconstruction equations therefore hold in the
pulled-back smooth chart, including the commutation of the Higgs fields. -/
theorem pullback_reconstruction (hg : ContDiffAt ℂ 2 g p) :
    (c.pullback hg).Reconstruction := (c.pullback hg).reconstruction

end SmoothChartAt

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
