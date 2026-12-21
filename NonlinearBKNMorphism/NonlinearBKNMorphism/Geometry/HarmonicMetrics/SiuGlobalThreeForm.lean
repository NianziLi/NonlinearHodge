import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuChangeOfCoordinates
import NonlinearBKNMorphism.Geometry.Coverings.SmoothHomotopyPrimitive
import Mathlib.Topology.Covering.Basic

open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD transition)
open scoped Manifold

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


local instance glueTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance glueModule : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule


variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X D₀ Γ : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace D₀] {π : D₀ → X}


/-- Work on a germ of a local lift, with no trivialization required on
the entire chart. -/
abbrev LiftGerm (π : D₀ → X) (p : X) (z : E) (τ : E → D₀) : Prop :=
  ∀ᶠ w in 𝓝 z, ContinuousAt τ w ∧ π (τ w) = (chartAt E p).symm w

omit [NormedSpace ℝ E] in
theorem existsLiftGerm (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (p : X) {z : E} (hz : z ∈ (chartAt E p).target) :
    ∃ τ : E → D₀, LiftGerm π p z τ := by
  obtain ⟨d,hd⟩ := hs ((chartAt E p).symm z)
  let e := hc.isLocalHomeomorph.localInverseAt d
  have h : (chartAt E p).symm z ∈ e.source := by
    rw [← hd]
    exact hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  refine ⟨e ∘ (chartAt E p).symm,?_⟩
  unfold LiftGerm
  have h' := (chartAt E p).continuousAt_symm hz
  filter_upwards [(chartAt E p).open_target.mem_nhds hz,
    h'.eventually (e.open_source.eventually_mem h)] with w hw hw'
  refine ⟨(e.continuousAt hw').comp ((chartAt E p).continuousAt_symm hw),?_⟩
  have he : ⇑e.symm = π := hc.isLocalHomeomorph.localInverseAt_symm d
  rw [← he,Function.comp_apply,e.left_inv hw']

variable [SMul Γ D₀] [ContinuousConstSMul Γ D₀]

omit [NormedSpace ℝ E] in
private theorem lift_agreement (hc : IsCoveringMap π)
    (hπ : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (htrans : ∀ a b : D₀, π b = π a → ∃! γ : Γ, γ • a = b)
    {p q : X} {z : E} {τ σ : E → D₀}
    (hz : z ∈ (chartAt E p).target)
    (hq : (chartAt E p).symm z ∈ (chartAt E q).source)
    (ht : LiftGerm π p z τ) (hs : LiftGerm π q (transition p q z) σ) :
    ∃ γ : Γ, ∀ᶠ w in 𝓝 z, τ w = γ • σ (transition p q w) := by
  unfold LiftGerm at ht hs
  let f := transition (E := E) p q
  have hf : ContinuousAt f z :=
    ((chartAt E q).continuousAt hq).comp ((chartAt E p).continuousAt_symm hz)
  have heq : π (τ z) = π (σ (f z)) := by
    rw [ht.self_of_nhds.2,show π (σ (f z)) = _ from hs.self_of_nhds.2]
    exact ((chartAt E q).left_inv hq).symm
  obtain ⟨γ,hγ,_⟩ := htrans _ _ heq
  obtain ⟨U,hU,hd,hinj⟩ := hc.isLocalHomeomorph.isLocallyInjective (τ z)
  have hg : ContinuousAt (fun w => γ • σ (f w)) z :=
    (hs.self_of_nhds.1.comp hf).const_smul γ
  have hγ' : γ • σ (f z) ∈ U := hγ.symm ▸ hd
  refine ⟨γ,?_⟩
  filter_upwards [ht,hf.eventually hs,
    ((chartAt E p).continuousAt_symm hz).eventually ((chartAt E q).open_source.eventually_mem hq),
    ht.self_of_nhds.1.eventually (hU.eventually_mem hd),
    hg.eventually (hU.eventually_mem hγ')] with w hw hs' hw' h₁ h₂
  refine hinj h₁ h₂ ?_
  rw [hπ,hw.2,hs'.2]
  exact ((chartAt E q).left_inv hw').symm


variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℝ,E) ∞ X]

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
private theorem change_I (J : E →L[ℝ] E) (hJ : ∀ v, J v = Complex.I • v)
    {p q : X} {z : E} (hz : z ∈ (chartAt E p).target)
    (hq : (chartAt E p).symm z ∈ (chartAt E q).source) :
    ∀ᶠ y in 𝓝 z, ∀ w, fderiv ℝ (transition p q) y (J w) =
      J (fderiv ℝ (transition p q) y w) := by
  filter_upwards [(chartAt E p).open_target.mem_nhds hz,
    ((chartAt E p).continuousAt_symm hz).eventually ((chartAt E q).open_source.eventually_mem hq)]
    with y hy hy'
  have he : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E p).symm y :=
    (mdifferentiable_chart p).mdifferentiableAt_symm hy
  have hx : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E q) ((chartAt E p).symm y) :=
    (mdifferentiable_chart q).mdifferentiableAt hy'
  have h : DifferentiableAt ℂ (transition p q) y :=
    mdifferentiableAt_iff_differentiableAt.mp (hx.comp y he)
  intro v
  rw [hJ,hJ,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (transition p q) y) Complex.I v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] in
private theorem smooth_change {p q : X} {z : E} (hz : z ∈ (chartAt E p).target)
    (hq : (chartAt E p).symm z ∈ (chartAt E q).source) :
    ContDiffAt ℝ ∞ (transition p q) z := by
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  have hx : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E q) ((chartAt E p).symm z) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E q).open_source.mem_nhds hq)
  exact contMDiffAt_iff_contDiffAt.mp (hx.comp z he)

/-- The scalar form on the base obtained from any flat local lift of a
matrix metric. We require no section over a full coordinate chart. -/
theorem globalThreeForm (J : E →L[ℝ] E) (hJ : ∀ v, J v = Complex.I • v)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (htrans : ∀ a b : D₀, π b = π a → ∃! γ : Γ, γ • a = b)
    (H R : D₀ → HMat n)
    (hframe : ∀ γ : Γ, ∃ A Q : HMat n, A * Q = 1 ∧ ∀ d, H (γ • d) = Aᴴ * H d * A)
    (hi : ∀ d, H d * R d = 1)
    (hlocal : ∀ (p : X) (z : E), z ∈ (chartAt E p).target → ∀ τ : E → D₀,
      LiftGerm π p z τ → ContDiffAt ℝ ∞ (H ∘ τ) z ∧ ContDiffAt ℝ ∞ (R ∘ τ) z) :
    ∃ C₀ : X → E → E → E → ℝ,
      ∀ (p : X) (z : E), z ∈ (chartAt E p).target → ∀ τ : E → D₀,
        LiftGerm π p z τ → ∀ᶠ w in 𝓝 z, ∀ u v s : E,
          C₀ ((chartAt E p).symm w) (chartD p w u) (chartD p w v) (chartD p w s) =
          C J (reductionForm (H ∘ τ) (R ∘ τ)) w u v s := by
  choose σ hσ using fun p : X =>
    existsLiftGerm hc hs p ((chartAt E p).map_source (mem_chart_source E p))
  let C₀ (p : X) :=
    C J (reductionForm (H ∘ σ p) (R ∘ σ p)) (chartAt E p p)
  refine ⟨C₀,?_⟩
  intro p z hz τ ht
  unfold LiftGerm at ht
  filter_upwards [(chartAt E p).open_target.mem_nhds hz,ht.eventually_nhds] with w hw hτ
  let q := (chartAt E p).symm w
  have hq : (chartAt E p).symm w ∈ (chartAt E q).source := mem_chart_source E q
  obtain ⟨γ,hγ⟩ := lift_agreement hc hπ htrans hw hq hτ (hσ q)
  obtain ⟨A,Q,hA,hg⟩ := hframe γ
  obtain ⟨h₁,h₂⟩ := hlocal q (chartAt E q q)
    ((chartAt E q).map_source (mem_chart_source E q)) (σ q) (hσ q)
  obtain ⟨h₃,h₄⟩ := hlocal p w hw τ hτ
  have he : ∀ᶠ y in 𝓝 w, (H ∘ τ) y = Aᴴ * (H ∘ σ q) (transition p q y) * A := by
    filter_upwards [hγ] with y hy
    rw [Function.comp_apply,hy,hg]
    rfl
  intro u v s
  exact (C_reduction (F := transition p q) (H := H ∘ σ q) (R := R ∘ σ q)
    (H' := H ∘ τ) (R' := R ∘ τ)
    (smooth_change hw hq) h₁ h₂ h₃ h₄
    (Eventually.of_forall fun _ => hi _) (Eventually.of_forall fun _ => hi _)
    hA (change_I J hJ hw hq) he u v s).symm

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
