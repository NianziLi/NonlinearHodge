import ComplexFiberBundle.Geometry.HarmonicMetrics.MetricGaugeRegularity
import ComplexFiberBundle.Geometry.ComplexBundles.HermitianEvaluation
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smoothness of the harmonic metric across the base in local homogeneous-space lifts -/

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace NonlinearHodge.PaperGeometry.SuspendedMetric

universe u
variable {G Γ E : Type u} [Group G] [Group Γ] [MulAction Γ E]
variable (Y : ComplexManifold.{u}) [MulAction G Y.carrier]
  (hol : ∀ g : G, MDifferentiable (𝓘(ℂ,Y.model)) (𝓘(ℂ,Y.model)) (fun y : Y.carrier => (g • y : Y.carrier)))
local instance : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
variable (form : Tensor Y)
local notation "K" => @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) form
variable {B VG VQ VE : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup VG] [NormedSpace ℝ VG] [TopologicalSpace G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ,VG) ∞ G]
  [NormedAddCommGroup VQ] [NormedSpace ℝ VQ]
  [NormedAddCommGroup VE] [NormedSpace ℝ VE] [TopologicalSpace E] [ChartedSpace VE E]

/-- Smoothness of a family of fiber coordinate changes obtained by composing
the lifted harmonic map, inversion in the Lie group, its smooth action, and
the fiber chart. All differentiability on the base side is real. -/
theorem smooth_gauge_action {Q : Type u} [TopologicalSpace Q] [ChartedSpace VQ Q]
    (h : B → Q) (localLift : Q → G)
    (φ : Y.model → Y.carrier) (ψ : Y.carrier → Y.model) (p : B × Y.model)
    (hh : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,VQ) ∞ h p.1)
    (hl : ContMDiffAt 𝓘(ℝ,VQ) 𝓘(ℝ,VG) ∞ localLift (h p.1))
    (act : ContMDiff (𝓘(ℝ,VG).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
      (fun q : G × Y.carrier => q.1 • q.2))
    (hf : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ φ p.2)
    (hj : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ ψ ((localLift (h p.1))⁻¹ • φ p.2)) :
    ContDiffAt ℝ ∞ (fun q : B × Y.model => ψ ((localLift (h q.1))⁻¹ • φ q.2)) p := by
  have hp : ContMDiffAt 𝓘(ℝ,B × Y.model) 𝓘(ℝ,B) ∞ (fun q : B × Y.model => q.1) p :=
    contDiffAt_fst.contMDiffAt
  have hz : ContMDiffAt 𝓘(ℝ,B × Y.model) 𝓘(ℝ,Y.model) ∞ (fun q : B × Y.model => q.2) p :=
    contDiffAt_snd.contMDiffAt
  have hg := ((hl.comp p.1 hh).comp p hp).inv
  exact (hj.comp p (act.contMDiffAt.comp p (hg.prodMk (hf.comp p hz)))).contDiffAt

/-- In actual source and target fiber charts the descended coefficients are
jointly smooth. The local lift is a smooth section of G→G/K; the coordinate
action is derived from the Lie action and the smooth harmonic map. -/
theorem smooth_descended_of_local_lift
    [ChartedSpace VQ (G ⧸ @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) form)]
    (H : E → G ⧸ K) (σ : B → E) (localLift : G ⧸ K → G)
    (source target : OpenPartialHomeomorph Y.carrier Y.model) (p : B × Y.model) (u v : Y.model)
    (hσ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,VE) ∞ σ p.1)
    (hH : ContMDiffAt 𝓘(ℝ,VE) 𝓘(ℝ,VQ) ∞ H (σ p.1))
    (sectionSmooth : ContMDiffAt 𝓘(ℝ,VQ) 𝓘(ℝ,VG) ∞ localLift (H (σ p.1)))
    (sectionRight : ∀ᶠ k in 𝓝 (H (σ p.1)), QuotientGroup.mk (localLift k) = k)
    (act : ContMDiff (𝓘(ℝ,VG).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
      (fun q : G × Y.carrier => q.1 • q.2))
    (φReal : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ source.symm p.2)
    (φHol : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) source.symm source.target)
    (ψReal : ContMDiffOn 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ target target.source)
    (ψHol : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) target target.source)
    (ψInvHol : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) target.symm target.target)
    (src : p.2 ∈ source.target)
    (dst : (localLift (H (σ p.1)))⁻¹ • source.symm p.2 ∈ target.source)
    (good : Kahler Y form) :
    ContDiffAt ℝ ∞ (fun q : B × Y.model =>
      coefficient Y (family Y hol form H (σ q.1)) source.symm u v q.2) p := by
  let g := fun b => localLift (H (σ b))
  let F := fun q : B × Y.model => (g q.1)⁻¹ • source.symm q.2
  let a := fun q => target (F q)
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,VG) ∞ g p.1 :=
    (sectionSmooth.comp (σ p.1) hH).comp p.1 hσ
  have hc : ContinuousAt F p := by
    have pair : ContinuousAt (fun q : B × Y.model => ((g q.1)⁻¹, source.symm q.2)) p :=
      (hg.inv.continuousAt.comp continuous_fst.continuousAt).prodMk
        (φReal.continuousAt.comp continuous_snd.continuousAt)
    exact act.continuous.continuousAt.comp pair
  have hdst : ∀ᶠ q in 𝓝 p, F q ∈ target.source := hc (target.open_source.mem_nhds dst)
  have hsrc : ∀ᶠ q : B × Y.model in 𝓝 p, q.2 ∈ source.target :=
    continuous_snd.continuousAt (source.open_target.mem_nhds src)
  have hφ' {z} (hz : z ∈ source.target) :=
    (φHol z hz).mdifferentiableAt (source.open_target.mem_nhds hz)
  have smooth : ContDiffAt ℝ ∞ a p := smooth_gauge_action Y (H ∘ σ) localLift source.symm target p
    (hH.comp _ hσ) sectionSmooth act φReal (ψReal.contMDiffAt (target.open_source.mem_nhds dst))
  apply descended_coefficient_smooth Y hol form H σ g source.symm target.symm a p u v
  · exact ((hH.comp _ hσ).continuousAt.comp continuous_fst.continuousAt).eventually
      (sectionRight.mono (fun _ h => h.symm))
  · filter_upwards [hdst,hsrc] with q hq hz
    have hcont : ContinuousAt (fun z => (g q.1)⁻¹ • source.symm z) q.2 :=
      (hol (g q.1)⁻¹ _).continuousAt.comp (hφ' hz).continuousAt
    filter_upwards [hcont (target.open_source.mem_nhds hq)] with z hm
    exact (target.left_inv hm).symm
  · filter_upwards [hdst,hsrc] with q hq hz
    refine ⟨hφ' hz, ?_, (ψInvHol _ (target.map_source hq)).mdifferentiableAt
      (target.open_target.mem_nhds (target.map_source hq))⟩
    have ha := ((ψHol _ hq).mdifferentiableAt (target.open_source.mem_nhds hq)).comp q.2
      ((hol (g q.1)⁻¹ (source.symm q.2)).comp q.2 (hφ' hz))
    exact ha.differentiableAt
  · exact smooth
  · exact (Kahler.smooth_evaluation Y good target.open_target target.symm ψInvHol).contDiffAt ((target.open_target.prod isOpen_univ).mem_nhds
      ⟨target.map_source dst, Set.mem_univ _⟩)

end NonlinearHodge.PaperGeometry.SuspendedMetric
