import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultLimit
import NonlinearBKNMorphism.Geometry.Correspondence.ScalarNormalization

/-!
# Closed range on locally exact scalar forms

Integral approximation in finitely many larger disks suffices. The
normalizations have bounded mass, and a vanishing limiting scale would
give a holomorphic function of mean zero and integral norm one.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Vanishing.Scalar Coupling.Global Bochner
universe u
attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace

variable {Y : ComplexManifold.{u}}
local notation "E" => Y.model
local notation "X" => Y.carrier

local notation "R" => 𝓘(ℝ,E)
local notation "τ" => Module.Basis.addHaar (realReference E)
local instance closedRangeRealDim : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model

variable {α : Y.carrier → Y.model →L[ℝ] ℂ}

private theorem scale_derivative {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    (t : ℝ) (c : ℂ) {f : B → ℂ} {x : B} (hf : DifferentiableAt ℝ f x) :
    barPart (fderiv ℝ (fun z => t • (f z - c)) x) = t • barPart (fderiv ℝ f x) := by
  have hd := (hf.hasFDerivAt.sub_const c).const_smul t
  erw [hd.fderiv]
  exact barPartCLM.map_smul t _

theorem PotentialDisk.error_scale (d : PotentialDisk (Y := Y) α)
    {f : X → ℂ} (hf : ContMDiff R 𝓘(ℝ,ℂ) ∞ f) (c : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    d.error (fun y => t • (f y - c)) t = t * d.error f 1 := by
  unfold error
  rw [← integral_const_mul]
  apply setIntegral_congr_fun d.compact_large.measurableSet
  intro z hz
  dsimp only [Function.comp_apply]
  have hd := scale_derivative t c ((d.smooth_pull hf z hz).differentiableAt (by simp))
  change ‖barPart (fderiv ℝ (fun w => t • ((f ∘ d.e.symm) w - c)) z) - _‖ = _
  rw [hd,one_smul]
  erw [← smul_sub t (barPart _) (inParameter _ _ _),norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

theorem SolvesAt.rescale {b : Y.carrier → ℂ} {a : ℝ} {x : Y.carrier}
    (hb : SolvesAt (Y := Y) α a x b) (ha : a ≠ 0) :
    SolvesAt (Y := Y) α 1 x (fun z => a⁻¹ • b z) := by
  refine ⟨((a⁻¹ • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff _).comp x hb.1,?_⟩
  have hd := (hb.1.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul a⁻¹
  have e : D E ℂ (fun z => a⁻¹ • b z) x = a⁻¹ • D E ℂ b x := hd.mfderiv
  rw [e,← barPartCLM_apply,map_smul,barPartCLM_apply,hb.2,inv_smul_smul₀ ha,one_smul]

open scoped Classical in
theorem solve_by_approximation [CompactSpace Y.carrier] [Nonempty Y.carrier]
    [PreconnectedSpace Y.carrier] {g : SuspendedMetric.Tensor Y}
    (h : SuspendedMetric.Kahler Y g)
    (u : Finset (PotentialDisk (Y := Y) α)) (hu : ∀ x : X, ∃ d ∈ u, x ∈ d.inside)
    (f : ℕ → X → ℂ) (hf : ∀ n, ContMDiff R 𝓘(ℝ,ℂ) ∞ (f n))
    (hz : ∀ d ∈ u, Tendsto (fun n => d.error (f n) 1) atTop (𝓝 0)) :
    ∃ b : X → ℂ, ContMDiff R 𝓘(ℝ,ℂ) ∞ b ∧ ∀ x, barPart (D E ℂ b x) = α x := by
  let _ := h.scalarVolume_locallyFinite
  let _ := h.scalarVolume_openPos
  choose t c ht hm hn using fun n => scalar_normalization h.scalarVolume (hf n).continuous
  obtain ⟨l,a,hl,ha⟩ := limit_of_scales t ht
  let F (n : ℕ) (y : X) := t n • (f n y - c n)
  have hF (n : ℕ) : ContMDiff R 𝓘(ℝ,ℂ) ∞ (F n) :=
    (t n • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.comp
      ((hf n).sub (contMDiff_const (c := c n)))
  have hb (n : ℕ) : (∫ y, ‖F n y‖ ∂h.scalarVolume) ≤ 1 :=
    (hn n).trans_le (sub_le_self _ (ht n).1.le)
  have he (d) (hd : d ∈ u) : Tendsto (fun n => d.error (F n) (t n)) (l : Filter ℕ) (𝓝 0) := by
    have heq := ha.mul ((hz d hd).mono_left hl)
    rw [mul_zero] at heq
    exact Tendsto.congr (fun n => (d.error_scale (hf n) (c n) _ (ht n).1.le).symm) heq
  obtain ⟨b,hc,hd,hs⟩ := scalar_limit h u hu hF ht ha hb he
  have hne : a ≠ 0 := by
    apply nondegenerate_limit ha (fun n => (hF n).continuous) hc hm hn hd
    intro h0
    subst a
    have hh : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ) b := fun y => (hs y).holomorphic
    exact ⟨b (Classical.arbitrary X),fun y => hh.apply_eq_of_compactSpace _ _⟩
  exact ⟨fun y => a⁻¹ • b y,fun y => ((hs y).rescale hne).1,
    fun y => ((hs y).rescale hne).2.trans (one_smul ℝ _)⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
