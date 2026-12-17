import ComplexFiberBundle.Geometry.Mabuchi.ScalarOnPerturbation
import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open WeakGeodesic OrbitMinimum ChernCircle

variable {Ω A B : Forms n Y} {u v : Y → ℝ}

/-- At time −s the perturbation of a potential is −2sa. -/
def perturbPotential (u : Y → ℝ) (a : Scalar n Y) (s : ℝ) : Y → ℝ :=
  u + (-2*s) • a.val

theorem perturbPotential_apply (u : Y → ℝ) (a : Scalar n Y) (s : ℝ) (y : Y) :
    perturbPotential u a s y = u y - 2 * s * a.val y := by
  rw [perturbPotential,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem perturb_represents (hu : RepresentsForm Ω A u) (a : Scalar n Y) {s : ℝ}
    (hs : Kahler (perturbForm A a (-s))) :
    RepresentsForm Ω (perturbForm A a (-s)) (perturbPotential u a s) := by
  have ha := RealGradient.potential_of_scalar a
  have hw : SmoothPotential (n := n) ((-2*s) • a.val) :=
    ⟨ha.1.const_smul (-2*s),fun c => (ha.2 c).const_smul (-2*s)⟩
  refine ⟨⟨hu.1.1.add hw.1,fun c => (hu.1.2 c).add (hw.2 c)⟩,hs,?_⟩
  intro c z hz p q
  have he : ddc (perturbPotential u a s) c z p q =
      ddc u c z p q + ddc ((-2*s) • a.val) c z p q :=
    curvature_add ((hu.1.2 c).contDiffAt (c.openDom.mem_nhds hz))
      ((hw.2 c).contDiffAt (c.openDom.mem_nhds hz)) p q
  rw [perturbForm_apply a _ c z hz,hu.2.2 c z hz,he,ddc_smul_real ha _ c z hz]
  ring

variable [CompactSpace Y]

theorem perturbPotential_bound (u : Y → ℝ) (a : Scalar n Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s y, |perturbPotential u a s y - u y| ≤ C * |s| := by
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image a.property.1.abs.continuousOn
  refine ⟨2 * max 0 b,by positivity,fun s y => ?_⟩
  have h : |a.val y| ≤ max 0 b :=
    (hb (mem_image_of_mem _ (mem_univ y))).trans (le_max_right _ _)
  rw [perturbPotential_apply,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_right_comm]
  gcongr

theorem perturbPotential_near (u : Y → ℝ) (a : Scalar n Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |perturbPotential u a s y - u y| ≤ ε := by
  obtain ⟨C,_,hc⟩ := perturbPotential_bound u a
  have ht : ContinuousAt (fun s : ℝ => C * |s|) 0 :=
    continuousAt_const.mul continuousAt_id.abs
  have hn : C * |(0:ℝ)| < ε := by simpa only [abs_zero,mul_zero] using hε
  filter_upwards [ht.eventually (gt_mem_nhds hn)] with s hs y
  exact (hc s y).trans (le_of_lt hs)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem perturb_endpoint (hΩ : Kahler Ω) (hu : RepresentsForm Ω A u) (a : Scalar n Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      Endpoint Ω (perturbPotential u a s) ∧
      RepresentsForm Ω (perturbForm A a (-s)) (perturbPotential u a s) ∧
      ∀ y, |perturbPotential u a s y - u y| ≤ ε := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_id (x := (0:ℝ))).neg.tendsto
    change Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 (-(0:ℝ))) at h
    rwa [neg_zero] at h
  filter_upwards [hn.eventually (perturbForm_regular hu.2.1 a),
    perturbPotential_near u a hε] with s hs hn'
  have hp := perturb_represents hu a (s := s) hs.2.1
  exact ⟨⟨hΩ,hp.1,_,hp.2⟩,hp,hn'⟩

/-- Perturb the two endpoints using the same parameter. The bound on
their difference may be chosen independently of the perturbing directions. -/
theorem perturb_endpoints (hΩ : Kahler Ω) (hu : RepresentsForm Ω A u)
    (hv : RepresentsForm Ω B v) (a b : Scalar n Y) {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y, |u y - v y| ≤ M) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      Endpoint Ω (perturbPotential u a s) ∧ Endpoint Ω (perturbPotential v b s) ∧
      RepresentsForm Ω (perturbForm A a (-s)) (perturbPotential u a s) ∧
      RepresentsForm Ω (perturbForm B b (-s)) (perturbPotential v b s) ∧
      (∀ y, |perturbPotential u a s y - u y| ≤ ε) ∧
      (∀ y, |perturbPotential v b s y - v y| ≤ ε) ∧
      (∀ y, |perturbPotential u a s y - perturbPotential v b s y| ≤ M + 2 * ε) ∧
      (∀ y, |perturbPotential u a s y - perturbPotential v b s y| ≤ M + 2) := by
  have hd : 0 < min ε 1 := lt_min hε one_pos
  filter_upwards [perturb_endpoint hΩ hu a hd,perturb_endpoint hΩ hv b hd]
    with s hs ht
  have hu' (y) := hs.2.2 y
  have hv' (y) := ht.2.2 y
  have he (y) : |perturbPotential u a s y - perturbPotential v b s y| ≤ M + 2 * min ε 1 := by
    have h₀ := abs_le.mp (hM y)
    have h₁ := abs_le.mp (hu' y)
    have h₂ := abs_le.mp (hv' y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hs.1,ht.1,hs.2.1,ht.2.1,fun y => (hu' y).trans (min_le_left _ _),
    fun y => (hv' y).trans (min_le_left _ _),fun y => (he y).trans ?_,
    fun y => (he y).trans ?_⟩
  · linarith only [min_le_left ε (1:ℝ)]
  · linarith only [min_le_right ε (1:ℝ)]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
