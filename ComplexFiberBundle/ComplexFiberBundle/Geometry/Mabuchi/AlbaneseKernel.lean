import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseOneForms

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

/-- Holomorphic one-forms, with their complex-linear evaluations and
the transformation law on overlapping holomorphic charts. -/
def HolomorphicOne (α : Patch n Y → E → StrongDual ℂ E) : Prop :=
  (∀ c z, z ∈ c.dom → ∀ v, DifferentiableAt ℂ (fun t => α c t v) z) ∧
  ∀ c d z, z ∈ c.dom → c.param z ∈ chartSet d → ∀ v,
    α d (changeParam c d z) (fderiv ℂ (changeParam c d) z v) = α c z v

/-- Vanishing of every holomorphic one-form on the infinitesimal action,
the infinitesimal condition for the Albanese kernel. -/
def KillsOneForms (X : Patch n Y → E → E) : Prop :=
  ∀ α, HolomorphicOne α → ∀ c z, z ∈ c.dom → α c z (X c z) = 0

def complexifyOne (b : OneForm n Y) (c : Patch n Y) (z : E) : StrongDual ℂ E :=
  StrongDual.extendRCLike (b c z)

theorem complexifyOne_apply (b : OneForm n Y) (c : Patch n Y) (z v : E) :
    complexifyOne b c z v = (b c z v : ℂ) - Complex.I * (b c z (Complex.I • v) : ℂ) := rfl

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {b : OneForm n Y}

/-- If b and b ∘ J are closed, b − i b ∘ J is holomorphic.
Both closedness equations are used for the Cauchy–Riemann identity. -/
theorem holomorphic_complexify (hb : SmoothCovectorField b)
    (hc : ClosedOne b) (hr : ClosedOne (rotate b)) : HolomorphicOne (complexifyOne b) := by
  constructor
  · intro c z hz v
    have d := (hb.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
    have e (w : E) :
        fderiv ℝ (b c) z (Complex.I • w) v = fderiv ℝ (b c) z w (Complex.I • v) := by
      have t := hr c z hz v w
      rw [localExterior,altJet_apply,rotate_derivative d,rotate_derivative d] at t
      exact (sub_eq_zero.mp (hc c z hz (Complex.I • w) v)).trans (sub_eq_zero.mp t)
    have da (u : E) := Complex.ofRealCLM.hasFDerivAt.comp z
      (d.hasFDerivAt.clm_apply (hasFDerivAt_const u z (𝕜 := ℝ)))
    have df := (da v).fun_sub ((da (Complex.I • v)).const_mul Complex.I)
    have hs : DifferentiableAt ℝ (fun t => complexifyOne b c t v) z := df.differentiableAt
    refine (differentiableAt_iff_restrictScalars ℝ hs).mpr
      ⟨StrongDual.extendRCLike ((fderiv ℝ (b c) z).flip v),?_⟩
    have eq : fderiv ℝ (fun t => complexifyOne b c t v) z = _ := df.fderiv
    rw [eq]
    apply ContinuousLinearMap.ext
    intro w
    change (fderiv ℝ (b c) z w v : ℂ) - Complex.I *
      (fderiv ℝ (b c) z (Complex.I • w) v : ℂ) = _
    simp only [e,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,add_apply,zero_add,sub_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,smul_apply]
  · intro c d z hz hi v
    have hs := allPatchesSmooth c
    have ht := allPatchesSmooth d
    have h := ((overlap_transition hs ht hz hi).differentiableAt
      (by simp)).hasFDerivAt.restrictScalars ℝ
    have t (w : E) : b d (changeParam c d z) (fderiv ℂ (changeParam c d) z w) = b c z w := by
      have p := hb.2 c d hs ht z hz hi w
      rwa [h.fderiv] at p
    rw [complexifyOne_apply,complexifyOne_apply,t,← map_smul,t]

theorem vanishing_rotate {X : Patch n Y → E → E} (hX : KillsOneForms X)
    (hb : SmoothCovectorField b) (hc : ClosedOne b) (hr : ClosedOne (rotate b))
    (c : Patch n Y) (z : E) (hz : z ∈ c.dom) : rotate b c z (X c z) = 0 := by
  have e := congrArg Complex.im (hX _ (holomorphic_complexify hb hc hr) c z hz)
  simpa [complexifyOne_apply,rotate,J_apply] using e

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
