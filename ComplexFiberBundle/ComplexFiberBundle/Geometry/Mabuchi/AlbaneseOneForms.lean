import ComplexFiberBundle.Geometry.KahlerFibrations.ExactRealPotential
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRigidity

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

/-- Right composition of a real one-form with the complex structure. -/
def rotate (a : OneForm n Y) : OneForm n Y := fun c z => (a c z).comp (J n)

def ClosedOne (a : OneForm n Y) : Prop :=
  ∀ c, ∀ z ∈ c.dom, ∀ v w, localExterior (a c) z v w = 0

def differential (u : Y → ℝ) : OneForm n Y := fun c => fderiv ℝ (u ∘ c.param)

theorem smooth_rotate {a : OneForm n Y} (ha : SmoothCovectorField a) :
    SmoothCovectorField (rotate a) := by
  constructor
  · intro c hc z hz
    exact (ha.1 c hc z hz).clm_comp contDiffAt_const
  · intro c d hc hd z hz hi v
    change a d _ (Complex.I • fderiv ℝ (changeParam c d) z v) = a c z (Complex.I • v)
    rw [← change_complex hc hd hz hi]
    exact ha.2 c d hc hd z hz hi _

theorem smooth_differential {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    SmoothCovectorField (differential (n := n) u) := by
  constructor
  · intro c _ z hz
    exact ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).fderiv_right (by simp)
  · intro c d hc hd z hz hi v
    have h : (u ∘ c.param) =ᶠ[𝓝 z] (u ∘ d.param) ∘ changeParam c d := by
      filter_upwards [(c.hol _ hz).continuousAt (d.openImage.mem_nhds hi)] with y hy
      exact congrArg u (readSpec d hy).2.1.symm
    have hg := ((overlap_transition hc hd hz hi).differentiableAt (by simp)).restrictScalars ℝ
    have hy : changeParam c d z ∈ d.dom := (readSpec d hi).1
    have ht := ((hu.2 d).contDiffAt (d.openDom.mem_nhds hy)).differentiableAt (by simp)
    unfold differential
    rw [h.fderiv_eq,fderiv_comp z ht hg]
    rfl

theorem differential_closed {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    ClosedOne (differential (n := n) u) := by
  intro c z hz v w
  rw [localExterior,altJet_apply]
  exact sub_eq_zero.mpr (((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).isSymmSndFDerivAt
    (by simp) v w)

theorem rotate_derivative {a : OneForm n Y} {c : Patch n Y} {z : E}
    (ha : DifferentiableAt ℝ (a c) z) (v w : E) :
    fderiv ℝ (rotate a c) z v w = fderiv ℝ (a c) z v (Complex.I • w) := by
  let L : Covector n →L[ℝ] Covector n :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip (J n)
  change fderiv ℝ (L ∘ a c) z v w = _
  rw [(L.hasFDerivAt.comp z ha.hasFDerivAt).fderiv]
  rfl

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {a : OneForm n Y} {om : Forms n Y}

/-- For a closed real one-form a, d(a ∘ J) has type (1,1). -/
theorem rotate_type (ha : SmoothCovectorField a) (h : ClosedOne a)
    (c : Patch n Y) (z : E) (hz : z ∈ c.dom) (v w : E) :
    localExterior (rotate a c) z (Complex.I • v) (Complex.I • w) =
      localExterior (rotate a c) z v w := by
  have hd := (ha.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
  have symm (p q : E) : fderiv ℝ (a c) z p q = fderiv ℝ (a c) z q p :=
    sub_eq_zero.mp (h c z hz p q)
  simp only [localExterior,altJet_apply,rotate_derivative hd,smul_smul,Complex.I_mul_I,
    neg_smul,one_smul,map_neg]
  rw [symm (Complex.I • v) w,symm (Complex.I • w) v]
  ring

variable [CompactSpace Y] [T2Space Y]

/-- Subtracting an exact form from a closed one-form leaves a residual
whose real and imaginary components are both closed. -/
theorem splitClosed (ho : Kahler om) (ha : SmoothCovectorField a) (h : ClosedOne a) :
    ∃ (f : Y → ℝ) (b : OneForm n Y),
      SmoothPotential (n := n) f ∧ SmoothCovectorField b ∧ ClosedOne b ∧
      ClosedOne (rotate b) ∧ ∀ c z, a c z = b c z + differential f c z := by
  obtain ⟨u,hu,he⟩ := exactRealPotential ho (smooth_rotate ha) (rotate_type ha h)
  let f := fun y => (-(2:ℝ)⁻¹) * u y
  have hf : SmoothPotential (n := n) f :=
    ⟨continuous_const.mul hu.1,fun c => contDiffOn_const.mul (hu.2 c)⟩
  let b := fun c z => a c z - differential f c z
  have hd := smooth_differential hf
  have hb : SmoothCovectorField b := by
    constructor
    · exact fun c hc z hz => (ha.1 c hc z hz).sub (hd.1 c hc z hz)
    · intro c d hc hd' z hz hi v
      simp only [b,sub_apply,ha.2 c d hc hd' z hz hi v,hd.2 c d hc hd' z hz hi v]
  refine ⟨f,b,hf,hb,?_,?_,fun c z => (sub_add_cancel _ _).symm⟩
  · intro c z hz v w
    have h₁ := (ha.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
    have h₂ := (hd.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
    have h₃ : fderiv ℝ (b c) z = fderiv ℝ (a c) z - fderiv ℝ (differential f c) z :=
      (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
    have p := h c z hz v w
    have q := differential_closed hf c z hz v w
    simp only [localExterior,altJet_apply,h₃,sub_apply] at p q ⊢
    linarith
  · intro c z hz v w
    have h₁ := (ha.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
    have h₂ := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).fderiv_right
      (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
    have eq : b c =ᶠ[𝓝 z] fun t => a c t - (-(2:ℝ)⁻¹) • fderiv ℝ (u ∘ c.param) t := by
      filter_upwards [c.openDom.mem_nhds hz] with t ht
      have du := ((hu.2 c).contDiffAt (c.openDom.mem_nhds ht)).differentiableAt (by simp)
      exact congrArg (fun q => a c t - q) ((du.hasFDerivAt.const_smul (-(2:ℝ)⁻¹)).fderiv)
    have h₃ : fderiv ℝ (b c) z = fderiv ℝ (a c) z -
        (-(2:ℝ)⁻¹) • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z := by
      rw [eq.fderiv_eq]
      exact (h₁.hasFDerivAt.sub
        (((h₂.differentiableAt (by simp)).hasFDerivAt).const_smul (-(2:ℝ)⁻¹))).fderiv
    have h₄ := (hb.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)
    have q := he c z hz v w
    simp only [ddc,localExterior,altJet_apply,rotate_derivative h₁,rotate_derivative h₄,h₃,
      sub_apply,smul_apply,smul_eq_mul] at q ⊢
    linarith

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
