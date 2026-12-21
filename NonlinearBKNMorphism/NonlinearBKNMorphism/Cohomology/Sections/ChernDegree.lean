import NonlinearBKNMorphism.Cohomology.Sections.ChernChart
import NonlinearBKNMorphism.Cohomology.Sections.LineOverlap
import NonlinearBKNMorphism.Cohomology.Sections.LineEnergy

/-!
# The normalized first Chern form and the line bundle energy identity

The connection form h⁻¹∂h and the first Chern form are both constructed
from the metric in holomorphic frames. Their coordinate expressions
give a global closed real form of type (1,1). For the special metric in
Remark 3.13 we further assume the coclosed curvature equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Set Coupling.Global Subfibrations MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance chernReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance chernDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

namespace Atlas

variable (L : Atlas B S)

theorem curvature : ChernForm L L.c₁ := by
  intro n p U ho hp i x hx hi
  have hs := (L.pull_levi ho hp hx hi).1
  obtain ⟨ht,he⟩ := L.pull_levi ho hp hx (L.center (p x))
  refine ⟨hs,?_⟩
  intro v w
  rw [L.pull_overlap hi (L.center (p x)) (hp.contMDiffAt (ho.mem_nhds hx)) hs ht v w,he,
    plot_eval]
  let r := levi (L.weightChart (p x) (p x)) (chartAt B (p x) (p x))
    ![D _ B p x v,D _ B p x w]
  change r / 2 = -(2 * Real.pi) * (-(4 * Real.pi)⁻¹ * r)
  field_simp
  norm_num

omit [FiniteDimensional ℂ B] in
private theorem holPart_re (a : B →L[ℝ] ℝ) (v : B) :
    (holPart a v).re = a v / 2 := by
  rw [holPart_apply,← ofReal_ofNat]
  simp [-ofReal_ofNat]

omit [FiniteDimensional ℂ B] in
private theorem pulled_real {k : B → ℝ} {g : E → B} {x : E}
    (hk : ContDiffAt ℝ ∞ k (g x)) (hg : ContDiffAt ℝ ∞ g x) (v w : E) :
    (fderiv ℝ (pulled k g) x v w - fderiv ℝ (pulled k g) x w v).re = 0 := by
  rw [pulled_deriv hk hg,pulled_deriv hk hg,
    hg.isSymmSndFDerivAt (by simp) v w,add_sub_add_right_eq_sub,sub_re,
    holPart_re,holPart_re,hk.isSymmSndFDerivAt (by simp) _ _,sub_self]

/-- The entire complex curvature is −2πi c₁. Its real part vanishes
because the second derivative of the real log weight is symmetric. -/
theorem curvature_complex {n : ℕ} {p : (Fin n → ℝ) → S} {U : Set (Fin n → ℝ)}
    {i : S} {x : Fin n → ℝ} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,B) ∞ p U) (hx : x ∈ U) (hi : p x ∈ L.U i)
    (v w : Fin n → ℝ) :
    fderiv ℝ (L.pull i p) x v w - fderiv ℝ (L.pull i p) x w v =
      -(2 * Real.pi : ℂ) * I * plot L.c₁ p x ![v,w] := by
  apply Complex.ext
  · let s := p x
    let c := chartAt B s
    have hs : p x ∈ c.source := mem_chart_source _ _
    have hh : c.symm (c (p x)) ∈ L.U i := by rw [c.left_inv hs]; exact hi
    have hr := (contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := s)).contMDiffAt
      (c.open_source.mem_nhds hs)
    have hk := L.chart_log s (c.map_source hs) hh
    have hg := (hr.comp x (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
    rw [(L.pull_local ho hp hx hi).fderiv_eq,pulled_real (g := c ∘ p) hk hg]
    simp
  · rw [(L.curvature p U ho hp i x hx hi).2]
    simp

private def normalize : (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (-(2 * Real.pi)⁻¹) • (ContinuousLinearMap.compL ℝ E ℂ ℝ) imCLM

private theorem normalize_d {A : E → E →L[ℝ] ℂ} {x : E} (ha : ContDiffAt ℝ ∞ A x)
    (v w : E) :
    extDeriv (asOne ∘ (normalize ∘ A)) x ![v,w] =
      -(2 * Real.pi)⁻¹ * (fderiv ℝ A x v w - fderiv ℝ A x w v).im := by
  have hd := normalize.hasFDerivAt.comp x (ha.differentiableAt (by simp)).hasFDerivAt
  rw [extDeriv_asOne hd.differentiableAt,hd.fderiv,sub_im,mul_sub]
  rfl

private theorem curvature_primitive {n : ℕ} {p : (Fin n → ℝ) → S} {U : Set (Fin n → ℝ)}
    {i : S} {x : Fin n → ℝ} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,B) ∞ p U) (hx : x ∈ U) (hi : p x ∈ L.U i) :
    ContDiffAt ℝ ∞ (asOne ∘ (normalize ∘ L.pull i p)) x ∧
    onPlot L.c₁ p =ᶠ[𝓝 x] extDeriv (asOne ∘ (normalize ∘ L.pull i p)) := by
  refine ⟨asOne.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (normalize.contDiff.contDiffAt.comp x ((L.curvature p U ho hp i x hx hi).1)),?_⟩
  have ht := hp.continuousOn.continuousAt (ho.mem_nhds hx)
  filter_upwards [ho.mem_nhds hx,ht.eventually ((L.opened i).eventually_mem hi)] with y hy hy'
  obtain ⟨hs,he⟩ := L.curvature p U ho hp i y hy hy'
  apply two_ext
  intro v w
  change plot L.c₁ p y ![v,w] = _
  rw [normalize_d hs,he]
  field_simp

theorem smooth_c₁ : SmoothTwo L.c₁ := by
  intro n p U ho hp x hx
  obtain ⟨h,he⟩ := L.curvature_primitive ho hp hx (L.center (p x))
  let K := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin n → ℝ) ℝ (n := 1)
  exact ((K.contDiff.contDiffAt.comp x (h.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq
    he).contDiffWithinAt

theorem closed_c₁ : ClosedTwo L.c₁ := by
  intro n p U ho hp x hx
  obtain ⟨h,he⟩ := L.curvature_primitive ho hp hx (L.center (p x))
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply h (by simp)

variable {Ω : Subfibrations.TwoForm B S}

def Coclosed (L : Atlas B S) (Ω : Subfibrations.TwoForm B S) : Prop :=
  ∀ p y, y ∈ (chartAt B p).target →
    HarmonicMatrix.Coclosed (chartSkew Ω p) (chartSkew L.c₁ p) (realReference B) y

theorem harmonic (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hk : ClosedTwo Ω) (hc : L.Coclosed Ω) : HarmonicTrace Ω hΩ L.c₁ :=
  ⟨hk,L.smooth_c₁,L.type_c₁,L.closed_c₁,hc⟩

end Atlas

variable {Ω : Subfibrations.TwoForm B S} {L : Atlas B S}
    [PreconnectedSpace S] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hk : ClosedTwo Ω) (hn : 0 < Module.finrank ℂ B) (hc : L.Coclosed Ω)

include hk hn hc in
/-- Remark 3.13. The degree here is the exterior integral of the
constructed first Chern form. The chosen metric has coclosed curvature. -/
theorem line_bundle_energy (u : Section L) :
    u.derivativeSq hΩ = 2 * (Module.finrank ℂ B : ℝ) * Real.pi * u.normSq hΩ *
      twoDegree Ω hΩ L.c₁ / (wedgeVolume Ω hΩ).real univ ∧
    (twoDegree Ω hΩ L.c₁ < 0 → u.Vanishes) ∧
    (twoDegree Ω hΩ L.c₁ = 0 → u.Parallel ∧ (u.Vanishes ∨ u.NowhereZero)) := by
  have hh := L.harmonic hΩ hk hc
  exact ⟨u.energy_formula hΩ hh L.curvature hn,u.negative_degree hΩ hh L.curvature hn,
    u.degree_zero hΩ hh L.curvature hn⟩

end NonlinearBKNMorphism.Bochner.Line
