import NonlinearBKNMorphism.Analysis.ChernLu.CurveMetricDegree
import NonlinearBKNMorphism.Analysis.ChernLu.DiskPinching
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoInvariant

/-!
# Intrinsic degree form of the signed Milnor–Wood inequalities

These formulations use the Chern number of the tangent line. In
particular, no area value, choice of genus or identification with
the Euler characteristic enters their hypotheses.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open MeasureTheory
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w
section Area

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η) {κ : ℝ}
    (hd : Subfibrations.ClosedTwo η)
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [CompactSpace S] [T2Space S] (hn : Module.finrank ℂ B = 1)
    (hb : cotangentBound Ω hΩ (-1)) (hk : 0 < κ) (hc : sectionalBound η hη κ)

include C H hH hi hd hn hb hk hc in
theorem positive_area_bound :
    0 ≤ sectionalToledo A u Ω hΩ η ∧ sectionalToledo A u Ω hΩ η ≤
      (wedgeVolume Ω hΩ).real Set.univ / (4 * Real.pi * κ) := by
  let a := metricAtlas A H C u Ω hΩ η hη hH hi
  let ν := wedgeVolume Ω hΩ
  let _ : IsLocallyFiniteMeasure ν := by
    unfold ν
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  have hr (s : S) : Module.finrank ℂ (Submodule.span ℂ (Set.range (a.v s))) ≤ 1 :=
    (Schwarz.rank_le a.v s).trans ((verticalRank_eq A H C hH u Ω hΩ η hη hi).symm.le.trans
      ((verticalRank_le A H C hH u).trans_eq hn))
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  have h := Schwarz.integratedRoyden (unitaryFrame Ω hΩ) a.v ν
    (fun s => Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose))
    hn' a.smooth_energy (royden_identity A H C hH u Ω hΩ η hη hi hd)
    a.grad_nonneg (μ := 1) zero_le_one (a.base_bound hb) hk
    (fun _ => sectional_test η hη hd hc _) (d := 1) zero_lt_one hr
  have he := sectionDegree_eq A H C hH u Ω hΩ η hη hi hn'
  have h₀ := h.2.1
  have h₁ := h.2.2
  change 0 ≤ Bochner.degree (wedgeVolume Ω hΩ) (unitaryFrame Ω hΩ)
    (Schwarz.pulledForm (unitaryFrame Ω hΩ) a.v) at h₀
  unfold sectionalToledo
  rw [he]
  refine ⟨mul_nonneg (by positivity) h₀, ?_⟩
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq ?_
  unfold ν
  rw [hn]
  push_cast
  field_simp
  ring

end Area

namespace Anti
section Area
variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    (C : A.Charts B V) (u : SmoothSection B V f)
    (hu : Lift A u)
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable {κ : ℝ} (hn : Module.finrank ℂ B = 1) (hb : cotangentBound Ω hΩ (-1))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)

variable [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (hi : Isometric Γ Y η) (H : RealConnection B V f) [CompactSpace S]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include C hu hη hi H hn hb hk hc in
theorem negative_area_bound :
    -((wedgeVolume Ω hΩ).real Set.univ / (4 * Real.pi * κ)) ≤ toledo A u Ω hΩ η ∧
      toledo A u Ω hΩ η ≤ 0 := by
  let ν := wedgeVolume Ω hΩ
  let _ : IsLocallyFiniteMeasure ν := by
    unfold ν
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  let e := energy A u Ω hΩ η
  have he : Continuous e := energy_continuous A C u hu Ω hΩ η hη
    (canonicalBase Ω hΩ) (canonicalFiber η hη) hi H
  have h₀ : 0 ≤ ∫ s, e s ∂ν :=
    integral_nonneg (energy_nonneg A C u hu Ω hΩ η hη hi H)
  have h₁ : (∫ s, e s ∂ν) ≤ (2 * κ)⁻¹ * ν.real Set.univ := by
    have h := integral_mono (μ := ν) (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const ((2 * κ)⁻¹)) (pointwise A C u hu Ω hΩ η hη hn hb hk hc hi H)
    simpa only [integral_const,smul_eq_mul,mul_comm] using h
  rw [toledo_eq A u Ω hΩ η hn]
  refine ⟨neg_le_neg ?_, neg_nonpos.mpr (mul_nonneg (by positivity) h₀)⟩
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq ?_
  unfold ν
  field_simp
  ring

end Area
end Anti

namespace General.Representation

attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ K.S.model = 1)
    (hK : ∀ s, gaussian Ω hΩ s = -1)
    (Ψ : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΨ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ψ)

include hn hK in
theorem tangent_area :
    Curve.tangentDegree Ψ hΨ hn = -(wedgeVolume Ω hΩ).real Set.univ / (2 * Real.pi) := by
  rw [Curve.tangentDegree_independent Ψ hΨ Ω hΩ hn, Curve.tangentDegree_eq]
  simp only [hK,integral_const,smul_eq_mul]
  ring

include hη hp hd hn hK in
/-- Signed estimates expressed using any metric on the same curve. -/
theorem signed_degree_bound (u : SmoothSections L) {κ : ℝ} (hk : 0 < κ)
    (hc : sectionalBound η hη κ) :
    let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
    let b := -Curve.tangentDegree Ψ hΨ hn / (2 * κ)
    (MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ →
      0 ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ b) ∧
    ((∀ p, Anti.At K.S.model L.Y.model φ p) →
      -b ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) := by
  have hb := cotangent_of_gaussian Ω hΩ hn (μ := -1) (fun s => (hK s).symm.le)
  let A := suspension L
  let C := holCharts L
  let H := ProductLift.connection A C (L.project_smooth (D K))
  have he : -Curve.tangentDegree Ψ hΨ hn / (2 * κ) =
      (wedgeVolume Ω hΩ).real Set.univ / (4 * Real.pi * κ) := by
    rw [tangent_area Ω hΩ hn hK Ψ hΨ]
    ring
  rw [he]
  constructor
  · intro hh
    have h := A.descend_holomorphic C (A.lift ⟨u.map,u.right⟩) hh
    have he' : (A.descend (A.lift ⟨u.map,u.right⟩)).val = u.map :=
      congrArg Subtype.val (A.sectionEquiv.left_inv ⟨u.map,u.right⟩)
    rw [he'] at h
    exact positive_area_bound A H C (ProductLift.parallel A C (L.project_smooth (D K)))
      ⟨u,h⟩ Ω hΩ η hη (isometric L hp) hd hn hb hk hc
  · intro ha
    exact Anti.negative_area_bound A C u ha Ω hΩ η hη hn hb hk hc (isometric L hp) H

variable [ContractibleSpace L.Y.carrier]
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

include hη hp hd hn hK in
/-- The absolute Toledo bound, independent of the choice of hyperbolic
or reference metric. -/
theorem intrinsic_toledo_bound {r : ℕ} (hr : 0 < r)
    (h : ∀ y v, DiskDirections (Kahler.rawTensor η hη hd y) r v)
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ψ hΨ η| ≤ -(r : ℝ) * Curve.tangentDegree Ψ hΨ hn := by
  have hc := sectional_of_disks η hη hd hr h
  have hz := signed_degree_bound L Ω hΩ η hη hp hd hn hK Ψ hΨ
    (descended L g hg) (by positivity) hc
  rw [lift_descended] at hz
  have he : -(r : ℝ) * Curve.tangentDegree Ψ hΨ hn =
      -Curve.tangentDegree Ψ hΨ hn / (2 * (1 / (2 * r))) := by
    field_simp
  rw [← toledo_metric_independent L Ω hΩ η hη hp hd hn Ψ hΨ,
    ← toledo_compute L Ω hΩ η hη hp hd hn (descended L g hg),he]
  rcases hg with hh | ha
  · rw [abs_of_nonneg (hz.1 hh).1]
    exact (hz.1 hh).2
  · rw [abs_of_nonpos (hz.2 ha).2]
    exact neg_le.mpr (hz.2 ha).1

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
