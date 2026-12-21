import NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen
import NonlinearBKNMorphism.Analysis.ChernLu.MetricGap

/-!
# Gluing the covariant derivative by the connection transformation law

The unitary frame at a chart centre provides exactly two arrays of real
connection matrices. Extend these real-linearly and differentiate the
section transformation law. The derivative of the unitary gauge cancels
the inhomogeneous term in the connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Frame

open Bochner Complex Filter MeasureTheory
open scoped Manifold Topology ContDiff

variable {E M V T : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
    {p q : M} (s : Frame B v p T)

local notation "F" => Columns (Fin n) V
local notation "center" => (fun p : M => chartAt E p p)

private def reCoord (b : Module.Basis (Fin n) ℂ E) (i : Fin n) : E →L[ℝ] ℝ :=
  reCLM.comp ((b.coord i).toContinuousLinearMap.restrictScalars ℝ)

private def imCoord (b : Module.Basis (Fin n) ℂ E) (i : Fin n) : E →L[ℝ] ℝ :=
  imCLM.comp ((b.coord i).toContinuousLinearMap.restrictScalars ℝ)

/-- The tensor-product connection written on an arbitrary real vector. -/
def connection (y : E) : F →L[ℝ] E →L[ℝ] F :=
  ∑ j, ((ContinuousLinearMap.smulRightL ℝ E F (reCoord (B p) j)).comp
      (s.P j y + s.C j y) +
    (ContinuousLinearMap.smulRightL ℝ E F (imCoord (B p) j)).comp (s.Q j y + s.D j y))

theorem connection_apply (y : E) (a : F) (X : E) :
    s.connection y a X = ∑ j, ((B p).repr X j).re • ((s.P j y + s.C j y) a) +
      ∑ j, ((B p).repr X j).im • ((s.Q j y + s.D j y) a) := by
  rw [connection, ← Finset.sum_add_distrib]
  simp only [_root_.sum_apply, _root_.add_apply]
  rfl

/-- The full first covariant derivative as a one-form in the same chart. -/
def derivativeTensor (y : E) : E →L[ℝ] F :=
  fderiv ℝ s.a y + s.connection y (s.a y)

theorem derivativeTensor_X (j : Fin n) (y : E) :
    s.derivativeTensor y (B p j) = s.dx j s.a y := by
  simp [derivativeTensor, connection_apply, dx, cov, Module.Basis.repr_self,
    Finsupp.single_apply, apply_ite Complex.re, apply_ite Complex.im, ite_smul, Finset.sum_add_distrib]

theorem derivativeTensor_Y (j : Fin n) (y : E) :
    s.derivativeTensor y (I • B p j) = s.dy j s.a y := by
  simp [derivativeTensor, connection_apply, dy, cov, Module.Basis.repr_self,
    Finsupp.single_apply, apply_ite Complex.re, apply_ite Complex.im, ite_smul, Finset.sum_add_distrib]

/-- Regularity in a single chart can be tested on its two arrays of
connection matrices. No regularity of the derivative tensor is assumed. -/
structure RegularAt (y : E) : Prop where
  sectionC2 : ContDiffAt ℝ 2 s.a y
  realC1 : ∀ i, ContDiffAt ℝ 1 (s.P i + s.C i) y
  imagC1 : ∀ i, ContDiffAt ℝ 1 (s.Q i + s.D i) y

private theorem multiply_regular {R W : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {y : R} {a : R → W} {L : R → W →L[ℝ] W}
    (ha : ContDiffAt ℝ 1 a y) (hL : ContDiffAt ℝ 1 L y) (f : R →L[ℝ] ℝ) :
    ContDiffAt ℝ 1 (fun z => ContinuousLinearMap.smulRightL ℝ R W f (L z (a z))) y :=
  (ContinuousLinearMap.smulRightL ℝ R W f).contDiff.contDiffAt.comp y (hL.clm_apply ha)

theorem derivativeTensor_regular {y : E} (h : s.RegularAt y) :
    ContDiffAt ℝ 1 s.derivativeTensor y := by
  have ha : ContDiffAt ℝ 1 s.a y := h.sectionC2.of_le (by norm_num)
  have hc : ContDiffAt ℝ 1 (fun z => s.connection z (s.a z)) y := by
    have he (z : E) : s.connection z (s.a z) =
        ∑ j, (ContinuousLinearMap.smulRightL ℝ E F (reCoord (B p) j)
          ((s.P j + s.C j) z (s.a z)) + ContinuousLinearMap.smulRightL ℝ E F (imCoord (B p) j)
          ((s.Q j + s.D j) z (s.a z))) := by
      rw [connection, _root_.sum_apply]
      rfl
    simp_rw [he]
    apply ContDiffAt.sum
    intro j _
    exact (multiply_regular ha (h.realC1 j) (reCoord (B p) j)).add
      (multiply_regular ha (h.imagC1 j) (imCoord (B p) j))
  exact (h.sectionC2.fderiv_right (m := 1) (by norm_num)).add hc

def realGauge (U : E → F ≃ₗᵢ[ℂ] F) (x : E) : F →L[ℝ] F :=
  (U x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

/-- In a gauge U the connection matrices satisfy
dU(X) + Γ₂(dP(X)) U = U Γ₁(X). -/
def GaugeOverlap (t : Frame B v q T) (P : E → E) : Prop :=
  ∃ U : E → F ≃ₗᵢ[ℂ] F, ∀ᶠ y in 𝓝 (center p),
    DifferentiableAt ℝ (realGauge U) y ∧ t.a (P y) = U y (s.a y) ∧
      ∀ X a, fderiv ℝ (realGauge U) y X a +
        t.connection (P y) (U y a) (fderiv ℝ P y X) = U y (s.connection y a X)

theorem derivativeTensor_change (t : Frame B v q T) {P : E → E} {y : E}
    {U : E → F ≃ₗᵢ[ℂ] F} (hP : DifferentiableAt ℝ P y)
    (hs : DifferentiableAt ℝ s.a y) (ht : DifferentiableAt ℝ t.a (P y))
    (hu : DifferentiableAt ℝ (realGauge U) y)
    (he : t.a ∘ P =ᶠ[𝓝 y] fun z => U z (s.a z))
    (hΓ : ∀ X a, fderiv ℝ (realGauge U) y X a +
        t.connection (P y) (U y a) (fderiv ℝ P y X) = U y (s.connection y a X))
    (X : E) :
    t.derivativeTensor (P y) (fderiv ℝ P y X) = U y (s.derivativeTensor y X) := by
  have h := (hu.hasFDerivAt.clm_apply hs.hasFDerivAt).congr_of_eventuallyEq he
  have d := h.fderiv
  rw [fderiv_comp y ht hP] at d
  have hd : fderiv ℝ t.a (P y) (fderiv ℝ P y X) =
      U y (fderiv ℝ s.a y X) + fderiv ℝ (realGauge U) y X (s.a y) :=
    DFunLike.congr_fun d X
  have hz : t.a (P y) = U y (s.a y) := he.self_of_nhds
  simp only [derivativeTensor, _root_.add_apply, hd, hz, map_add]
  rw [add_assoc, hΓ]

variable (t : ∀ p, Frame B v p T)

/-- The section and the connection on preferred charts transform under
the same unitary gauge. Only the two original arrays of connection
coefficients and the section appear in these conditions. -/
structure CompatibleFrames : Prop where
  regular : ∀ p y, y ∈ (chartAt E p).target → (t p).RegularAt y
  overlap : ∀ p q, p ∈ (chartAt E q).source →
    (t p).GaugeOverlap (t q) (transition (chartAt E q) p)

variable [IsManifold 𝓘(ℂ,E) 1 M]

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M

private theorem chart_overlap (q p : M) (hp : p ∈ (chartAt E q).source) :
    ∀ᶠ y in 𝓝 (center p), y ∈ (chartAt E p).target ∧
      transition (chartAt E q) p y ∈ (chartAt E q).target ∧
      DifferentiableAt ℝ (transition (chartAt E q) p) y := by
  let c := chartAt E p
  let d := chartAt E q
  let P := transition d p
  have hc : p ∈ c.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c p) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d (c.symm (c p)) := by
    rw [c.left_inv hc]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hp)
  have h : ContDiffAt ℝ 1 P (c p) := (h₂.comp _ h₁).contDiffAt.of_le (by simp)
  have he : P (c p) = d p := by
    change d (c.symm (c p)) = _
    rw [c.left_inv hc]
  have hy : P (c p) ∈ d.target := he.symm ▸ d.map_source hp
  filter_upwards [c.open_target.mem_nhds (c.map_source hc),
    h.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hy),
    h.eventually (by simp)] with y h₃ h₄ h₅
  exact ⟨h₃,h₄,h₅.differentiableAt one_ne_zero⟩

namespace CompatibleFrames

variable {t} (h : CompatibleFrames t)
    [MeasurableSpace E] [MeasurableSpace M] {μ : Measure M} {ν : Measure E}
    {A : VolumeAtlas μ ν}

include h in
/-- Gluing on any finite subatlas of preferred charts. -/
def tensorCharts (Q : Fin A.count → M) (hc : ∀ i, (A.patch i).chart = chartAt E (Q i)) :
    TensorCharts t A where
  a i := (t (Q i)).a
  nabla i := (t (Q i)).derivativeTensor
  smooth i y hy := (h.regular _ y ((hc i) ▸ hy)).sectionC2.of_le (by norm_num)
  derivative i y hy := derivativeTensor_regular _ (h.regular _ y ((hc i) ▸ hy))
  change i p hp := by
    rw [hc i] at hp ⊢
    let P := transition (chartAt E (Q i)) p
    obtain ⟨U,hU⟩ := h.overlap p (Q i) hp
    have he : (t (Q i)).a ∘ P =ᶠ[𝓝 (center p)] fun z => U z ((t p).a z) :=
      hU.mono fun _ hx => hx.2.1
    filter_upwards [chart_overlap (Q i) p hp, hU, he.eventuallyEq_nhds]
      with y hy hu he'
    have hs := (h.regular p y hy.1).sectionC2.differentiableAt (by norm_num)
    have ht := (h.regular (Q i) _ hy.2.1).sectionC2.differentiableAt (by norm_num)
    have hd := derivativeTensor_change (t p) (t (Q i)) hy.2.2 hs ht hu.1 he' hu.2.2
    refine ⟨U y, hu.2.1, fun j => ⟨?_, ?_⟩⟩
    · rw [hd, derivativeTensor_X]
    · rw [hd, derivativeTensor_Y]

end CompatibleFrames

section Hermitian

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

local notation "dimC" => Module.finrank ℂ E
local notation "realBasis" => Module.finBasis ℝ E

variable {w : M → Fin (Module.finrank ℂ E) → V}
    {r : ∀ p, Frame (unitaryFrame Ω hΩ) w p (E × V)}
    (u : ∀ p, GraphGauge (r p)) (h : CompatibleFrames r)

include h in
def metricTensors : TensorCharts r ((baseMetric Ω hΩ).atlas realBasis dimC) :=
  h.tensorCharts ((baseMetric Ω hΩ).cover realBasis dimC).index (fun _ => rfl)

include u h in
/-- The integrated identity on a Hermitian base, starting from the
ordinary transformation laws of a section and a connection. -/
theorem integrated_of_gluing :
    (∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ) =
      (∫ p, (r p).primeNorm ∂wedgeVolume Ω hΩ) +
      (1/2 : ℝ) * (∫ p, (r p).total ∂wedgeVolume Ω hΩ) +
      ∫ p, (torsionPair r (hermitianVolume Ω hΩ) (-1) p -
        torsionPair r (hermitianVolume Ω hΩ) 1 p) ∂wedgeVolume Ω hΩ :=
  integrated_hermitian Ω hΩ u (metricTensors Ω hΩ h)

include u h in
/-- The extension gap on a compact Kähler base. The tangent and fibre
bases, the measure, the two covariant tensors and the Green currents
are all supplied by the construction. -/
theorem gap_of_gluing [FiniteDimensional ℂ V] (hd : Subfibrations.ClosedTwo Ω)
    {c : ℝ} (hc : 0 < c)
    (hbase : ∀ p, ∃ K, (r p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (r p).GriffithsNonpositive) :
    ((∫ p, (r p).primeNorm ∂wedgeVolume Ω hΩ) +
      (c/2) * (∫ p, Schwarz.energy w p ∂wedgeVolume Ω hΩ) ≤
      ∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ) ∧
    ((∀ p j, DifferentiableAt ℂ ((u p).Γ j) (chartAt E p p, (u p).φ (chartAt E p p))) →
      ∀ p i, w p i = 0) :=
  gap_semiKahler Ω hΩ u (semiKahler_of_closed Ω hΩ hd) (metricTensors Ω hΩ h)
    (stdOrthonormalBasis ℂ V) hc hbase hcurv

end Hermitian

end NonlinearBKNMorphism.ChernLu.Frame
