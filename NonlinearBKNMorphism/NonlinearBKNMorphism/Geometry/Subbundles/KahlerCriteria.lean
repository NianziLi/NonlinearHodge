import NonlinearBKNMorphism.Geometry.Subbundles.GaugeEnergy

/-!
# The two harmonic subbundle criteria over a compact Kähler base

The first Chern degree uses the projected unitary connection and the
unnormalized Kähler volume. The converse uses the global trace of the
projected Higgs field. Every condition is imposed on local coefficients
of the given connection and field, independently of the unitary basis
chosen for the contraction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted.Gauges

open Complex Matrix Bochner MetricTensor MeasureTheory Coupling.Global Graphs.Hamiltonian
open scoped Matrix Matrix.Norms.Elementwise Manifold Topology ContDiff

variable {B S U V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (H : Gauges B S U V)

/-- The criteria test preservation of local sections along every complex
direction, including sections whose coefficients vary along that line. -/
theorem higgs_sections_iff : H.Higgs ↔
    ∀ i s, s ∈ H.patch i → ∀ v, preservesSections I (-(H.A i s v)ᴴ) ∧
      (∀ u, inFirst u → inFirst (H.T i s v *ᵥ u)) := by
  unfold Higgs
  simp_rw [higgs_sections]
  rfl

theorem flat_sections_iff : H.Flat ↔ ∀ i s, s ∈ H.patch i → ∀ v,
    preservesSections (-I) (H.A i s v + H.T i s v) ∧
    preservesSections I (-(H.A i s v)ᴴ + (H.T i s v)ᴴ) := by
  unfold Flat
  simp_rw [flat_sections]
  rfl

theorem flat_real_iff : H.Flat ↔ ∀ i s, s ∈ H.patch i → ∀ v,
    (H.connection i s v + symm (H.T i s v)).toBlocks₂₁ = 0 := by
  constructor
  · exact fun hf i s hs v => ((flat_real _ _).mp (hf i s hs v)).1
  · intro h i s hs v
    refine (flat_real _ _).mpr ⟨h i s hs v, ?_⟩
    rw [← map_smul, ← map_smul]
    exact h i s hs (I • v)

section Basis
variable {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [DecidableEq U] [DecidableEq V] in
private theorem block {a : Form B U V} {j k : U ⊕ V} (e : Module.Basis (Fin n) ℂ B)
    (h : ∀ i, a (e i) j k = 0) (v : B) : a v j k = 0 := by
  have h0 : entry a j k = 0 := e.ext h
  exact DFunLike.congr_fun h0 v

theorem higgs_iff : H.Higgs ↔ HiggsSubbundle (H.slices fr) := by
  constructor
  · exact fun h s j => h _ _ (H.mem s) _
  · intro h i s hi v
    have e (j) := (pair _ _).higgs_iff.mp
      ((H.change i _ s hi (H.mem s) (fr s j)).higgs.mp (h s j))
    rw [Slice.higgs_iff]
    constructor
    · exact Matrix.ext fun j k => block (a := H.A i s) (j := .inl j) (k := .inr k) (fr s)
        (fun l => congrFun (congrFun (e l).1 j) k) v
    · exact Matrix.ext fun j k => block (a := H.T i s) (j := .inr j) (k := .inl k) (fr s)
        (fun l => congrFun (congrFun (e l).2 j) k) v

theorem flat_iff (hg : H.Higgs) : H.Flat ↔ FlatSubbundle (H.slices fr) := by
  constructor
  · exact fun h s j => h _ _ (H.mem s) _
  · intro h i s hi v
    have e (j) :
        (H.A i s (fr s j)).toBlocks₂₁ = 0 ∧ (H.T i s (fr s j)).toBlocks₁₂ = 0 := by
      have hz := (H.slice s (fr s j)).first_zero_iff (hg _ _ (H.mem s) _) |>.mpr (h s j)
      rw [slice, (H.change i _ s hi (H.mem s) (fr s j)).invariants.1] at hz
      rw [Slice.firstDefect, add_eq_zero_iff_of_nonneg (hs_nonneg _) (hs_nonneg _),
        hs_zero_iff, hs_zero_iff] at hz
      exact hz
    rw [← Slice.first_zero_iff _ (hg i s hi v), Slice.firstDefect,
      add_eq_zero_iff_of_nonneg (hs_nonneg _) (hs_nonneg _), hs_zero_iff, hs_zero_iff]
    constructor
    · exact Matrix.ext fun j k => block (a := H.A i s) (j := .inr j) (k := .inl k) (fr s)
        (fun l => congrFun (congrFun (e l).1 j) k) v
    · exact Matrix.ext fun j k => block (a := H.T i s) (j := .inl j) (k := .inr k) (fr s)
        (fun l => congrFun (congrFun (e l).2 j) k) v

end Basis

/-- Chern form in centered real coordinates, with the induced connection
on the first summand. -/
def firstChern (s : S) (v w : B) : ℝ :=
  let i := H.atPoint s
  (-(projectedCurvature (H.connection i s v) (H.connection i s w)
    (exterior (H.connection i) (chartAt B s) (chartAt B s s) v w)).trace.im / (2 * Real.pi))

theorem gauss (hh : H.Harmonic) (s : S) (v : B) :
    H.firstChern s v (I • v) =
      ((H.slice s v).secondDefect - (H.slice s v).firstDefect) / Real.pi := by
  have e := chern_eq (hh.hitchin _ _ (H.mem s) v)
  rw [← map_smul] at e
  exact e

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance gaugeSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance gaugeFinite : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => wedgeVolume Ω hΩ
local notation "fr" => unitaryFrame Ω hΩ
local notation "dimB" => Module.finrank ℂ B

def degree : ℝ := Bochner.degree vol fr H.firstChern

omit [T2Space S] [CompactSpace S] in
theorem degree_eq_wedge (hn : 0 < dimB) :
    H.degree Ω hΩ = wedgeDegree Ω hΩ H.firstChern := by
  rw [degree, wedgeDegree_eq_degree hΩ hn, wedgeVolume_eq_metric hΩ]

omit [T2Space S] [CompactSpace S] in
theorem degree_formula (hh : H.Harmonic) (hg : H.Higgs) :
    H.degree Ω hΩ = -(∫ s, first (H.slices fr) s ∂vol) / (Real.pi * dimB) := by
  have eq (s : S) :
      contraction (fr s) (H.firstChern s) = -first (H.slices fr) s / Real.pi := by
    unfold contraction first
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H.gauss hh, (H.slice s (fr s j)).second_zero_iff.mpr (hg _ _ (H.mem s) _), zero_sub]
    rfl
  simp only [degree, Bochner.degree, eq, integral_div, integral_neg]
  ring

omit [T2Space S] [CompactSpace S] in
theorem degree_nonpos (hh : H.Harmonic) (hg : H.Higgs) : H.degree Ω hΩ ≤ 0 := by
  rw [H.degree_formula Ω hΩ hh hg]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (integral_nonneg fun s =>
    Finset.sum_nonneg fun i _ => (H.slices fr s i).first_nonneg))
    (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))

omit [T2Space S] [CompactSpace S] in
private theorem positive : (vol).IsOpenPosMeasure := by
  rw [wedgeVolume_eq_metric]
  exact (baseMetric Ω hΩ).openPos _ _

/-- Lemma 4.23. The degree criterion needs no choice of a regular global
frame and no integrability assumption on the Chern density. -/
theorem flat_iff_degree_zero (hh : H.Harmonic) (hg : H.Higgs) :
    H.Flat ↔ H.degree Ω hΩ = 0 := by
  have := Vanishing.Scalar.local_finite Ω hΩ
  have := positive Ω hΩ
  have hu : ContinuousHermitian fr := (baseMetric Ω hΩ).hermitian (unitaryFrame_spec Ω hΩ)
  rw [H.degree_formula Ω hΩ hh hg, H.flat_iff fr hg,
    ← first_zero_iff _ ((H.higgs_iff fr).mp hg)]
  constructor
  · intro h
    simp [h]
  · intro h
    by_cases hn : 0 < dimB
    · have pos : 0 < Real.pi * dimB := mul_pos Real.pi_pos (by exact_mod_cast hn)
      exact integral_vanish (H.continuous_first hu)
        (fun _ => Finset.sum_nonneg fun _ _ => Slice.first_nonneg _)
        (neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right pos.ne'))
    · have hz : IsEmpty (Fin dimB) := Fin.isEmpty_iff.mpr (Nat.eq_zero_of_not_pos hn)
      simp [first]

include hΩ in
/-- Lemma 4.24. Stokes for the actual global trace of the projected
Higgs field forces both nonnegative defect terms to vanish. -/
theorem higgs_of_flat (hd : Subfibrations.ClosedTwo Ω) (hh : H.Harmonic) (hf : H.Flat) :
    H.Higgs := by
  have := Vanishing.Scalar.local_finite Ω hΩ
  have := positive Ω hΩ
  have hu : ContinuousHermitian fr := (baseMetric Ω hΩ).hermitian (unitaryFrame_spec Ω hΩ)
  have h := integral_lineTrace Ω hΩ hd _ _ (H.lineTrace hh hf)
  simp only [← Finset.mul_sum, integral_const_mul, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at h
  rw [H.higgs_iff fr, ← second_zero_iff]
  exact integral_vanish (H.continuous_second hu)
    (fun _ => Finset.sum_nonneg fun _ _ => Slice.second_nonneg _) h

theorem flat_iff_higgs_and_degree_zero (hd : Subfibrations.ClosedTwo Ω) (hh : H.Harmonic) :
    H.Flat ↔ H.Higgs ∧ H.degree Ω hΩ = 0 := by
  constructor
  · intro hf
    have hg := H.higgs_of_flat Ω hΩ hd hh hf
    exact ⟨hg, (H.flat_iff_degree_zero Ω hΩ hh hg).mp hf⟩
  · exact fun h => (H.flat_iff_degree_zero Ω hΩ hh h.1).mpr h.2

end NonlinearBKNMorphism.Subbundles.Adapted.Gauges
