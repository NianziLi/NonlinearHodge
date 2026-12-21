import NonlinearBKNMorphism.Geometry.Subbundles.Blocks
import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The two subbundle criteria in adapted frames

The input at a point consists of the local connection and Higgs
coefficients in each unitary base direction. The degree is computed
using the trace of the curvature of the induced connection. Only the
second implication requires Stokes, for the trace of the projected
Higgs field. All integrals are taken against the unnormalized volume.
-/
noncomputable section

namespace NonlinearBKNMorphism.Subbundles
open MeasureTheory

variable {S U V : Type*} {n : ℕ} [Fintype U] [Fintype V]
    (c : S → Fin n → Slice U V)

def first (x : S) : ℝ := ∑ i, (c x i).firstDefect
def second (x : S) : ℝ := ∑ i, (c x i).secondDefect

omit [Fintype U] [Fintype V] in
def HiggsSubbundle : Prop := ∀ x i, (c x i).Higgs

omit [Fintype U] [Fintype V] in
def FlatSubbundle : Prop := ∀ x i, (c x i).Flat

theorem first_zero_iff (h : HiggsSubbundle c) :
    (∀ x, first c x = 0) ↔ FlatSubbundle c := by
  apply forall_congr'
  intro x
  unfold first
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (c x i).first_nonneg]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i => (c x i).first_zero_iff (h x i)

theorem second_zero_iff : (∀ x, second c x = 0) ↔ HiggsSubbundle c := by
  apply forall_congr'
  intro x
  unfold second
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (c x i).second_nonneg]
  simp only [Finset.mem_univ, forall_const, Slice.second_zero_iff]

variable [MeasurableSpace S] (μ : Measure S)

/-- ∫ c₁(F) ∧ ω^(n-1), written using the local representative
i tr(F_{∇F})/(2π) in a unitary base frame. -/
def chernDegree : ℝ :=
  (∫ x, ∑ i, (c x i).degreeDensity ∂μ) / (2 * Real.pi * n)

theorem degree_formula (h : ∀ x i, (c x i).Hitchin) (hg : HiggsSubbundle c) :
    chernDegree c μ = -(∫ x, first c x ∂μ) / (2 * Real.pi * n) := by
  have eq : ∀ x, (∑ i, (c x i).degreeDensity) = -first c x := by
    intro x
    unfold first
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(c x i).degree_eq (h x i), (c x i).second_zero_iff.mpr (hg x i), zero_sub]
  simp only [chernDegree, eq, integral_neg]

theorem degree_nonpos (h : ∀ x i, (c x i).Hitchin) (hg : HiggsSubbundle c) :
    chernDegree c μ ≤ 0 := by
  rw [degree_formula c μ h hg]
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => (c x i).first_nonneg)
  · exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Nat.cast_nonneg n)

variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Lemma 4.23 in adapted frames. The only part of harmonicity needed
for the degree criterion is the diagonal Hitchin equation. -/
theorem higgs_flat_subbundle_equiv1 (hn : 0 < n)
    (h : ∀ x i, (c x i).Hitchin) (hc : Continuous (first c)) (hg : HiggsSubbundle c) :
    FlatSubbundle c ↔ chernDegree c μ = 0 := by
  have pos : 0 < 2 * Real.pi * n :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hn)
  rw [degree_formula c μ h hg, div_eq_zero_iff, neg_eq_zero, or_iff_left pos.ne',
    ← first_zero_iff c hg]
  constructor
  · intro f
    simp only [f, integral_zero]
  · exact integral_vanish hc (fun x => Finset.sum_nonneg fun i _ => (c x i).first_nonneg)

/-- Lemma 4.24 in adapted frames. The Stokes hypothesis involves just
the derivative of the projected Higgs field. The pointwise sign of
its trace is deduced from the ambient field equation and flatness. -/
theorem higgs_flat_subbundle_equiv2 (h : ∀ x i, (c x i).HolomorphicField)
    (hc : Continuous (second c))
    (stokes : (∫ x, ∑ i, (c x i).divergence ∂μ) = 0)
    (hf : FlatSubbundle c) : HiggsSubbundle c := by
  have eq : ∀ x, (∑ i, (c x i).divergence) = -second c x := by
    intro x
    unfold second
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (c x i).divergence_eq (h x i) (hf x i)
  simp only [eq, integral_neg, neg_eq_zero] at stokes
  apply (second_zero_iff c).mp
  exact integral_vanish hc (fun x => Finset.sum_nonneg fun i _ => (c x i).second_nonneg) stokes

end NonlinearBKNMorphism.Subbundles
