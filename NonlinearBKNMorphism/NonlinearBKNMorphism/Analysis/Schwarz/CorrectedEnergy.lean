import NonlinearBKNMorphism.Analysis.Schwarz.EndpointCorrection
import NonlinearBKNMorphism.Analysis.Schwarz.PathEnergyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Trace of the energy of a corrected variation

An estimate on the infinitesimal variations of the squared speeds gives
the corresponding estimate on the energies of all corrected paths.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff Interval

namespace NonlinearBKNMorphism.Schwarz

set_option maxHeartbeats 1400000

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def variedDensity (M : V → V →L[ℂ] V) (a b : ℝ) (c W : ℝ → V)
    (Z : ℂ → V) (z : ℂ) (t : ℝ) :=
  (inner ℂ (M (variedPath a b c W Z z t) (variedSpeed a b c W Z z t))
    (variedSpeed a b c W Z z t)).re

def variedEnergy (M : V → V →L[ℂ] V) (a b : ℝ) (c W : ℝ → V)
    (Z : ℂ → V) (z : ℂ) :=
  ∫ t in a..b, variedDensity M a b c W Z z t

variable {M : V → V →L[ℂ] V} {a b D A : ℝ} {c : ℝ → V}

theorem variedEnergy_zero (hab : a ≤ b) (W : ℝ → V) {Z : ℂ → V}
    (hz : Z 0 = c b)
    (he : ∀ t ∈ Icc a b, (inner ℂ (M (c t) (deriv c t)) (deriv c t)).re = D^2) :
    variedEnergy M a b c W Z 0 = (b-a) * D^2 := by
  unfold variedEnergy
  have hh : EqOn (variedDensity M a b c W Z 0) (fun _ => D^2) [[a,b]] := by
    rw [uIcc_of_le hab]
    intro t ht
    rw [variedDensity,variedSpeed_zero _ _ hz,variedPath_zero _ _ hz]
    exact he t ht
  rw [intervalIntegral.integral_congr hh,intervalIntegral.integral_const,smul_eq_mul]

theorem variedDensity_joint {W : ℝ → V} {Z : ℂ → V} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ c t) (hw : ContDiffAt ℝ ∞ W t)
    (hm : ContDiffAt ℝ ∞ M (c t)) (hz : ContDiffAt ℂ ∞ Z 0)
    (he : Z 0 = c b) (a : ℝ) :
    ContDiffAt ℝ ∞ (variedDensity M a b c W Z).uncurry (0,t) := by
  have hm' : ContDiffAt ℝ ∞ M (variedPath a b c W Z 0 t) := by
    rw [variedPath_zero _ _ he]
    exact hm
  have hg := hm'.comp (f := fun w : ℂ × ℝ => variedPath a b c W Z w.1 w.2) (0,t)
    (variedPath_joint a b hc hw hz)
  have hu := variedSpeed_joint a b hc hw hz
  have hbil : IsBoundedBilinearMap ℂ
      (fun p : (V →L[ℂ] V) × V => p.1 p.2) := isBoundedBilinearMap_apply
  have ha : ContDiff ℝ ∞ (fun p : (V →L[ℂ] V) × V => p.1 p.2) :=
    hbil.contDiff.restrict_scalars ℝ
  have hv := ha.comp₂_contDiffAt hg hu
  exact Complex.reCLM.contDiff.contDiffAt.comp (0,t) (hv.inner ℂ hu)

variable [Fintype ι] {W : ι → ℝ → V} {Z : ι → ℂ → V}

theorem variedEnergy_trace (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t)
    (hw : ∀ i t, t ∈ Icc a b → ContDiffAt ℝ ∞ (W i) t)
    (hm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ M (c t))
    (hz : ∀ i, ContDiffAt ℂ ∞ (Z i) 0) (he : ∀ i, Z i 0 = c b)
    (ht : ∀ t ∈ Icc a b,
      (∑ i, (deriv (deriv (fun r : ℝ =>
        variedDensity M a b c (W i) (Z i) (r:ℂ) t)) 0 +
        deriv (deriv (fun r : ℝ =>
        variedDensity M a b c (W i) (Z i) ((r:ℂ) * Complex.I) t)) 0)) ≤ A) :
    (∀ i : ι × Bool, ContDiffAt ℝ 2 (fun s =>
      variedEnergy M a b c (W i.1) (Z i.1) (parameter i.2 s)) 0) ∧
    (∑ i : ι × Bool, deriv (deriv (fun s =>
      variedEnergy M a b c (W i.1) (Z i.1) (parameter i.2 s))) 0) ≤ (b-a)*A := by
  refine integrated_variation_trace hab
    (fun i => variedDensity M a b c (W i) (Z i))
    (fun i t h => variedDensity_joint (hc t h) (hw i t h) (hm t h) (hz i) (he i) a) ?_
  intro t h
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (ht t h)
  intro i _
  rw [Fintype.sum_bool,add_comm]
  rfl

end NonlinearBKNMorphism.Schwarz

