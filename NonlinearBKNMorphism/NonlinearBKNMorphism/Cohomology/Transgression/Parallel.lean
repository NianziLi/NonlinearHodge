import NonlinearBKNMorphism.Cohomology.Transgression.Regularity
import NonlinearBKNMorphism.Geometry.Correspondence.Primitives
import NonlinearBKNMorphism.Analysis.Integration.Vanishing

/-!
# The curvature term in the variation of the comoment

The two transported Hamiltonians have separate horizontal derivatives.
Their difference is evaluated on the mixed pseudo-curvatures. Only after
that computation do we specialize to harmonic bundles. The two paths are
chosen in a single base chart and may change when the chart changes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Transgression

open MeasureTheory Coupling Bochner Filter
open scoped Topology

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]

def alongX (d : Direction E L) : ℝ := d.μ ⁅d.A + d.B, d.ky⁆
def alongY (d : Direction E L) : ℝ := d.μ ⁅Complex.I • (d.A - d.B), d.kx⁆

theorem comoment_difference (d : Direction E L) :
    alongX d - alongY d = d.μ (diag (d.pseudoPrime - d.pseudoDouble)) := by
  rw [← d.dhK_eq, Direction.dhK, map_sub]
  rfl

theorem parallel_of_harmonic (d : Direction E L) (hp : d.Preserves) (hg : d.pseudoDouble = 0) :
    alongX d = alongY d := by
  apply sub_eq_zero.mp
  rw [comoment_difference, (d.pseudo_vanish_iff hp).mp hg, hg, sub_self, diag_zero, map_zero]

variable {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℂ E] {k : ℕ} {c : Y → Components E}

/-- The fields are evaluated in the same ambient symplectic frame as
the moving immersion. P and Q are the derivatives in a commuting pair
of real coordinate directions, before taking the normal class. -/
structure ParallelPair (V L : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] (k : ℕ) (c : Y → Components E) where
  d : Y → Direction E L
  P : Transported V k (fun y => realA (c y)) (fun y => imagK (c y)) (fun y => alongX (d y))
  Q : Transported V k (fun y => imagA (c y)) (fun y => realK (c y)) (fun y => alongY (d y))
  fieldY : ∀ y, P.ambient y = (d y).ev (d y).ky
  fieldX : ∀ y, Q.ambient y = (d y).ev (d y).kx
  sameImage : ∀ y, (P.chart y).F 0 = (Q.chart y).F 0
  samePoint : ∀ y, (P.chart y).j (0,0) = (Q.chart y).j (0,0)
  pReg : P.variation.Regular
  qReg : Q.variation.Regular

namespace ParallelPair
variable (D : ParallelPair V L k c)

include D in
theorem difference_continuous :
    Continuous (fun y => (c y).conjugateEnergy - (c y).energy) := by
  simp_rw [normal_cross]
  exact continuous_const.mul (D.pReg.mixed.sub D.qReg.mixed)

variable [MeasurableSpace Y] [CompactSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]

def derivative : ℝ :=
  deriv (D.P.variation.beta ν) 0 - deriv (D.Q.variation.beta ν) 0

/-- The curvature identity of Theorem 5.35 in one direction. No equality
of the two horizontal derivatives or global energy regularity is assumed. -/
theorem curvature_identity :
    (∫ y, (c y).conjugateEnergy - (c y).energy ∂ν) =
      -2 * D.derivative ν +
        2 * ∫ y, (D.d y).μ (diag ((D.d y).pseudoPrime - (D.d y).pseudoDouble)) ∂ν := by
  have hi {f : Y → ℝ} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := hi D.pReg.mixed
  have hv := hi D.qReg.mixed
  have hm := hi D.pReg.horizontal
  have hn := hi D.qReg.horizontal
  have hp := D.P.variation.first_variation (D.pReg.integrand.controlled ν) hu hm
  have hq := D.Q.variation.first_variation (D.qReg.integrand.controlled ν) hv hn
  simp_rw [normal_cross, ← comoment_difference]
  rw [integral_const_mul, integral_sub hu hv, integral_sub hm hn, derivative, hp.deriv, hq.deriv]
  ring

theorem harmonic_identity (hp : ∀ y, (D.d y).Preserves)
    (hg : ∀ y, (D.d y).pseudoDouble = 0) :
    (∫ y, (c y).conjugateEnergy - (c y).energy ∂ν) = -2 * D.derivative ν := by
  rw [D.curvature_identity]
  have h (y : Y) : (D.d y).μ (diag ((D.d y).pseudoPrime - (D.d y).pseudoDouble)) = 0 := by
    rw [← comoment_difference, parallel_of_harmonic _ (hp y) (hg y), sub_self]
  simp [h]

end ParallelPair

end NonlinearBKNMorphism.Transgression
