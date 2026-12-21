import NonlinearBKNMorphism.Algebra.LieTheory.HamiltonianIdentity
import NonlinearBKNMorphism.Algebra.Hermitian.Normal

/-!
# The second nonlinear Kähler identity in real coordinate directions

At one point use a commuting real pair e, Je in a unitary frame. The
vertical components of the two derivatives of the section are p+q and
i(p-q). We compute the differential of the pulled-back Hamiltonian
one-form from its two first derivatives. See Theorems 4.17 and 5.34.
-/
noncomputable section

namespace NonlinearBKNMorphism.Coupling.Direction

open Complex

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] (d : Direction E L)

/-- Coefficients of K on e and Je, respectively. -/
def kx := -(d.X + d.X)
def ky := d.Y + d.Y

def dhK : L := ⁅d.A + d.B, d.ky⁆ - ⁅I • (d.A - d.B), d.kx⁆

theorem dhK_eq : d.dhK = diag (d.pseudoPrime - d.pseudoDouble) := by
  simp only [dhK, kx, ky, diag, pseudoPrime, pseudoDouble, thetaBar, theta, add_lie, lie_add,
    sub_lie, smul_lie, lie_smul, lie_neg, smul_add, smul_sub, smul_neg, smul_smul,
    I_mul_I, neg_smul, one_smul, ← lie_skew d.X d.B, ← lie_skew d.Y d.B]
  abel

/-- Horizontal derivatives use the parallel comoment, vertical ones
use dh_Z(v) = ω(v,Z). The coordinate pair commutes. -/
def xDerivative (p q : E) : ℝ :=
  (inner ℂ (p + q) (d.ev d.ky)).im + d.μ ⁅d.A + d.B, d.ky⁆

def yDerivative (p q : E) : ℝ :=
  (inner ℂ (I • (p - q)) (d.ev d.kx)).im + d.μ ⁅I • (d.A - d.B), d.kx⁆

def dAlpha (p q : E) : ℝ := d.xDerivative p q - d.yDerivative p q

def coefficients (p q : E) : Components E := ⟨p, q, d.ev d.theta, d.ev d.thetaBar⟩

theorem pairing_eq (p q : E) :
    (d.coefficients p q).pairing = -2 * d.dAlpha p q + 2 * d.μ d.dhK := by
  unfold dAlpha xDerivative yDerivative
  rw [dhK, map_sub]
  simp only [Components.pairing, coefficients, theta, thetaBar, kx, ky, map_neg, map_add,
    map_smul, inner_add_left, inner_sub_left, inner_add_right, inner_neg_right,
    inner_smul_left, inner_smul_right, Complex.add_re, Complex.add_im, Complex.neg_im,
    Complex.neg_re, Complex.I_mul_re, Complex.I_mul_im, Complex.sub_re,
    conj_I, neg_mul]
  ring

/-- Theorem 4.17 in one unitary direction, without assuming harmonicity. -/
theorem dc_identity (p q : E) :
    (d.coefficients p q).conjugateEnergy - (d.coefficients p q).energy =
      -2 * d.dAlpha p q + 2 * d.μ (diag (d.pseudoPrime - d.pseudoDouble)) := by
  rw [Components.polarization, pairing_eq, dhK_eq]

/-- Theorem 5.34 before contraction. -/
theorem normal_dc_identity (p q : E) (F : Submodule ℂ E) [F.HasOrthogonalProjection] :
    ((d.coefficients p q).normal F).conjugateEnergy - ((d.coefficients p q).normal F).energy =
      -2 * d.dAlpha p q + 2 * d.μ (diag (d.pseudoPrime - d.pseudoDouble)) -
        ((d.coefficients p q).proj F).pairing := by
  rw [Components.normal_anomaly, dc_identity]

theorem harmonic_normal_dc (p q : E) (F : Submodule ℂ E) [F.HasOrthogonalProjection]
    (hp : d.Preserves) (hh : d.pseudoDouble = 0) :
    ((d.coefficients p q).normal F).conjugateEnergy - ((d.coefficients p q).normal F).energy =
      -2 * d.dAlpha p q - ((d.coefficients p q).proj F).pairing := by
  rw [normal_dc_identity, (d.pseudo_vanish_iff hp).mp hh, hh]
  simp

end NonlinearBKNMorphism.Coupling.Direction
