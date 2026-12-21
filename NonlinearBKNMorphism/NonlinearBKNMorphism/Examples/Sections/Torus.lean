import NonlinearBKNMorphism.Algebra.Hermitian.Normal
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A flat section on a square elliptic curve (Example 4.18)

Use the quotient topology and the covering by ℂ. In covering coordinates
the product connection has zero coefficients. A lift of a map between
these quotients is unique up to a locally constant translation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples
open Complex
open scoped ComplexConjugate ContDiff
open Filter Topology

namespace Square

/-- The square lattice ℤ + i ℤ. -/
abbrev lattice : AddSubgroup ℂ := (Submodule.span ℤ (Set.range basisOneI)).toAddSubgroup

abbrev Torus := ℂ ⧸ lattice

abbrev π : ℂ →+ Torus := QuotientAddGroup.mk' lattice

theorem discrete : IsDiscrete (lattice : Set ℂ) :=
  isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology lattice))

theorem covering : IsAddQuotientCoveringMap π lattice :=
  lattice.isAddQuotientCoveringMap_of_comm discrete

theorem compact : CompactSpace Torus := by
  let K := closure (ZSpan.fundamentalDomain basisOneI)
  have hk : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (ZSpan.fundamentalDomain_isBounded basisOneI).closure
  have he : π '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let y := ZSpan.quotientEquiv basisOneI x
    refine ⟨y.val, subset_closure y.property, ?_⟩
    change Submodule.Quotient.mk y.val =
        (x : ℂ ⧸ Submodule.span ℤ (Set.range basisOneI))
    rw [← ZSpan.quotientEquiv.symm_apply]
    exact (ZSpan.quotientEquiv basisOneI).symm_apply_apply _
  exact isCompact_univ_iff.mp (he ▸ hk.image covering.continuous)

theorem lattice_iff (z : ℂ) :
    z ∈ lattice ↔ (∃ m : ℤ, (m : ℝ) = z.re) ∧ (∃ n : ℤ, (n : ℝ) = z.im) := by
  change z ∈ Submodule.span ℤ (Set.range basisOneI) ↔ _
  rw [basisOneI.mem_span_iff_repr_mem ℤ z]
  simp [Fin.forall_fin_two, coe_basisOneI_repr, Set.mem_range]

/-- The actual real-linear map on the cover. -/
def lift : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap - ContinuousLinearMap.id ℝ ℂ

@[simp] theorem lift_apply (z : ℂ) : lift z = conj z - z := rfl

theorem lift_period {z : ℂ} (hz : z ∈ lattice) : lift z ∈ lattice := by
  obtain ⟨_, n, hn⟩ := (lattice_iff _).mp hz
  rw [lattice_iff, lift_apply]
  exact ⟨⟨0, by simp⟩, ⟨-n-n, by simp [hn]⟩⟩

def u : Torus →+ Torus :=
  QuotientAddGroup.lift lattice (π.comp lift.toLinearMap.toAddMonoidHom)
    (fun _ hz => (QuotientAddGroup.eq_zero_iff _).mpr (lift_period hz))

@[simp] theorem u_mk (z : ℂ) : u (π z) = π (lift z) := rfl

theorem continuous_u : Continuous u :=
  (QuotientAddGroup.isQuotientMap_mk lattice).continuous_iff.mpr
    (covering.continuous.comp lift.continuous)

def sectionMap (s : Torus) := (s, u s)

theorem section_right : Function.RightInverse sectionMap Prod.fst := fun _ => rfl

theorem smooth_section_lift : ContDiff ℝ ∞ (fun z : ℂ => (z, lift z)) :=
  contDiff_id.prodMk lift.contDiff

/-- Standard area form dx ∧ dy. -/
def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

/-- The infinitesimal translation ∂x has no real Hamiltonian on ℂ/Λ.
Pulling back a putative Hamiltonian would give dH = -dy on the plane. -/
theorem translation_not_hamiltonian :
    ¬ ∃ H : Torus → ℝ, ∀ z : ℂ, HasFDerivAt (fun w => H (π w)) (-imCLM) z := by
  rintro ⟨H,hH⟩
  let g (z : ℂ) := H (π z) + z.im
  have hg (z : ℂ) : HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) z := by
    simpa only [neg_add_cancel] using! (hH z).add imCLM.hasFDerivAt
  have e := is_const_of_fderiv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).fderiv) I 0
  have hp : π I = 0 := (QuotientAddGroup.eq_zero_iff _).mpr <|
    (lattice_iff _).mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  simp only [g, hp, map_zero, I_im, zero_im, add_zero] at e
  linarith

theorem contraction_translation (w : ℂ) : -area 1 w = (-imCLM) w := by
  simp [area]

/-- Wirtinger components computed from the real derivative at 1 and i. -/
def partial10 (d : ℂ →L[ℝ] ℂ) : ℂ := (d 1 - I * d I) / 2
def partial01 (d : ℂ →L[ℝ] ℂ) : ℂ := (d 1 + I * d I) / 2

def coefficients (z : ℂ) : Components ℂ :=
  ⟨partial10 (fderiv ℝ lift z), partial01 (fderiv ℝ lift z), -1, 1⟩

theorem coefficients_eq (z : ℂ) : coefficients z = ⟨-1, 1, -1, 1⟩ := by
  unfold coefficients partial10 partial01
  rw [lift.hasFDerivAt.fderiv]
  simp only [lift_apply, map_one, conj_I, sub_self, mul_sub, mul_neg, I_mul_I]
  congr 1 <;> ring

/-- Flatness and failure of the Higgs condition, with the L² density
in the unit coordinate direction. -/
theorem flat_not_higgs (z : ℂ) :
    (coefficients z).IsFlat ∧ ¬ (coefficients z).IsHiggs ∧
    (coefficients z).energy = 0 ∧ (coefficients z).doublePrime = 2 := by
  rw [coefficients_eq]
  norm_num [Components.IsFlat, Components.IsHiggs, Components.energy, Components.doublePrime]

end Square

end NonlinearBKNMorphism.Examples
