import NonlinearBKNMorphism.Examples.Sections.TorusCharts
import NonlinearBKNMorphism.Geometry.Correspondence.NormalizedSection
import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A unitary ruled surface over the square elliptic curve

Use the fixed product topology. The two real coordinates of the
universal cover carry the two unitary periods associated to a nonzero
complex multiplier. For a unit multiplier the second period is trivial.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping

open Filter Topology Complex Examples DegreeChange
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

/-- The parameter records the complex structure on this fixed product. -/
def Twisted (_ : ℂ) := Square.Torus × Sphere

namespace Twisted
variable (u : ℂ)

instance : TopologicalSpace (Twisted u) := inferInstanceAs (TopologicalSpace (Square.Torus × Sphere))
instance : MeasurableSpace (Twisted u) := borel _
instance : BorelSpace (Twisted u) := ⟨rfl⟩

instance : CompactSpace (Twisted u) := by
  let _ := Square.compact
  exact inferInstanceAs (CompactSpace (Square.Torus × Sphere))

instance : T2Space (Twisted u) := by
  let _ : IsClosed (Square.lattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space (Square.Torus × Sphere))

instance : SecondCountableTopology (Twisted u) := by
  let _ : SecondCountableTopology Sphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ Sphere
  exact inferInstanceAs (SecondCountableTopology (Square.Torus × Sphere))

def product : Twisted u ≃ₜ Square.Torus × Sphere :=
  Homeomorph.refl _

def ρ (z : ℂ) : ℂ :=
  exp (-I * (u.arg : ℂ) * (z.re : ℂ) + I * (Real.log ‖u‖ : ℂ) * (z.im : ℂ))

theorem ρ_of_unitary (hu : ‖u‖ = 1) (z : ℂ) :
    ρ u z = exp (-I * (u.arg : ℂ) * (z.re : ℂ)) := by
  simp [ρ,hu]

theorem ρ_ne (z : ℂ) : ρ u z ≠ 0 := exp_ne_zero _

theorem ρ_norm (z : ℂ) : ‖ρ u z‖ = 1 := by
  simp [ρ,norm_exp]

theorem ρ_add (z w : ℂ) : ρ u (z+w) = ρ u z * ρ u w := by
  rw [ρ,ρ,ρ,← exp_add,add_re,add_im,ofReal_add,ofReal_add]
  congr 1
  ring

theorem ρ_continuous : Continuous (ρ u) := by
  unfold ρ
  fun_prop

/-- Homogeneous coordinates. At the unused zero pair we choose infinity. -/
def raw (z a b : ℂ) : Twisted u :=
  (Square.π z, if b = 0 then OnePoint.infty else ↑(ρ u z * (a / b)))

theorem raw_zero (z a : ℂ) :
    product u (raw u z a 0) = (Square.π z, OnePoint.infty) := by
  change (Square.π z, if (0:ℂ) = 0 then OnePoint.infty else _) = _
  rw [ite_eq_left rfl]

theorem raw_finite (z a b : ℂ) (hb : b ≠ 0) :
    product u (raw u z a b) = (Square.π z, ↑(ρ u z * (a / b))) := by
  change (Square.π z, if b = 0 then OnePoint.infty else _) = _
  rw [ite_eq_right hb]

theorem cover (y : Twisted u) :
    ∃ z a b, (a ≠ 0 ∨ b ≠ 0) ∧ raw u z a b = y := by
  rcases y with ⟨t,v⟩
  obtain ⟨z,rfl⟩ := Square.covering.surjective t
  induction v using OnePoint.rec with
  | infty => exact ⟨z,1,0,.inl one_ne_zero,(product u).injective (raw_zero u z 1)⟩
  | coe w =>
    refine ⟨z,w / ρ u z,1,.inr one_ne_zero,(product u).injective ?_⟩
    rw [raw_finite u _ _ _ one_ne_zero, div_one,mul_div_cancel₀ _ (ρ_ne u z)]
    rfl

theorem scale (z a b k : ℂ) (hk : k ≠ 0) : raw u z (k*a) (k*b) = raw u z a b := by
  apply (product u).injective
  by_cases hb : b = 0
  · subst b
    rw [mul_zero,raw_zero,raw_zero]
  rw [raw_finite u _ _ _ (mul_ne_zero hk hb),raw_finite u _ _ _ hb,
    mul_div_mul_left _ _ hk]

/-- On every lattice translate, the inverse phase acts on the
first homogeneous coordinate in the split frame. -/
theorem add_period (c : ℂ) (hc : c ∈ Square.lattice) (z a b : ℂ) :
    raw u (z+c) ((ρ u c)⁻¹ * a) b = raw u z a b := by
  have h₀ : Square.π c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hc
  unfold raw
  rw [map_add,h₀,add_zero,ρ_add,mul_div_assoc,mul_assoc,mul_inv_cancel_left₀ (ρ_ne u c)]

theorem ρ_one (hu : u ≠ 0) : (ρ u 1)⁻¹ = u / (‖u‖ : ℂ) := by
  have h₀ : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  rw [ρ,one_im,ofReal_zero,mul_zero,add_zero,one_re,ofReal_one,mul_one,
    neg_mul,mul_comm I,exp_neg,inv_inv,eq_div_iff h₀,mul_comm,norm_mul_exp_arg_mul_I]

theorem ρ_I : (ρ u I)⁻¹ = exp (-I * (Real.log ‖u‖ : ℂ)) := by
  rw [ρ,I_re,I_im,ofReal_zero,ofReal_one,mul_zero,zero_add,mul_one,neg_mul,exp_neg]

theorem add_unitary_one (hu : u ≠ 0) (z a b : ℂ) :
    raw u (z+1) (u / (‖u‖ : ℂ) * a) b = raw u z a b := by
  rw [← ρ_one u hu]
  exact add_period u _ ((Square.lattice_iff _).mpr ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩) z a b

theorem add_unitary_I (z a b : ℂ) :
    raw u (z+I) (exp (-I * (Real.log ‖u‖ : ℂ)) * a) b = raw u z a b := by
  rw [← ρ_I u]
  exact add_period u _ ((Square.lattice_iff _).mpr ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩) z a b

theorem add_one (hu : ‖u‖ = 1) (z a b : ℂ) :
    raw u (z+1) (u*a) b = raw u z a b := by
  have h : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  simpa only [hu,ofReal_one,div_one] using add_unitary_one u h z a b

theorem add_I (hu : ‖u‖ = 1) (z a b : ℂ) : raw u (z+I) a b = raw u z a b := by
  simpa [hu] using add_unitary_I u z a b

end Twisted
end NonlinearBKNMorphism.Polarized.Jumping

