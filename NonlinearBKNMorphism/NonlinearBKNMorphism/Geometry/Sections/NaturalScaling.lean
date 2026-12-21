import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Nonlinearity of the section functor

Remark 2.2 can already be tested on the projection from a product of
two complex lines. A natural action of scalar functions on sections
would commute with every change of fiber coordinates. Multiplication by
the zero function in any module has a value independent of its argument.
These two properties are inconsistent even for a single translation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Sections.Translation

open scoped Manifold ContDiff

abbrev LineSection := SmoothSection ℂ ℂ (@Prod.fst ℂ ℂ)

def shift (a : ℂ) (z : ℂ × ℂ) : ℂ × ℂ := z + (0,a)

theorem over_base (a : ℂ) (z : ℂ × ℂ) : (shift a z).1 = z.1 := by
  simp [shift]

theorem inverse (a : ℂ) : Function.LeftInverse (shift (-a)) (shift a) ∧
    Function.RightInverse (shift (-a)) (shift a) := by
  constructor <;> intro z <;> ext <;> simp [shift]

theorem holomorphic (a : ℂ) :
    ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (shift a) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_id.add contDiff_const

def act (a : ℂ) (u : LineSection) : LineSection where
  map := shift a ∘ u.map
  smooth := by
    apply ContMDiff.comp _ u.smooth
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add contDiff_const
  right s := (over_base _ _).trans (u.right s)

theorem no_fixed_section (u : LineSection) : act 1 u ≠ u := by
  intro h
  have e : (u.map 0).2 + 1 = (u.map 0).2 :=
    congrArg (fun v : LineSection => (v.map 0).2) h
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

def origin : LineSection where
  map z := (z,0)
  smooth := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.prodMk contDiff_const
  right _ := rfl

theorem no_natural_scaling {R : Type*} [Zero R] (mul : R → LineSection → LineSection)
    (hz : ∀ u v, mul 0 u = mul 0 v)
    (hn : ∀ c u, act 1 (mul c u) = mul c (act 1 u)) : False :=
  no_fixed_section (mul 0 origin) ((hn 0 origin).trans (hz _ _))

/-- No identification with a module can make this bundle automorphism linear. -/
theorem no_linear_translation {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (coord : E ≃ LineSection) (L : E →ₗ[R] E) :
    ¬ ∀ v, act 1 (coord v) = coord (L v) := by
  intro h
  exact no_fixed_section (coord 0) ((h 0).trans (congrArg coord L.map_zero))

end NonlinearBKNMorphism.Sections.Translation
