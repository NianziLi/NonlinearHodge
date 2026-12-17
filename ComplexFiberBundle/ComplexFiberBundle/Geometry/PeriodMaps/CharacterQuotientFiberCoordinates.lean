import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Complex.Basic

/- Li–Sheng, arXiv:2602.13838v3, proof of Theorem 6.32, rank-one case
near line 2851. This is the set-theoretic fiber calculation for descent
of the trivial complex line by a character. The inverse character acts
on representatives, so the character itself occurs on changing lifts. -/

namespace ComplexFiberBundle.Geometry.PeriodMaps.CharacterQuotient

noncomputable section

universe uΓ uE uB

variable {Γ : Type uΓ} [Group Γ] {E : Type uE} [MulAction Γ E] {B : Type uB}
variable (χ : Γ →* ℂˣ)

def twist (g : Γ) (x : E × ℂ) : E × ℂ :=
  (g • x.1, ((χ g)⁻¹).val * x.2)

theorem twist_one (x : E × ℂ) : twist χ 1 x = x := by
  apply Prod.ext
  · exact one_smul Γ x.1
  · change ((χ 1)⁻¹).val * x.2 = x.2
    rw [map_one, inv_one]
    exact one_mul x.2

theorem twist_mul (g h : Γ) (x : E × ℂ) :
    twist χ (g * h) x = twist χ g (twist χ h x) := by
  apply Prod.ext
  · exact mul_smul g h x.1
  · change ((χ (g * h))⁻¹).val * x.2 =
      ((χ g)⁻¹).val * (((χ h)⁻¹).val * x.2)
    rw [map_mul, mul_inv_rev, mul_comm ((χ h)⁻¹) ((χ g)⁻¹)]
    exact mul_assoc ((χ g)⁻¹).val ((χ h)⁻¹).val x.2

def orbitSetoid : Setoid (E × ℂ) where
  r x y := ∃ g : Γ, twist χ g x = y
  iseqv := {
    refl := fun x => ⟨1, twist_one χ x⟩
    symm := by
      rintro x _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← twist_mul, inv_mul_cancel, twist_one]
    trans := by
      rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, twist_mul χ h g x⟩ }

abbrev Total := Quotient (orbitSetoid (E := E) χ)

def q (x : E × ℂ) : Total (E := E) χ :=
  Quotient.mk (orbitSetoid χ) x

theorem q_eq_iff (x y : E × ℂ) :
    q χ x = q χ y ↔ ∃ g : Γ, twist χ g x = y := by
  unfold q
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    apply Quotient.sound
    exact h

variable (p : E → B)

def project (hinv : ∀ (g : Γ) (v : E), p (g • v) = p v) :
    Total (E := E) χ → B :=
  Quotient.lift (fun x : E × ℂ => p x.1) (by
    intro x y h
    change ∃ g : Γ, twist χ g x = y at h
    obtain ⟨g, rfl⟩ := h
    exact (hinv g x.1).symm)

variable (hinv : ∀ (g : Γ) (v : E), p (g • v) = p v)

theorem project_q (x : E × ℂ) :
    project χ p hinv (q χ x) = p x.1 := rfl

abbrev Fiber (b : B) :=
  {x : Total (E := E) χ // project χ p hinv x = b}

def iota {b : B} (u : E) (hu : p u = b) (z : ℂ) : Fiber χ p hinv b :=
  ⟨q χ (u, z), (project_q χ p hinv (u, z)).trans hu⟩

/-- Only the character value is cancelled, so the scalar may be zero. -/
theorem changeLift {b : B} (u : E) (hu : p u = b) (g : Γ) (z : ℂ) :
    iota χ p hinv (g • u) ((hinv g u).trans hu) z =
      iota χ p hinv u hu ((χ g).val * z) := by
  apply Subtype.ext
  change q χ (g • u, z) = q χ (u, (χ g).val * z)
  symm
  rw [q_eq_iff]
  refine ⟨g, ?_⟩
  change (g • u, ((χ g)⁻¹).val * ((χ g).val * z)) = (g • u, z)
  have hc : ((χ g)⁻¹).val * (χ g).val = (1 : ℂ) :=
    congrArg (fun a : ℂˣ => a.val) (inv_mul_cancel (χ g))
  rw [← mul_assoc, hc, one_mul]

/-- Surjectivity supplies a lift over every base point. For a specified lift,
the unique deck element determines the inverse coordinate on every orbit. -/
theorem fiberCoordinates (_hp : Function.Surjective p)
    (hdeck : ∀ u v : E, p u = p v → ∃! g : Γ, v = g • u)
    (b : B) (u : E) (hu : p u = b) :
    Function.Bijective (iota χ p hinv u hu) ∧
    (∃ coord : Fiber χ p hinv b → ℂ,
      Function.LeftInverse coord (iota χ p hinv u hu) ∧
      Function.RightInverse coord (iota χ p hinv u hu) ∧
      ∀ (g : Γ) (z : ℂ),
        coord (iota χ p hinv (g • u) ((hinv g u).trans hu) z) = (χ g).val * z) ∧
    ∀ (g : Γ) (z : ℂ),
      iota χ p hinv (g • u) ((hinv g u).trans hu) z =
        iota χ p hinv u hu ((χ g).val * z) := by
  have hinj : Function.Injective (iota χ p hinv u hu) := by
    intro z w h
    have hq : q χ (u, z) = q χ (u, w) := congrArg Subtype.val h
    obtain ⟨g, hg⟩ := (q_eq_iff χ (u, z) (u, w)).mp hq
    have hfix : u = g • u := (congrArg Prod.fst hg).symm
    have hg1 : g = 1 := (hdeck u u rfl).unique hfix (one_smul Γ u).symm
    rw [hg1, twist_one] at hg
    exact congrArg Prod.snd hg
  have hsur : Function.Surjective (iota χ p hinv u hu) := by
    rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn x ?_
    rintro ⟨v, z⟩ hv
    change p v = b at hv
    obtain ⟨g, rfl, _⟩ := hdeck u v (hu.trans hv.symm)
    exact ⟨(χ g).val * z, (changeLift χ p hinv u hu g z).symm⟩
  -- Injectivity makes the chosen coordinate independent of the representative.
  let coord : Fiber χ p hinv b → ℂ := fun x => Classical.choose (hsur x)
  have hr : Function.RightInverse coord (iota χ p hinv u hu) :=
    fun x => Classical.choose_spec (hsur x)
  have hl : Function.LeftInverse coord (iota χ p hinv u hu) :=
    fun z => hinj (hr (iota χ p hinv u hu z))
  refine ⟨⟨hinj, hsur⟩, ⟨coord, hl, hr, ?_⟩, changeLift χ p hinv u hu⟩
  intro g z
  exact (congrArg coord (changeLift χ p hinv u hu g z)).trans (hl _)

end

end ComplexFiberBundle.Geometry.PeriodMaps.CharacterQuotient
