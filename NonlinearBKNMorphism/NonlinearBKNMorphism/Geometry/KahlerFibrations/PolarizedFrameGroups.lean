import NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit

noncomputable section

open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

theorem bihol_ext {g h : Bihol n Y} (he : ∀ y, g.e y = h.e y) : g = h := by
  cases g with
  | mk e he₁ he₂ =>
    cases h with
    | mk f hf₁ hf₂ =>
      have ef : e = f := Homeomorph.ext he
      subst f
      rfl

/-- The product acts on the left, so the right factor acts first. -/
scoped instance biholGroup : Group (Bihol n Y) where
  mul := Matsushima.composition
  one := ⟨Homeomorph.refl Y, mdifferentiable_id, mdifferentiable_id⟩
  inv := reverseBihol
  mul_assoc _ _ _ := bihol_ext fun _ => rfl
  one_mul _ := bihol_ext fun _ => rfl
  mul_one _ := bihol_ext fun _ => rfl
  inv_mul_cancel g := bihol_ext fun y => g.e.symm_apply_apply y

@[simp] theorem one_eval (y : Y) : (1 : Bihol n Y).e y = y := rfl

@[simp] theorem mul_eval (g h : Bihol n Y) (y : Y) :
    (g * h).e y = g.e (h.e y) := rfl

@[simp] theorem inv_eval (g : Bihol n Y) (y : Y) :
    (g⁻¹).e y = g.e.symm y := rfl

/-- Forget the holomorphicity conditions while keeping the action on the fiber. -/
def evalGroup (G : Subgroup (Bihol n Y)) : G →* (Y ≃ₜ Y) where
  toFun g := g.val.e
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evalGroup_injective (G : Subgroup (Bihol n Y)) :
    Function.Injective (evalGroup G) := by
  intro g h he
  exact Subtype.ext (bihol_ext fun y => congrArg (fun e : Y ≃ₜ Y => e y) he)

variable [MeasurableSpace Y] [BorelSpace Y] {ι : Type*}

@[simp] theorem pull_one (om : Forms n Y) : pull (1 : Bihol n Y) om = om := rfl

theorem pull_mul (g h : Bihol n Y) (om : Forms n Y) :
    pull (g * h) om = pull h (pull g om) := rfl

variable (L : LineAtlas n Y ι)

omit [BorelSpace Y] in
theorem lift_one : HolLift L (1 : Bihol n Y) L.τ := by
  refine ⟨L.nonzero, L.hol, ?_⟩
  intro i j i' j' y hi hj hi' hj'
  exact (L.cocycle i i' j' y hi hi' hj').trans (L.cocycle i j j' y hi hj hj').symm

/-- Inverting the lift interchanges the two local frames. -/
theorem lift_inv {g : Bihol n Y} {F : ι → ι → Y → ℂ} (hF : HolLift L g F) :
    HolLift L g⁻¹ (fun i j y => (F j i (g.e.symm y))⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j y hi hj
    exact inv_ne_zero (hF.1 j i _ hj (by simpa using hi))
  · intro i j c x hx hi hj
    have h : g.e (g.e.symm (c.param x)) ∈ L.U i := by simpa using hi
    exact (hF.2.1 j i (move g⁻¹ c) x hx hj h).inv (hF.1 j i (g.e.symm (c.param x)) hj h)
  · intro i j i' j' y hi hj hi' hj'
    have h : g.e (g.e.symm y) ∈ L.U i := by simpa using hi
    have h' : g.e (g.e.symm y) ∈ L.U i' := by simpa using hi'
    have eq := hF.2.2 j i j' i' (g.e.symm y) hj h hj' h'
    rw [g.e.apply_symm_apply] at eq
    change (F j' i' (g.e.symm y))⁻¹ * L.τ i i' y =
      L.τ j j' (g.e.symm y) * (F j i (g.e.symm y))⁻¹
    apply mul_left_cancel₀ (hF.1 j' i' (g.e.symm y) hj' h')
    rw [← mul_assoc, mul_inv_cancel₀ (hF.1 j' i' (g.e.symm y) hj' h'), one_mul,
      ← mul_assoc, eq, mul_assoc, mul_inv_cancel₀ (hF.1 j i (g.e.symm y) hj h), mul_one]

/-- Automorphisms admitting a holomorphic lift to the fixed polarization. -/
def polarizedGroup : Subgroup (Bihol n Y) where
  carrier := {g | ∃ F, HolLift L g F}
  one_mem' := ⟨_, lift_one L⟩
  mul_mem' := by
    rintro g h ⟨F, hF⟩ ⟨H, hH⟩
    exact Matsushima.compose_lifts hF hH
  inv_mem' := by
    rintro g ⟨F, hF⟩
    exact ⟨_, lift_inv L hF⟩

/-- Stabilizer of the form in the polarized automorphism group. -/
def unitaryGroup (om : Forms n Y) : Subgroup (Bihol n Y) where
  carrier := {g | Stabilizes L om g}
  one_mem' := ⟨pull_one om, (polarizedGroup L).one_mem⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨by rw [pull_mul, hg, hh], (polarizedGroup L).mul_mem hg' hh'⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨?_, (polarizedGroup L).inv_mem hg'⟩
    simpa only [pull_mul, hg] using
      (show pull (g * g⁻¹) om = om by rw [mul_inv_cancel, pull_one])

theorem unitary_le (om : Forms n Y) : unitaryGroup L om ≤ polarizedGroup L :=
  fun _ h => h.2

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
