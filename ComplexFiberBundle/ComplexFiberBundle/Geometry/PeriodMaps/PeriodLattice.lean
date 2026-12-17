import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCoordinates
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodExponential

/-! # The period lattice quotient in arbitrary rank -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

open Complex

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℤ)

def complexCoordinate (p : R × R) (i : Fin k) : ℂ := ⟨p.1 i, p.2 i⟩

def fromComplex (z : Fin k → ℂ) : R × R := (fun i => (z i).re, fun i => (z i).im)

@[simp] theorem complexCoordinate_fromComplex (z : Fin k → ℂ) (i : Fin k) :
    complexCoordinate (fromComplex z) i = z i := by
  exact Complex.ext rfl rfl

def periodUnits (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) (v : Coordinates R) :
    (Fin k → ℂˣ) × (Fin k → ℂˣ) :=
  let z := period Y X v
  (fun i => Units.mk0 (periodExp (complexCoordinate z.1 i)) (Complex.exp_ne_zero _),
    fun i => Units.mk0 (periodExp (complexCoordinate z.2 i)) (Complex.exp_ne_zero _))

def latticeVector (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) (m n : Z) : Coordinates R :=
  (((fun i => (m i : ℝ)) + X (fun i => (n i : ℝ)), Y (fun i => (n i : ℝ))), (0, 0))

/-- For complex coordinate vectors, equal normalized exponentials are
exactly integer translations of the real part. -/
theorem periodExp_vector_eq_iff (a b : R × R) :
    (∀ i, periodExp (complexCoordinate a i) = periodExp (complexCoordinate b i)) ↔
      ∃ n : Z, a = b + ((fun i => (n i : ℝ)), 0) := by
  constructor
  · intro h
    have hp (i : Fin k) := (periodExp_eq_iff _ _).mp (h i)
    choose n hn using hp
    refine ⟨n, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · have e := congrArg Complex.re (hn i)
      simpa [complexCoordinate] using e
    · have e := congrArg Complex.im (hn i)
      simpa [complexCoordinate] using e
  · rintro ⟨n, rfl⟩ i
    refine (periodExp_eq_iff _ _).mpr ⟨n i, ?_⟩
    apply Complex.ext <;> simp [complexCoordinate]

theorem periodUnits_eq_iff (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) (v w : Coordinates R) :
    periodUnits Y X v = periodUnits Y X w ↔
    ∃ m n : Z, v = w + latticeVector Y X m n := by
  constructor
  · intro h
    have hξ (i : Fin k) := congrArg (fun z : (Fin k → ℂˣ) × (Fin k → ℂˣ) => (z.1 i).val) h
    have hη (i : Fin k) := congrArg (fun z : (Fin k → ℂˣ) × (Fin k → ℂˣ) => (z.2 i).val) h
    obtain ⟨n, hn⟩ := (periodExp_vector_eq_iff (period Y X v).1 (period Y X w).1).mp hξ
    obtain ⟨m, hm⟩ := (periodExp_vector_eq_iff (period Y X v).2 (period Y X w).2).mp hη
    refine ⟨m, n, ?_⟩
    have h : period Y X v =
        period Y X w + (((fun i => (n i : ℝ)), 0), ((fun i => (m i : ℝ)), 0)) := Prod.ext hn hm
    rw [← period_translation] at h
    exact ((ofPeriod_period Y X v).symm.trans (congrArg (ofPeriod Y X) h)).trans
      (ofPeriod_period Y X _)
  · rintro ⟨m, n, rfl⟩
    have h := period_translation Y X w (fun i => (m i : ℝ)) (fun i => (n i : ℝ))
    change period Y X (w + latticeVector Y X m n) = _ at h
    apply Prod.ext
    · funext i
      apply Units.ext
      change periodExp (complexCoordinate (period Y X (w + latticeVector Y X m n)).1 i) =
        periodExp (complexCoordinate (period Y X w).1 i)
      rw [h]
      exact (periodExp_vector_eq_iff _ _).mpr ⟨n, rfl⟩ i
    · funext i
      apply Units.ext
      change periodExp (complexCoordinate (period Y X (w + latticeVector Y X m n)).2 i) =
        periodExp (complexCoordinate (period Y X w).2 i)
      rw [h]
      exact (periodExp_vector_eq_iff _ _).mpr ⟨m, rfl⟩ i

theorem periodUnits_surjective (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    Function.Surjective (periodUnits Y X) := by
  intro z
  have point (u : ℂˣ) : ∃ w : ℂ, periodExp w = u.val := by
    obtain ⟨q, hq⟩ := expQuotientEquiv.surjective u
    induction q using Quotient.inductionOn with
    | h v => exact ⟨v, congrArg Units.val hq⟩
  choose ξ hξ using fun i : Fin k => point (z.1 i)
  choose η hη using fun i : Fin k => point (z.2 i)
  let v := ofPeriod Y X (fromComplex ξ, fromComplex η)
  have hv : period Y X v = (fromComplex ξ, fromComplex η) := period_ofPeriod Y X _
  refine ⟨v, Prod.ext (funext fun i => Units.ext ?_) (funext fun i => Units.ext ?_)⟩
  · change periodExp (complexCoordinate (period Y X v).1 i) = _
    simpa only [hv, complexCoordinate_fromComplex] using hξ i
  · change periodExp (complexCoordinate (period Y X v).2 i) = _
    simpa only [hv, complexCoordinate_fromComplex] using hη i

/-- Quotient by the actual period lattice: see periodUnits_eq_iff for the
explicit integer-translation formula. -/
def periodLattice (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) : Setoid (Coordinates R) :=
  Setoid.ker (periodUnits Y X)

/-- The exponentiated period coordinates give an equivalence of the
underlying sets of the lattice quotient and the complex torus of periods. -/
def latticeEquivUnits (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    Quotient (periodLattice Y X) ≃ (Fin k → ℂˣ) × (Fin k → ℂˣ) :=
  Equiv.ofBijective (Quotient.lift (periodUnits Y X) (fun _ _ h => h)) (by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound h
    · intro z
      obtain ⟨v, hv⟩ := periodUnits_surjective Y X z
      exact ⟨Quotient.mk _ v, hv⟩)

end NonlinearHodge.PaperGeometry.PeriodCoordinates
