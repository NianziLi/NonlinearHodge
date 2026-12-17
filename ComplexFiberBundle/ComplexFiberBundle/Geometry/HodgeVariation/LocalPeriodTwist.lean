import ComplexFiberBundle.Geometry.PeriodMaps.MarkedPeriodTwist

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


/-- Hodge complex structure on the real period basis, with no Darboux
condition on that basis. -/
def J (X : L) (Y : Lˣ) : H →L[ℝ] H :=
  let P := ContinuousLinearMap.fst ℝ R R
  let Q := ContinuousLinearMap.snd ℝ R R
  let h := (Y⁻¹).val.comp (Q + X.comp P)
  h.prod (-(Y.val.comp P + X.comp h))

theorem J_apply (X : L) (Y : Lˣ) (v : H) :
    J X Y v = ((Y⁻¹).val (v.2 + X v.1),-(Y.val v.1 + X ((Y⁻¹).val (v.2 + X v.1)))) := rfl

structure Compatible (S : H →L[ℝ] H →L[ℝ] ℝ) (X : L) (Y : Lˣ) : Prop where
  symm : ∀ v w : H, S (J X Y v) w = S (J X Y w) v
  pos : ∀ v : H, v ≠ 0 → 0 < S (J X Y v) v

def A (Y : Lˣ) : C →ₗ[ℝ] C where
  toFun := structureA (ContinuousLinearEquiv.ofUnit Y).toLinearEquiv
  map_add' a b := by simp [structureA,map_add,add_comm]
  map_smul' c a := by simp [structureA,map_smul,smul_neg]

def B : C →ₗ[ℝ] C where
  toFun := structureB
  map_add' a b := by simp [structureB,add_comm]
  map_smul' c a := by simp [structureB,smul_neg]

theorem anti (Y : Lˣ) (v : C) : B (A Y v) = -A Y (B v) := by
  simpa [A,B] using! (congrArg Neg.neg
    (structures_anticommute (ContinuousLinearEquiv.ofUnit Y).toLinearEquiv v)).symm

def beta (Y : Lˣ) : C ≃ₗ[ℝ] C :=
  HitchinTwist.twistEquiv (A Y) B (structureA_sq _) structureB_sq (anti Y)

theorem beta_intertwines (Y : Lˣ) (v : C) : beta Y (A Y v) = B (beta Y v) :=
  HitchinTwist.twist_intertwines (A Y) B (structureA_sq _) structureB_sq (anti Y) v

theorem beta_inverse (Y : Lˣ) (v : C) :
    (beta Y).symm v = (Real.sqrt 2)⁻¹ • (v - A Y (B v)) := rfl

def theta (π : E → MarkedPeriodMatrix k) (b u : E) (z : C) : C :=
  let d := periodMatrixParts (fderiv ℂ π b u)
  let w := periodMatrixParts (π b)
  pulledHiggs d.1 d.2 (horizontalCoordinates w.1 w.2 z).2

def difference (π : E → MarkedPeriodMatrix k) (b u : E) (Y : Lˣ) (z : C) : C :=
  let y := ContinuousLinearEquiv.ofUnit Y;
  -(ofPeriod y.toLinearEquiv (periodMatrixParts (π b)).1.toLinearMap
    (pulledSymplecticCorrection π b u y z.1.2 z.2.2))

/-- Pointwise identities in logarithmic de Rham coordinates, without any
symmetry requirement on the period matrix or global extension of its domain. -/
theorem local_twist (π : E → MarkedPeriodMatrix k) (b u : E) (Y : Lˣ)
    (hπ : DifferentiableAt ℂ π b) (hy : (periodMatrixParts (π b)).2 = Y.val) (z : C) :
    let w := periodMatrixParts (π b)
    let r := horizontalCoordinates w.1 w.2 z
    let t := theta π b u z
    let d := difference π b u Y z
    periodCotangentTheta π (b, complexCotangentEquiv r) u = (0, complexCotangentEquiv t) ∧
    cotangentAntiholomorphicGM π b u z = complexCotangentEquiv (B (A Y t)) ∧
    complexCotangentEquiv.symm (cotangentAntiholomorphicGM π b u z) = B (A Y t) ∧
    d = (2 * Real.sqrt 2) • (beta Y).symm t ∧
    (2 * Real.sqrt 2)⁻¹ • beta Y d = t := by
  intro w r t d
  have gm : cotangentAntiholomorphicGM π b u z = complexCotangentEquiv (B (A Y t)) :=
    cotangentAntiholomorphicGM_eq π (fun _ => Y) b u hπ hy z
  have hd : d = (2 * Real.sqrt 2) • (beta Y).symm t := by
    let y := ContinuousLinearEquiv.ofUnit Y
    have e : r.2 = (-z.1.2,-y.symm (z.2.2 + w.1 z.1.2)) := by
      change (-z.1.2, Ring.inverse (periodMatrixParts (π b)).2
        (-(w.1 z.1.2) - z.2.2)) = _
      rw [hy,Ring.inverse_unit,show -(w.1 z.1.2) - z.2.2 = -(z.2.2 + w.1 z.1.2) by abel,
        map_neg]
      rfl
    change d = (2 * Real.sqrt 2) • (beta Y).symm
      (pulledHiggs (periodMatrixParts (fderiv ℂ π b u)).1
        (periodMatrixParts (fderiv ℂ π b u)).2 r.2)
    rw [e]
    exact holomorphicFamily_reconstruction π b u hπ y hy z.1.2 z.2.2
  refine ⟨periodCotangentTheta_real π b u r,gm,by rw [gm,LinearEquiv.symm_apply_apply],hd,?_⟩
  rw [hd,map_smul,LinearEquiv.apply_symm_apply,inv_smul_smul₀ (by positivity : 2*Real.sqrt 2 ≠ 0)]


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
