import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-! # The Higgs type condition when the complex structure varies -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.HitchinSlice

open Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- The (1,0) type condition in the configuration space. -/
def IsHiggsType (J : E →L[ℝ] E) (φ : E →L[ℝ] F) : Prop :=
  φ.comp J = Complex.I • φ

/-- The antiholomorphic component forced by the variation of J. -/
def higgsTypeCorrection (φ : E →L[ℝ] F) (m : E →L[ℝ] E) : E →L[ℝ] F :=
  (1 / (2 * Complex.I)) • φ.comp m

/-- The correction has (0,1) type since the infinitesimal change of
complex structure anticommutes with J. -/
theorem higgsTypeCorrection_anti {J m : E →L[ℝ] E} {φ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) (anti : m * J = -(J * m)) :
    (higgsTypeCorrection φ m).comp J = -(Complex.I • higgsTypeCorrection φ m) := by
  unfold higgsTypeCorrection
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
  change (1 / (2 * Complex.I)) • φ.comp (m * J) = _
  rw [anti, ContinuousLinearMap.comp_neg]
  change (1 / (2 * Complex.I)) • -((φ.comp J).comp m) = _
  rw [kind, ContinuousLinearMap.smul_comp, smul_neg, smul_comm]

/-- CTW Lemmas 3.3–3.4. The linearized Higgs type constraint is
equivalent to subtracting the Beltrami correction and retaining a
form of the reference (1,0) type. -/
theorem higgsTypeVariation_iff {J m : E →L[ℝ] E} {φ θ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) (anti : m * J = -(J * m)) :
    φ.comp m + θ.comp J = Complex.I • θ ↔ IsHiggsType J (θ - higgsTypeCorrection φ m) := by
  let c := higgsTypeCorrection φ m
  have twice : φ.comp m = Complex.I • c + Complex.I • c := by
    have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [← two_smul ℂ (Complex.I • c), smul_smul]
    change φ.comp m = (2 * Complex.I) • ((1 / (2 * Complex.I)) • φ.comp m)
    rw [smul_smul, mul_one_div_cancel h, one_smul]
  change φ.comp m + θ.comp J = Complex.I • θ ↔ (θ - c).comp J = Complex.I • (θ - c)
  rw [ContinuousLinearMap.sub_comp, higgsTypeCorrection_anti kind anti, sub_neg_eq_add, smul_sub]
  change _ ↔ θ.comp J + Complex.I • c = Complex.I • θ - Complex.I • c
  rw [twice]
  constructor <;> intro h
  · apply eq_sub_iff_add_eq.mpr
    calc
      θ.comp J + Complex.I • c + Complex.I • c = (Complex.I • c + Complex.I • c) + θ.comp J := by abel
      _ = _ := h
  · calc
      (Complex.I • c + Complex.I • c) + θ.comp J = θ.comp J + Complex.I • c + Complex.I • c := by abel
      _ = _ := eq_sub_iff_add_eq.mp h

/-- The affine endomorphism used in the almost-complex chart. -/
def beltramiShift (J m : E →L[ℝ] E) : E →L[ℝ] E := (1 / 2 : ℝ) • (J * m)

/-- The shift is a bounded real-linear operator in the chart parameter. -/
def beltramiShiftMap (J : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.compL ℝ E E E J

@[simp] theorem beltramiShiftMap_apply (J m : E →L[ℝ] E) :
    beltramiShiftMap J m = beltramiShift J m := rfl

def beltramiComplexStructure (J m : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 + beltramiShift J m) * J * Ring.inverse (1 + beltramiShift J m)

/-- The chart preserves the square of a complex structure by
conjugation. -/
theorem beltramiComplexStructure_sq {J m : E →L[ℝ] E}
    (square : J * J = -1) (invertible : IsUnit (1 + beltramiShift J m)) :
    beltramiComplexStructure J m * beltramiComplexStructure J m = -1 := by
  let g := 1 + beltramiShift J m
  change (g * J * Ring.inverse g) * (g * J * Ring.inverse g) = -1
  calc
    _ = g * J * (Ring.inverse g * g) * J * Ring.inverse g := by noncomm_ring
    _ = -(g * Ring.inverse g) := by
      rw [Ring.inverse_mul_cancel _ invertible, mul_one, mul_assoc g J J, square]
      simp
    _ = -1 := by rw [Ring.mul_inverse_cancel _ invertible]

/-- The Higgs coefficient in the varying type chart. Here φ may
already include the holomorphic Higgs variation of the affine chart. -/
def beltramiHiggsTypeChart (J m : E →L[ℝ] E) (φ : E →L[ℝ] F) : E →L[ℝ] F :=
  φ.comp (1 - beltramiShift J m)

/-- The finite type identity in CTW Lemma 3.17. -/
theorem beltramiHiggsTypeChart_type {J m : E →L[ℝ] E} {φ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) (anti : m * J = -(J * m))
    (invertible : IsUnit (1 + beltramiShift J m)) :
    IsHiggsType (beltramiComplexStructure J m) (beltramiHiggsTypeChart J m φ) := by
  let a := beltramiShift J m
  let g := 1 + a
  have shiftAnti : a * J = -(J * a) := by
    apply ContinuousLinearMap.ext
    intro w
    change (1 / 2 : ℝ) • J (m (J w)) = -(J ((1 / 2 : ℝ) • J (m w)))
    have h : m (J w) = -(J (m w)) := DFunLike.congr_fun anti w
    rw [h, map_neg, map_smul, smul_neg]
  have commute : ((1 - a) * g) * J = J * ((1 - a) * g) := by
    have pair : (1 - a) * g = 1 - a * a := by dsimp [g]; noncomm_ring
    rw [pair, sub_mul, mul_sub, one_mul, mul_one]
    congr 1
    calc
      (a * a) * J = a * (a * J) := mul_assoc _ _ _
      _ = -(a * (J * a)) := by rw [shiftAnti, mul_neg]
      _ = -((a * J) * a) := by rw [mul_assoc]
      _ = J * (a * a) := by rw [shiftAnti, neg_mul, neg_neg, mul_assoc]
  show (φ.comp (1 - a)).comp (g * J * Ring.inverse g) = Complex.I • φ.comp (1 - a)
  have assoc : (1 - a) * (g * J * Ring.inverse g) = J * (1 - a) := by
    calc
      _ = ((1 - a) * g) * J * Ring.inverse g := by noncomm_ring
      _ = J * (1 - a) * (g * Ring.inverse g) := by rw [commute]; noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ invertible, mul_one]
  calc
    _ = φ.comp ((1 - a) * (g * J * Ring.inverse g)) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = (φ.comp J).comp (1 - a) := by rw [assoc]; rfl
    _ = _ := by rw [kind, ContinuousLinearMap.smul_comp]

theorem beltramiShift_smul (J m : E →L[ℝ] E) (t : ℝ) :
    beltramiShift J (t • m) = t • beltramiShift J m := by
  apply ContinuousLinearMap.ext
  intro w
  change (1 / 2 : ℝ) • J (t • m w) = t • ((1 / 2 : ℝ) • J (m w))
  rw [map_smul, smul_comm]

theorem neg_comp_beltramiShift {J m : E →L[ℝ] E} {φ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) :
    -(φ.comp (beltramiShift J m)) = higgsTypeCorrection φ m := by
  have h : -((1 / 2 : ℝ) • Complex.I) = 1 / (2 * Complex.I) := by
    have nonzero : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    apply (eq_div_iff nonzero).2
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    calc
      _ = -(1 / 2 * 2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  have hc : φ.comp (beltramiShift J m) = (1 / 2 : ℝ) • ((φ.comp J).comp m) := by
    apply ContinuousLinearMap.ext
    intro w
    change φ ((1 / 2 : ℝ) • J (m w)) = (1 / 2 : ℝ) • φ (J (m w))
    exact φ.map_smul _ _
  rw [hc, kind, ContinuousLinearMap.smul_comp, ← smul_assoc, ← neg_smul, h]
  rfl

/-- The full chart derivative of the Higgs coefficient, before any
restriction to a line in the parameter space. -/
theorem beltramiHiggsTypeChart_hasFDerivAt {J : E →L[ℝ] E} {φ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) :
    HasFDerivAt (fun p : (E →L[ℝ] E) × (E →L[ℝ] F) =>
        beltramiHiggsTypeChart J p.1 (φ + p.2))
      (((1 / (2 * Complex.I)) • ContinuousLinearMap.compL ℝ E E F φ).coprod
        (ContinuousLinearMap.id ℝ (E →L[ℝ] F))) 0 := by
  let s := (beltramiShiftMap J).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] F))
  let ψ := ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] F)
  have d := (ψ.hasFDerivAt (x := 0)).const_add φ
  have ds := (s.hasFDerivAt (x := 0)).const_sub 1
  refine (d.clm_comp ds).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add, add_zero, sub_zero, ContinuousLinearMap.neg_apply]
  change φ.comp (-beltramiShift J p.1) + p.2 =
    higgsTypeCorrection φ p.1 + p.2
  rw [ContinuousLinearMap.comp_neg, neg_comp_beltramiShift kind]

/-- The variation of the Higgs coefficient is the free (1,0)
coefficient plus the forced Beltrami term. -/
theorem beltramiHiggsTypeChart_hasDerivAt {J m : E →L[ℝ] E} {φ : E →L[ℝ] F}
    (kind : IsHiggsType J φ) (ψ : E →L[ℝ] F) :
    HasDerivAt (fun t : ℝ => beltramiHiggsTypeChart J (t • m) (φ + t • ψ))
      (ψ + higgsTypeCorrection φ m) 0 := by
  have line : HasDerivAt (fun t : ℝ => t • (m,ψ)) (m,ψ) 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (m,ψ)
  have h := (beltramiHiggsTypeChart_hasFDerivAt kind).comp_hasDerivAt_of_eq
    (0 : ℝ) line (zero_smul ℝ (m,ψ)).symm
  change HasDerivAt (fun t : ℝ => beltramiHiggsTypeChart J (t • m) (φ + t • ψ))
    (higgsTypeCorrection φ m + ψ) 0 at h
  rwa [add_comm] at h

/-- The velocity of a configuration path satisfies the two
linearized constraints. -/
theorem higgsConfigurationPath_linearized
    {Jt : ℝ → E →L[ℝ] E} {φt : ℝ → E →L[ℝ] F} {m : E →L[ℝ] E} {θ : E →L[ℝ] F}
    (hJ : HasDerivAt Jt m 0) (hφ : HasDerivAt φt θ 0)
    (config : ∀ᶠ t : ℝ in 𝓝 0, Jt t * Jt t = -1 ∧ IsHiggsType (Jt t) (φt t)) :
    m * Jt 0 = -(Jt 0 * m) ∧ (φt 0).comp m + θ.comp (Jt 0) = Complex.I • θ := by
  have square_germ : (fun t => Jt t * Jt t) =ᶠ[𝓝 (0 : ℝ)] fun _ => -1 :=
    config.mono fun _ ht => ht.1
  have type_germ : (fun t => (φt t).comp (Jt t)) =ᶠ[𝓝 (0 : ℝ)] fun t => Complex.I • φt t :=
    config.mono fun _ ht => ht.2
  constructor
  · have zero := hasDerivAt_const (0 : ℝ) (c := (-1 : E →L[ℝ] E))
    have h := (hJ.mul hJ).unique (zero.congr_of_eventuallyEq square_germ)
    exact eq_neg_of_add_eq_zero_left h
  · have h := (hφ.hasFDerivAt.clm_comp hJ.hasFDerivAt).hasDerivAt.unique
      ((hφ.const_smul Complex.I).congr_of_eventuallyEq type_germ)
    simpa using h

section Complete

variable [CompleteSpace E]

/-- The almost-complex chart has derivative m along the line tm. -/
theorem beltramiComplexStructure_hasDerivAt {J m : E →L[ℝ] E}
    (square : J * J = -1) (anti : m * J = -(J * m)) :
    HasDerivAt (fun t : ℝ => beltramiComplexStructure J (t • m)) m 0 := by
  let s := beltramiShift J m
  let g : ℝ → E →L[ℝ] E := fun t => 1 + t • s
  have center : g 0 = 1 := by simp [g]
  have hg : HasDerivAt g s 0 := by
    simpa [g] using HasDerivAt.const_add (1 : E →L[ℝ] E) ((hasDerivAt_id (0 : ℝ)).smul_const s)
  have inverseDerivative : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.id ℝ (E →L[ℝ] E))) (1 : E →L[ℝ] E) := by
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
  have hi : HasDerivAt (Ring.inverse ∘ g) (-s) 0 :=
    inverseDerivative.comp_hasDerivAt_of_eq (0 : ℝ) hg center.symm
  have dm : s * J = (1 / 2 : ℝ) • m := by
    apply ContinuousLinearMap.ext
    intro w
    have h : m (J w) = -(J (m w)) := DFunLike.congr_fun anti w
    have hJ : J (J (m w)) = -(m w) := DFunLike.congr_fun square (m w)
    change (1 / 2 : ℝ) • J (m (J w)) = (1 / 2 : ℝ) • m w
    rw [h, map_neg, hJ, neg_neg]
  have md : J * s = -((1 / 2 : ℝ) • m) := by
    apply ContinuousLinearMap.ext
    intro w
    have hJ : J (J (m w)) = -(m w) := DFunLike.congr_fun square (m w)
    change J ((1 / 2 : ℝ) • J (m w)) = -((1 / 2 : ℝ) • m w)
    rw [map_smul, hJ, smul_neg]
  convert ((hg.mul_const J).mul hi) using 1
  · funext t
    simp only [beltramiComplexStructure, beltramiShift_smul, g, s, Pi.mul_apply, Function.comp_apply]
  · norm_num [center, dm, md, ← add_smul]

/-- On a sufficiently small line in the chart the new complex
structure and Higgs coefficient satisfy both configuration equations. -/
theorem eventually_beltramiConfiguration {J m : E →L[ℝ] E} {φ ψ : E →L[ℝ] F}
    (square : J * J = -1) (anti : m * J = -(J * m))
    (kind : IsHiggsType J φ) (kindVariation : IsHiggsType J ψ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      beltramiComplexStructure J (t • m) * beltramiComplexStructure J (t • m) = -1 ∧
      IsHiggsType (beltramiComplexStructure J (t • m))
        (beltramiHiggsTypeChart J (t • m) (φ + t • ψ)) := by
  let g : ℝ → E →L[ℝ] E := fun t => 1 + t • beltramiShift J m
  have ct : ContinuousAt g 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have units : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (g t) :=
    ct.eventually (Units.isOpen.mem_nhds (by simp [g] : IsUnit (g 0)))
  filter_upwards [units] with t ht
  rw [show g t = 1 + beltramiShift J (t • m) by rw [beltramiShift_smul]] at ht
  refine ⟨beltramiComplexStructure_sq square ht, beltramiHiggsTypeChart_type ?_ ?_ ht⟩
  · show (φ + t • ψ).comp J = Complex.I • (φ + t • ψ)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, kind, kindVariation, smul_add,
      smul_comm t Complex.I]
  · apply ContinuousLinearMap.ext
    intro w
    have h : m (J w) = -(J (m w)) := DFunLike.congr_fun anti w
    change t • m (J w) = -(J (t • m w))
    rw [h, map_smul, smul_neg]

/-- Each tangent satisfying the two linearized equations is the
velocity of a path in the configuration space on a neighborhood of
the reference point. -/
theorem exists_higgsConfigurationPath {J m : E →L[ℝ] E} {φ θ : E →L[ℝ] F}
    (square : J * J = -1) (anti : m * J = -(J * m)) (kind : IsHiggsType J φ)
    (linearized : φ.comp m + θ.comp J = Complex.I • θ) :
    ∃ Jt : ℝ → E →L[ℝ] E, ∃ φt : ℝ → E →L[ℝ] F,
      Jt 0 = J ∧ φt 0 = φ ∧ HasDerivAt Jt m 0 ∧ HasDerivAt φt θ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, Jt t * Jt t = -1 ∧ IsHiggsType (Jt t) (φt t) := by
  let ψ := θ - higgsTypeCorrection φ m
  have kindVariation : IsHiggsType J ψ := (higgsTypeVariation_iff kind anti).1 linearized
  refine ⟨fun t => beltramiComplexStructure J (t • m),
    fun t => beltramiHiggsTypeChart J (t • m) (φ + t • ψ), ?_, ?_,
    beltramiComplexStructure_hasDerivAt square anti, ?_,
    eventually_beltramiConfiguration square anti kind kindVariation⟩
  · simp [beltramiComplexStructure, beltramiShift]
  · simp [beltramiHiggsTypeChart, beltramiShift]
    rfl
  · simpa only [ψ, sub_add_cancel] using beltramiHiggsTypeChart_hasDerivAt (m := m) kind ψ

end Complete

end NonlinearHodge.PaperGeometry.HitchinSlice
