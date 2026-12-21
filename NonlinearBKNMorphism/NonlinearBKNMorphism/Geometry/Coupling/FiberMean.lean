import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal

/-!
# Exterior powers on two horizontal lifts and a vertical tangent space

Restrict the total two-form to two real parameter directions and the
fiber. The mixed coefficients vanish by horizontality. We evaluate the
powers on the two parameters followed by any ordered vertical frame.
The quotient by the vertical top form gives the coefficients to be
integrated in Remark 4.7.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.FiberPower

open Bochner ExteriorAlgebra Transgression

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d m : ℕ}

abbrev Extended (V : Type*) := (ℝ × ℝ) × V

def a (V : Type*) [AddCommGroup V] [Module ℝ V] : Module.Dual ℝ (Extended V) :=
  (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) V)

def b (V : Type*) [AddCommGroup V] [Module ℝ V] : Module.Dual ℝ (Extended V) :=
  (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) V)

def vertical (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ (Extended V) :=
  { toFun := fun α => α.comp (LinearMap.snd ℝ (ℝ × ℝ) V)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Prepend the two ordered base parameters. -/
def extend (v : Fin d → V) : Fin (d+2) → Extended V :=
  Matrix.vecCons ((1,0),0) (Matrix.vecCons ((0,1),0) (fun i => (0,v i)))

private theorem det_head (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (h : M 0 0 = 1) (hz : ∀ i : Fin d, M 0 i.succ = 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]

theorem eval_pair (v : Fin d → V) (f : Fin d → Module.Dual ℝ V) :
    wedgeEval (extend v) (pair (a V) (b V) * ExteriorAlgebra.map (vertical V)
      (ιMulti ℝ d f)) = wedgeEval v (ιMulti ℝ d f) := by
  let F := Matrix.vecCons (a V) (Matrix.vecCons (b V) (vertical V ∘ f))
  have h : pair (a V) (b V) * ExteriorAlgebra.map (vertical V) (ιMulti ℝ d f) =
      ιMulti ℝ (d+2) F := by
    rw [map_apply_ιMulti, ιMulti_succ_apply, ιMulti_succ_apply, pair, mul_assoc]
    rfl
  rw [h, wedgeEval_multi, wedgeEval_multi, det_head _ rfl (by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl), det_head _ rfl (fun _ => rfl)]
  rfl

/-- The top-form coefficient is unchanged by adjoining the oriented
horizontal pair. -/
theorem eval_vertical_power (v : Fin (2*m) → V) (x y : Fin m → Module.Dual ℝ V) :
    wedgeEval (extend v) (pair (a V) (b V) *
      ExteriorAlgebra.map (vertical V) (volumeForm x y ^ m)) =
      wedgeEval v (volumeForm x y ^ m) := by
  rw [volumeForm_power, map_smul, mul_smul_comm, map_smul, map_smul, eval_pair]

def H (V : Type*) [AddCommGroup V] [Module ℝ V] (r : ℝ) := r • pair (a V) (b V)

private theorem h_square (r : ℝ) : H V r * H V r = 0 := by
  have h : ι ℝ (b V) * ι ℝ (a V) = -(ι ℝ (a V) * ι ℝ (b V)) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap (b V) (a V))
  unfold H pair
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc (ι ℝ (b V)), h,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ι_sq_zero, zero_mul, zero_mul, neg_zero,
    smul_zero, smul_zero]

theorem mixed_power (r : ℝ) (Z : ExteriorAlgebra ℝ (Module.Dual ℝ (Extended V))) (m : ℕ) :
    H V r * (H V r + Z) ^ m = H V r * Z ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ Z, ← mul_assoc]
    have h : Commute (H V r) (Z ^ n) := by
      apply Commute.pow_right
      unfold H
      apply Commute.smul_left
      clear ih
      induction Z using ExteriorAlgebra.induction with
      | algebraMap z => exact Algebra.commutes z _ |>.symm
      | ι z =>
        have h₁ : ι ℝ (b V) * ι ℝ z = -(ι ℝ z * ι ℝ (b V)) :=
          eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
        have h₂ : ι ℝ (a V) * ι ℝ z = -(ι ℝ z * ι ℝ (a V)) :=
          eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
        change ι ℝ (a V) * ι ℝ (b V) * ι ℝ z = _
        rw [mul_assoc, h₁, mul_neg, ← mul_assoc, h₂, neg_mul, neg_neg, mul_assoc]
        rfl
      | add _ _ h₁ h₂ => exact h₁.add_right h₂
      | mul _ _ h₁ h₂ => exact h₁.mul_right h₂
    rw [h.eq, mul_assoc, h_square, mul_zero, zero_add]

theorem eval_next_power (v : Fin (2*m) → V) (x y : Fin m → Module.Dual ℝ V) (r : ℝ) :
    wedgeEval (extend v)
      ((H V r + ExteriorAlgebra.map (vertical V) (volumeForm x y)) ^ (m+1)) =
      ((m : ℝ) + 1) * (r * wedgeEval v (volumeForm x y ^ m)) := by
  have he : ExteriorAlgebra.map (vertical V) (volumeForm x y) =
      volumeForm (vertical V ∘ x) (vertical V ∘ y) := by
    simp only [volumeForm, pair, map_sum, map_mul, map_apply_ι, Function.comp_apply]
  have e := normalized_power (vertical V ∘ x) (vertical V ∘ y) (a V) (b V) r
  rw [inv_smul_eq_iff₀ (by positivity : (m : ℝ) + 1 ≠ 0), ← he, ← map_pow] at e
  rw [H, e, map_smul, map_smul, eval_vertical_power, smul_eq_mul, smul_eq_mul]

theorem eval_mixed_power (v : Fin (2*m) → V) (x y : Fin m → Module.Dual ℝ V) (r : ℝ) :
    wedgeEval (extend v)
      (H V r * (H V r + ExteriorAlgebra.map (vertical V) (volumeForm x y)) ^ m) =
      r * wedgeEval v (volumeForm x y ^ m) := by
  rw [mixed_power, ← map_pow, H, smul_mul_assoc, map_smul, eval_vertical_power, smul_eq_mul]

end NonlinearBKNMorphism.Coupling.FiberPower

namespace NonlinearBKNMorphism.Coupling.FiberPower
open Bochner ExteriorAlgebra Transgression

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {m : ℕ}

/-- All components of the restriction to the two given tangent vectors
and the vertical image of R, expressed in the ordered coframe
a, b, dx₁, dy₁, ..., dxₘ, dyₘ. -/
def restricted (W : TwoForm A) (R : V →L[ℝ] A) (u v : A)
    (e : Module.Basis (Fin m) ℂ V) : ExteriorAlgebra ℝ (Module.Dual ℝ (Extended V)) :=
  H V (W ![u,v]) + ExteriorAlgebra.map (vertical V)
    (exterior e (fun x y => W ![R x,R y])) +
  ∑ i, (W ![u,R (e i)] • pair (a V) (vertical V (dx e i)) +
    W ![u,R (Complex.I • e i)] • pair (a V) (vertical V (dy e i)) +
    W ![v,R (e i)] • pair (b V) (vertical V (dx e i)) +
    W ![v,R (Complex.I • e i)] • pair (b V) (vertical V (dy e i)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
    {ω : Subfibrations.TwoForm V Y} {fr : Y → Module.Basis (Fin m) ℂ V}
    (hu : Unitary ω fr) (y : Y) (W : TwoForm A)
    (R : V →L[ℝ] A) (u v : A)
    (hv : ∀ x z, W ![R x,R z] = Global.val ω y ![x,z])
    (ho : ∀ z, W ![u,R z] = 0) (ho' : ∀ z, W ![v,R z] = 0)

include hu hv ho ho'

theorem restricted_eq :
    restricted W R u v (fr y) = H V (W ![u,v]) +
      ExteriorAlgebra.map (vertical V) (volumeForm (dx (fr y)) (dy (fr y))) := by
  simp only [restricted, hv, ho, ho', zero_smul, add_zero, Finset.sum_const_zero,
    exterior_fundamental hu]
  rfl

theorem eval_next (t : Fin (2*m) → V) :
    wedgeEval (extend t) (restricted W R u v (fr y) ^ (m+1)) =
      ((m : ℝ) + 1) * (W ![u,v] * wedgeEval t (omegaTop ω fr y)) := by
  rw [restricted_eq hu y W R u v hv ho ho', eval_next_power, omegaTop, exterior_fundamental hu]
  rfl

theorem eval_mixed (t : Fin (2*m) → V) :
    wedgeEval (extend t) (H V (W ![u,v]) * restricted W R u v (fr y) ^ m) =
      W ![u,v] * wedgeEval t (omegaTop ω fr y) := by
  rw [restricted_eq hu y W R u v hv ho ho', eval_mixed_power, omegaTop,
    exterior_fundamental hu]
  rfl

end NonlinearBKNMorphism.Coupling.FiberPower


/-!
# The mean of the horizontal block in Remark 4.7

Use the restriction of the total form to a compact complex fiber for
the integration measure. The two pushforwards are defined by taking
quotients of actual exterior powers with the vertical top form. The
minimal-coupling identity and the mean-zero normalization identify
both pushforwards with multiples of the descended correction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner FiberPower MeasureTheory Set
open scoped Manifold ContDiff

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

/-- A smooth parametrization of the given fiber by a complex manifold.
The Hermitian form is the pullback of the total form. -/
structure FiberSlice (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace Y] [ChartedSpace V Y]
    (f : X → S) (s : S) (W : Subfibrations.TwoForm A X) where
  e : Y ≃ {x // f x = s}
  smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ (fun y => (e y).val)
  positive : Subfibrations.Hermitian (baseComplex V Y)
    (Subfibrations.pullTwo V (fun y => (e y).val) W)

namespace FiberSlice
variable (F : FiberSlice V Y f s W)

def incl (y : Y) : X := (F.e y).val

omit [TopologicalSpace S] in
theorem projects (y : Y) : f (F.incl y) = s := (F.e y).property

def omega : Subfibrations.TwoForm V Y := Subfibrations.pullTwo V F.incl W

theorem vertical (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f) (y : Y) (z : V) :
    D A B f (F.incl y) (D V A F.incl y z) = 0 := by
  have he : f ∘ F.incl = fun _ => s := funext F.projects
  have d := mfderiv_comp y ((hf (F.incl y)).mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) F.incl y from
      (F.smooth y).mdifferentiableAt (by simp))
  rw [he, mfderiv_const] at d
  exact (DFunLike.congr_fun d z).symm

variable [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

local instance : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local notation "m" => Module.finrank ℂ V

def measure : Measure Y := wedgeVolume F.omega F.positive

def volume : ℝ := F.measure.real univ

omit [TopologicalSpace S] in
theorem metric_measure :
    F.measure = (baseMetric F.omega F.positive).volume (Module.finBasis ℝ V) m :=
  wedgeVolume_eq_metric F.positive

omit [TopologicalSpace S] in
theorem finite [CompactSpace Y] : IsFiniteMeasure F.measure := by
  rw [F.metric_measure]
  have := (baseMetric F.omega F.positive).locallyFinite (Module.finBasis ℝ V) m
  infer_instance

omit [TopologicalSpace S] in
theorem volume_pos [CompactSpace Y] [Nonempty Y] : 0 < F.volume := by
  have := F.finite
  have : F.measure.IsOpenPosMeasure := by
    rw [F.metric_measure]
    exact (baseMetric F.omega F.positive).openPos _ _
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos F.measure univ_nonempty).ne' (measure_ne_top _ _)

def frame := unitaryFrame F.omega F.positive

def vectors (y : Y) := chartVectors (realReference V) y y

def denominator (y : Y) : ℝ :=
  wedgeEval (vectors (V := V) y) (omegaTop F.omega F.frame y)

omit [TopologicalSpace S] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] in
theorem denominator_ne (y : Y) : F.denominator y ≠ 0 := by
  apply abs_pos.mp
  unfold denominator vectors frame
  rw [wedge_density (Ω := F.omega) F.positive (unitaryFrame_spec F.omega F.positive)]
  exact (baseMetric F.omega F.positive).density_pos _ _ y y (mem_chart_source V y)

variable (L : X → B →L[ℝ] A)

def horizontal (u v : B) (y : Y) : ℝ :=
  val W (F.incl y) ![L (F.incl y) u,L (F.incl y) v]

def restriction (u v : B) (y : Y) :=
  restricted (val W (F.incl y)) (D V A F.incl y) (L (F.incl y) u) (L (F.incl y) v) (F.frame y)

def mixedCoeff (u v : B) (y : Y) : ℝ :=
  wedgeEval (extend (vectors (V := V) y)) (H V (F.horizontal L u v y) * F.restriction L u v y ^ m) /
    F.denominator y

def powerCoeff (u v : B) (y : Y) : ℝ :=
  wedgeEval (extend (vectors (V := V) y)) (F.restriction L u v y ^ (m+1)) / F.denominator y

def mixedPush (u v : B) : ℝ := ∫ y, F.mixedCoeff L u v y ∂F.measure

def powerPush (u v : B) : ℝ := ∫ y, F.powerCoeff L u v y ∂F.measure

variable (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)

include hf orth

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] in
theorem mixedCoeff_eq (u v : B) (y : Y) :
    F.mixedCoeff L u v y = F.horizontal L u v y := by
  have h := eval_mixed (unitaryFrame_spec F.omega F.positive) y (val W (F.incl y))
    (D V A F.incl y) (L (F.incl y) u) (L (F.incl y) v)
    (fun x z => (val_pull F.incl W y x z).symm)
    (fun z => orth _ u _ (F.vertical hf y z)) (fun z => orth _ v _ (F.vertical hf y z))
    (vectors (V := V) y)
  exact (div_eq_iff (F.denominator_ne y)).mpr h

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] in
theorem powerCoeff_eq (u v : B) (y : Y) :
    F.powerCoeff L u v y = ((m : ℝ) + 1) * F.horizontal L u v y := by
  have h := eval_next (unitaryFrame_spec F.omega F.positive) y (val W (F.incl y))
    (D V A F.incl y) (L (F.incl y) u) (L (F.incl y) v)
    (fun x z => (val_pull F.incl W y x z).symm)
    (fun z => orth _ u _ (F.vertical hf y z)) (fun z => orth _ v _ (F.vertical hf y z))
    (vectors (V := V) y)
  exact (div_eq_iff (F.denominator_ne y)).mpr (h.trans (mul_assoc _ _ _).symm)

theorem powerPush_eq (u v : B) :
    F.powerPush L u v = ((m : ℝ) + 1) * F.mixedPush L u v := by
  simp only [powerPush, mixedPush, F.powerCoeff_eq L hf orth, F.mixedCoeff_eq L hf orth,
    integral_const_mul]

omit hf orth

variable [CompactSpace Y] {M : X → TwoForm B} {ζ : Subfibrations.TwoForm B S}

/-- The normalization concerns only the Hamiltonian potential. -/
structure MeanZero (M : X → TwoForm B) (F : FiberSlice V Y f s W) : Prop where
  integrable : ∀ u v, Integrable (fun y => M (F.incl y) ![u,v]) F.measure
  zero : ∀ u v, (∫ y, M (F.incl y) ![u,v] ∂F.measure) = 0

variable (mean : F.MeanZero M)
    (he : ∀ x u v, val W x ![L x u,L x v] + M x ![u,v] = val ζ (f x) ![u,v])

include mean he in
theorem horizontal_mean (u v : B) :
    (∫ y, F.horizontal L u v y ∂F.measure) = F.volume * val ζ s ![u,v] := by
  have := F.finite
  have eq (y : Y) : F.horizontal L u v y = val ζ s ![u,v] - M (F.incl y) ![u,v] := by
    apply eq_sub_iff_add_eq.mpr
    exact (he (F.incl y) u v).trans (by rw [F.projects])
  simp_rw [eq]
  rw [integral_sub (integrable_const _) (mean.integrable u v), mean.zero, sub_zero, integral_const,
    smul_eq_mul]
  rfl

include hf orth mean he in
/-- The correction is both the horizontal average and the normalized
fiber integral of the next exterior power of the full two-form. -/
theorem correction [Nonempty Y] (u v : B) :
    val ζ s ![u,v] = F.volume⁻¹ * F.mixedPush L u v ∧
    val ζ s ![u,v] = (((m : ℝ) + 1) * F.volume)⁻¹ * F.powerPush L u v := by
  have h : F.mixedPush L u v = F.volume * val ζ s ![u,v] := by
    simp only [mixedPush,F.mixedCoeff_eq L hf orth]
    exact F.horizontal_mean L mean he u v
  rw [F.powerPush_eq L hf orth, h, inv_mul_cancel_left₀ F.volume_pos.ne', ← mul_assoc ((m : ℝ) + 1) F.volume,
    inv_mul_cancel_left₀ (mul_pos (by positivity : (0 : ℝ) < m + 1) F.volume_pos).ne']
  exact ⟨rfl,rfl⟩

end FiberSlice

variable [FiniteDimensional ℝ B] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [IsManifold 𝓘(ℂ,V) 1 Y] [SecondCountableTopology Y] [CompactSpace Y] [Nonempty Y]
    {L : X → B →L[ℝ] A} {M : X → TwoForm B}

local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

/-- The descended correction together with both formulas of Remark 4.7.
Its existence and uniqueness come from the vertical Hamiltonian
equation and connected fibers. -/
theorem minimal_coupling_mean (P : Submersion A B V f)
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    (hL : Subfibrations.SmoothTwo (total A f (block W L)))
    (hM : Subfibrations.SmoothTwo (total A f M))
    (cover : HamiltonianCover V f W L M)
    (F : ∀ s, FiberSlice V Y f s W) (mean : ∀ s, (F s).MeanZero M) :
    ∃! ζ : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo ζ ∧
      (∀ x u v, val W x ![L x u,L x v] + M x ![u,v] = val ζ (f x) ![u,v]) ∧
      ∀ s u v, val ζ s ![u,v] = (F s).volume⁻¹ * (F s).mixedPush L u v ∧
        val ζ s ![u,v] = (((Module.finrank ℂ V : ℝ) + 1) * (F s).volume)⁻¹ *
          (F s).powerPush L u v := by
  obtain ⟨ζ,⟨hζ,e⟩,uniq⟩ := minimal_coupling P hs hc orth hL hM cover
  exact ⟨ζ,⟨hζ,e,fun s => (F s).correction L P.smooth orth (mean s) e⟩,
    fun η hη => uniq η ⟨hη.1,hη.2.1⟩⟩

end NonlinearBKNMorphism.Coupling.Global
