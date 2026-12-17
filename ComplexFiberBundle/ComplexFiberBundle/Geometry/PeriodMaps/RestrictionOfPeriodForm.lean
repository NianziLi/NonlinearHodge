import ComplexFiberBundle.Geometry.PeriodMaps.PeriodPotential
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientTopology
import ComplexFiberBundle.Geometry.PeriodMaps.RankOneDeRhamBundle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Filter
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodRestriction619

/- Li–Sheng, arXiv:2602.13838v3, §6, Lemma 6.19, line 2515,
   equation hodge_norm_kah_pot.

   We use the marked period lattice quotient and its exponentiated period
   coordinates. Logarithmic tangent coordinates are ordered as the real
   and imaginary parts of ξ and η. The imported periodLinearEquiv converts
   the original (q,p) coordinates to these coordinates.

   The convention for the total form is ω = (1/2) d dᶜ φ with
   dᶜ φ(v) = -dφ(Jv). The two derivatives below act on the total potential.
   Only the vertical calculation uses half_ddc_fiberPotential.

   The subsequent connection calculation in Proposition 6.20 remains
   separate. The parent Theorem 1.16 (= 6.32) still requires the curve
   family, the moduli spaces and the nonabelian Hodge comparison. -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev RC (n : ℕ) := Coordinates (Vec n)
abbrev TorPoint (n : ℕ) := (Fin n → ℂˣ) × (Fin n → ℂˣ)

variable {k : ℕ}

def coordinate (i : Fin k) : Vec k →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- The real coordinate pairing used in the polarized Hodge norm. -/
def realDot (n : ℕ) : Vec n →L[ℝ] Vec n →L[ℝ] ℝ :=
  ∑ i : Fin n, (coordinate i).smulRight (coordinate i)

private lemma realDot_comm (a b : Vec k) : realDot k a b = realDot k b a := by
  simp [realDot, coordinate, mul_comm]

def imagAut (B : (FamilyEnd k)ˣ) : Vec k ≃L[ℝ] Vec k :=
  (ContinuousLinearEquiv.unitsEquiv ℝ (Vec k)) B

/-- The real and imaginary parts of a symmetric period matrix with
positive definite imaginary part. -/
def IsSiegel (A : FamilyEnd k) (B : (FamilyEnd k)ˣ) : Prop :=
  (∀ a b : Vec k, realDot k (A a) b = realDot k a (A b)) ∧
  (∀ a b : Vec k, realDot k (imagAut B a) b = realDot k a (imagAut B b)) ∧
  (∀ a : Vec k, a ≠ 0 → 0 < realDot k (imagAut B a) a)

def periodFrame (A : FamilyEnd k) (B : (FamilyEnd k)ˣ) :
    RC k ≃ₗ[ℝ] RC k :=
  periodLinearEquiv (imagAut B).toLinearEquiv A.toLinearMap

private lemma periodFrame_complex (A : FamilyEnd k) (B : (FamilyEnd k)ˣ)
    (u : RC k) :
    structureB (periodFrame A B u) =
      periodFrame A B (structureA (imagAut B).toLinearEquiv u) := by
  change structureB (period (imagAut B).toLinearEquiv A.toLinearMap u) =
    period (imagAut B).toLinearEquiv A.toLinearMap
      (structureA (imagAut B).toLinearEquiv u)
  apply Prod.ext
  · apply Prod.ext <;> simp [structureB, period, structureA]
  · apply Prod.ext <;> simp [structureB, period, structureA] <;> abel

/-- Inverse period coordinates recover p from the imaginary parts alone. -/
private lemma potential_imaginary (A : FamilyEnd k) (B : (FamilyEnd k)ˣ)
    (r s : RC k) (h₁ : r.1.2 = s.1.2) (h₂ : r.2.2 = s.2.2) :
    fiberPotential (realDot k) (imagAut B) ((periodFrame A B).symm r) =
    fiberPotential (realDot k) (imagAut B) ((periodFrame A B).symm s) := by
  change fiberPotential (realDot k) (imagAut B)
      (ofPeriod (imagAut B).toLinearEquiv A.toLinearMap r) =
    fiberPotential (realDot k) (imagAut B)
      (ofPeriod (imagAut B).toLinearEquiv A.toLinearMap s)
  dsimp only [fiberPotential, ofPeriod]
  rw [h₁, h₂]

/-- The real polarized metric has blocks Y⁻¹ on q and Y on p. -/
def polarizedMetric (Y : Vec k ≃L[ℝ] Vec k) (u v : RC k) : ℝ :=
  realDot k (Y.symm u.1.1) v.1.1 + realDot k (Y.symm u.1.2) v.1.2 +
  realDot k (Y u.2.1) v.2.1 + realDot k (Y u.2.2) v.2.2

/-- The translation invariant fundamental form of the quotient fiber,
evaluated in logarithmic tangent coordinates. -/
def fiberKahler (A : FamilyEnd k) (B : (FamilyEnd k)ˣ) (u v : RC k) : ℝ :=
  polarizedMetric (imagAut B)
    ((periodFrame A B).symm (structureB u)) ((periodFrame A B).symm v)

private lemma fiberKahler_frame (A : FamilyEnd k) (B : (FamilyEnd k)ˣ)
    (u v : RC k) :
    fiberKahler A B (periodFrame A B u) (periodFrame A B v) =
      fiberOmegaA (realDot k) u v := by
  unfold fiberKahler
  simp only [periodFrame_complex, LinearEquiv.symm_apply_apply]
  let Y := imagAut B
  change realDot k (Y.symm (Y u.2.2)) v.1.1 +
      realDot k (Y.symm (Y u.2.1)) v.1.2 +
      realDot k (Y (-Y.symm u.1.2)) v.2.1 +
      realDot k (Y (-Y.symm u.1.1)) v.2.2 = _
  simp only [ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply, map_neg, ContinuousLinearMap.neg_apply]
  rw [realDot_comm u.1.2 v.2.1, realDot_comm u.1.1 v.2.2]
  unfold fiberOmegaA
  ring

/-- Imaginary logarithmic coordinate for the covering exp(2πiz). -/
def height (a : Fin k → ℂˣ) : Vec k :=
  fun i => -(Real.log ‖(a i : ℂ)‖) / (2 * Real.pi)

def moveOne (a : Fin k → ℂˣ) (z : Vec k × Vec k) (i : Fin k) : ℂˣ :=
  a i * Units.mk0 (periodExp (complexCoordinate z i)) (Complex.exp_ne_zero _)

def move (t : TorPoint k) (z : RC k) : TorPoint k :=
  (moveOne t.1 z.1, moveOne t.2 z.2)

/-- A representative retaining precisely the two imaginary coordinates
which occur in the Hodge norm. -/
def shadow (t : TorPoint k) : RC k :=
  ((0, height t.1), (0, height t.2))

private lemma moveOne_zero (a : Fin k → ℂˣ) : moveOne a 0 = a := by
  funext i
  apply Units.ext
  change (a i : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
    complexCoordinate (0 : Vec k × Vec k) i) = (a i : ℂ)
  have hz : complexCoordinate (0 : Vec k × Vec k) i = 0 := rfl
  rw [hz, mul_zero, Complex.exp_zero, mul_one]

lemma move_zero (t : TorPoint k) : move t 0 = t := by
  exact Prod.ext (moveOne_zero t.1) (moveOne_zero t.2)

private lemma height_moveOne (a : Fin k → ℂˣ) (z : Vec k × Vec k) :
    height (moveOne a z) = height a + z.2 := by
  funext i
  change -(Real.log ‖(a i : ℂ) * Complex.exp
      ((2 * (Real.pi : ℂ) * Complex.I) * complexCoordinate z i)‖) /
      (2 * Real.pi) = -(Real.log ‖(a i : ℂ)‖) / (2 * Real.pi) + z.2 i
  rw [norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (a i).ne_zero) (Real.exp_pos _).ne',
    Real.log_exp]
  have him : (complexCoordinate z i).im = z.2 i := rfl
  have hre : ((2 * (Real.pi : ℂ) * Complex.I) * complexCoordinate z i).re =
      -(2 * Real.pi * z.2 i) := by
    norm_num [Complex.mul_re, Complex.mul_im, him] <;> ring
  rw [hre]
  field_simp [Real.pi_ne_zero] <;> ring

/-- Directional differential in a real affine chart, evaluated using the
Fréchet derivative of the corresponding real line. -/
def directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (x v : F) : ℝ :=
  fderiv ℝ (fun r : ℝ => f (x + r • v)) 0 1

private lemma directional_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (hf : Differentiable ℝ f) (x v : F) :
    directional f x v = fderiv ℝ f x v := by
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hl : HasFDerivAt (fun r : ℝ => x + L r) L 0 :=
    (L.hasFDerivAt (x := (0 : ℝ))).const_add x
  have h := (hf (x + L 0)).hasFDerivAt.comp (0 : ℝ) hl
  change fderiv ℝ (f ∘ (fun r : ℝ => x + L r)) 0 1 = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, map_zero, add_zero]
  change fderiv ℝ f x ((1 : ℝ) • v) = _
  rw [one_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- In the holomorphic logarithmic chart the complex structure is
multiplication by i on the base and structureB on the period increments. -/
def chartDc (f : E × RC k → ℝ) (w a : E × RC k) : ℝ :=
  -directional f w (Complex.I • a.1, structureB a.2)

/-- The coordinate expression for i∂∂̄ applied to a real potential.
Constant coordinate fields commute, giving the antisymmetric difference. -/
def chartLevi (f : E × RC k → ℝ) (w u v : E × RC k) : ℝ :=
  (directional (fun y => chartDc f y v) w u -
    directional (fun y => chartDc f y u) w v) / 2

private lemma directional_fiber (f : E × RC k → ℝ) (g : RC k → ℝ)
    (b : E) (P : RC k ≃ₗ[ℝ] RC k) (x : RC k)
    (h : ∀ z, f (b, P z) = g (x + z)) (hg : Differentiable ℝ g)
    (z v : RC k) :
    directional f (b, P z) (0, P v) = fderiv ℝ g (x + z) v := by
  have he : (fun r : ℝ => f ((b, P z) + r • ((0 : E), P v))) =
      (fun r : ℝ => g ((x + z) + r • v)) := by
    funext r
    change f (b + r • (0 : E), P z + r • P v) = g (x + z + r • v)
    simpa only [smul_zero, add_zero, map_add, map_smul, add_assoc] using h (z + r • v)
  unfold directional
  rw [he]
  exact directional_eq g hg (x + z) v

/-- Restriction of the total Levi expression in a period frame. The
slice identity is established for the quotient potential below. -/
private lemma levi_frame (f : E × RC k → ℝ) (b : E)
    (A : FamilyEnd k) (B : (FamilyEnd k)ˣ) (x : RC k)
    (hf : ∀ z, f (b, periodFrame A B z) =
      fiberPotential (realDot k) (imagAut B) (x + z))
    (hadj : ∀ a c, realDot k (imagAut B a) c = realDot k a (imagAut B c))
    (u v : RC k) :
    chartLevi f (b, 0) (0, periodFrame A B u) (0, periodFrame A B v) =
      fiberOmegaA (realDot k) u v := by
  let P := periodFrame A B
  let Y := imagAut B
  have hp : Differentiable ℝ (fiberPotential (realDot k) Y) := by
    change Differentiable ℝ (fun z : RC k =>
      realDot k (Y.toContinuousLinearMap z.2.1) z.2.1 +
      realDot k (Y.toContinuousLinearMap z.2.2) z.2.2)
    fun_prop
  have hJ (c : RC k) : structureB (P c) = P (structureA Y.toLinearEquiv c) :=
    periodFrame_complex A B c
  have hdc (z c : RC k) :
      chartDc f (b, P z) (0, P c) = fiberDc (realDot k) Y (x + z) c := by
    change -directional f (b, P z) (Complex.I • (0 : E), structureB (P c)) =
      -(fderiv ℝ (fiberPotential (realDot k) Y) (x + z) (structureA Y.toLinearEquiv c))
    rw [smul_zero, hJ]
    exact congrArg (fun r : ℝ => -r)
      (directional_fiber f (fiberPotential (realDot k) Y) b P x hf hp z
        (structureA Y.toLinearEquiv c))
  have hdiff (c : RC k) : Differentiable ℝ (fun z => fiberDc (realDot k) Y z c) := by
    have he : (fun z : RC k => fiberDc (realDot k) Y z c) =
        (fun z : RC k => 2 * (realDot k z.2.1 c.1.2 + realDot k z.2.2 c.1.1)) :=
      funext (fun z => fiberDc_eq (realDot k) Y (realDot_comm (k := k)) hadj z c)
    rw [he]
    fun_prop
  have hd (a c : RC k) :
      directional (fun y => chartDc f y (0, P c)) (b, 0) (0, P a) =
      fderiv ℝ (fun y => fiberDc (realDot k) Y y c) x a := by
    simpa only [map_zero, add_zero] using
      (directional_fiber (fun y => chartDc f y (0, P c))
        (fun y => fiberDc (realDot k) Y y c) b P x (fun z => hdc z c) (hdiff c) 0 a)
  change (directional (fun y => chartDc f y (0, P v)) (b, 0) (0, P u) -
    directional (fun y => chartDc f y (0, P u)) (b, 0) (0, P v)) / 2 = _
  rw [hd u v, hd v u]
  exact half_ddc_fiberPotential (realDot k) Y (realDot_comm (k := k)) hadj x u v

variable {U : Set E}

/-- Extension off the open base chart, used only to give derivatives a
function on the ambient vector space. -/
private def baseAt (b : U) (z : E) : U := by
  classical
  exact if hz : z ∈ U then ⟨z, hz⟩ else b

private lemma baseAt_local (hU : IsOpen U) (b : U) :
    ∀ᶠ z in 𝓝 b.1, (baseAt b z).1 = z := by
  filter_upwards [hU.mem_nhds b.2] with z hz
  simp [baseAt, hz]

variable (X : U → FamilyEnd k) (Y : U → (FamilyEnd k)ˣ)
  (hX : Continuous X) (hY : Continuous Y)

/-- The actual marked lattice quotient used by the de Rham family. -/
abbrev Total := Quotient (Setoid.ker (familyPeriodUnits X Y))

def marking : Total X Y ≃ₜ (U × TorPoint k) :=
  familyQuotientHomeomorph X Y hX hY

def fiberInclusion (b : U) (t : TorPoint k) : Total X Y :=
  (marking X Y hX hY).symm (b, t)

/-- The exponentiated period torus parametrizes the entire fiber. -/
lemma fiber_points (b : U) (q : Total X Y) :
    (marking X Y hX hY q).1 = b ↔
      ∃ t : (periodTorus k).carrier, fiberInclusion X Y hX hY b t = q := by
  constructor
  · intro h
    refine ⟨(marking X Y hX hY q).2, ?_⟩
    rw [← h]
    exact (marking X Y hX hY).symm_apply_apply q
  · rintro ⟨t, rfl⟩
    simp only [fiberInclusion, Homeomorph.apply_symm_apply]

/-- The local logarithmic parametrization centered at t, with the base
coordinate left free. -/
def logLift (b : U) (t : TorPoint k) (w : E × RC k) : Total X Y :=
  fiberInclusion X Y hX hY (baseAt b w.1) (move t w.2)

lemma logLift_fiber (hU : IsOpen U) (b : U) (t : TorPoint k) (z : RC k) :
    logLift X Y hX hY b t (b.1, z) = fiberInclusion X Y hX hY b (move t z) := by
  have hb : baseAt b b.1 = b := by
    apply Subtype.ext
    exact (baseAt_local hU b).self_of_nhds
  change fiberInclusion X Y hX hY (baseAt b b.1) (move t z) = _
  rw [hb]

lemma logLift_center (hU : IsOpen U) (b : U) (t : TorPoint k) :
    logLift X Y hX hY b t (b.1, 0) = fiberInclusion X Y hX hY b t := by
  rw [logLift_fiber X Y hX hY hU, move_zero]

/-- The Hodge norm on the quotient. The imaginary logarithmic coordinates
recover pₓ = -ξᵧ and pᵧ = Y⁻¹(-Xξᵧ-ηᵧ) by ofPeriod. -/
def totalPhi (q : Total X Y) : ℝ :=
  let p := marking X Y hX hY q
  fiberPotential (realDot k) (imagAut (Y p.1))
    ((periodFrame (X p.1) (Y p.1)).symm (shadow p.2))

/-- The total-space form in the logarithmic tangent frame. Both base
and fiber directions are allowed in its defining derivatives. -/
def totalOmega (q : Total X Y) (u v : E × RC k) : ℝ :=
  let p := marking X Y hX hY q
  chartLevi (fun w => totalPhi X Y hX hY (logLift X Y hX hY p.1 p.2 w))
    (p.1.1, 0) u v

lemma translated_potential (hU : IsOpen U) (b : U) (t : TorPoint k) (z : RC k) :
    totalPhi X Y hX hY
        (logLift X Y hX hY b t (b.1, periodFrame (X b) (Y b) z)) =
      fiberPotential (realDot k) (imagAut (Y b))
        ((periodFrame (X b) (Y b)).symm (shadow t) + z) := by
  rw [logLift_fiber X Y hX hY hU]
  simp only [totalPhi, fiberInclusion, Homeomorph.apply_symm_apply]
  let P := periodFrame (X b) (Y b)
  have he : P.symm (shadow t + P z) = P.symm (shadow t) + z := by
    rw [map_add, P.symm_apply_apply]
  change fiberPotential (realDot k) (imagAut (Y b)) (P.symm (shadow (move t (P z)))) =
    fiberPotential (realDot k) (imagAut (Y b)) (P.symm (shadow t) + z)
  rw [← he]
  exact potential_imaginary (X b) (Y b) (shadow (move t (P z))) (shadow t + P z)
    (height_moveOne t.1 (P z).1) (height_moveOne t.2 (P z).2)

/-- Differential of the fiber inclusion in the charts of logLift_fiber. -/
private lemma inclusion_derivative (b : E) (v : RC k) :
    fderiv ℝ (fun z : RC k => (b, z)) 0 v = ((0 : E), v) := by
  let L : RC k →L[ℝ] (E × RC k) :=
    (0 : RC k →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (RC k))
  have he : (fun z : RC k => (b, z)) = fun z => (b, (0 : RC k)) + L z := by
    funext z
    change (b, z) = (b + 0, 0 + z)
    rw [add_zero, zero_add]
  rw [he, ((L.hasFDerivAt (x := 0)).const_add (b, (0 : RC k))).fderiv] <;> rfl

/-- Lemma 6.19. At every point of every marked period fiber, the pullback
of the total Hodge-potential form is the fundamental form g(J_A ·, ·)
of the polarized fiber metric. -/
theorem omega_restricts_to_fiber (hU : IsOpen U)
    (hπ : ∀ s : U, IsSiegel (X s) (Y s))
    (b : U) (t : (periodTorus k).carrier) (u v : RC k) :
    totalOmega X Y hX hY (fiberInclusion X Y hX hY b t)
      (fderiv ℝ (fun z : RC k => (b.1, z)) 0 u)
      (fderiv ℝ (fun z : RC k => (b.1, z)) 0 v) =
    fiberKahler (X b) (Y b) u v := by
  rw [inclusion_derivative b.1 u, inclusion_derivative b.1 v]
  simp only [totalOmega, fiberInclusion, Homeomorph.apply_symm_apply]
  let P := periodFrame (X b) (Y b)
  obtain ⟨a, ha⟩ := P.surjective u
  obtain ⟨c, hc⟩ := P.surjective v
  rw [← ha, ← hc]
  let f := fun w : E × RC k => totalPhi X Y hX hY (logLift X Y hX hY b t w)
  let x := P.symm (shadow t)
  have hf : ∀ z, f (b.1, P z) = fiberPotential (realDot k) (imagAut (Y b)) (x + z) :=
    translated_potential X Y hX hY hU b t
  exact (levi_frame f b.1 (X b) (Y b) x hf (hπ b).2.1 a c).trans
    (fiberKahler_frame (X b) (Y b) a c).symm

end NzLean.VariationNonabelianHodgeStructure.PeriodRestriction619

end