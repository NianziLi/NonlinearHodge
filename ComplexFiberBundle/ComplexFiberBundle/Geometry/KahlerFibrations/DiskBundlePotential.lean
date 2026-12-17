import ComplexFiberBundle.Geometry.ComplexBundles.ProductLeviForm
import ComplexFiberBundle.Geometry.HolomorphicConnections.Nonholomorphic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Li–Sheng, arXiv:2602.13838v3, Example 4.15, source line 1642.
The parent subsection is Relatively Kähler fibrations. We work in its
single product chart. The project's productLeviForm is one half of
 ddᶜ with dᶜφ = -dφ ∘ J, hence represents i∂∂̄φ. The horizontal equation
is orthogonality to all vertical vectors. The time domain below requires
the whole intervening trajectory to stay in the open unit disk.
The separate comparison in Theorem 1.16 (= 6.32) still requires the
geometry of curve families, the moduli spaces and the Hodge comparison.
-/

noncomputable section

open scoped ComplexConjugate ContDiff Topology
open Complex (I)
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
  (dCE productLeviForm productLeviForm_type11)
open NonlinearHodge.PaperGeometry.Nonholomorphic (conj_not_differentiableAt)

namespace NzLean.RelativelyKahlerFibrations
namespace Disk415

abbrev Point := ℂ × ℂ

def disk : Set ℂ := {z | ‖z‖ < 1}

def total : Set Point := {p | p.2 ∈ disk}

def bundleMap : Point → ℂ := Prod.fst

theorem disk_open : IsOpen disk := by
  unfold disk
  exact isOpen_lt continuous_norm continuous_const

theorem zero_mem_disk : (0 : ℂ) ∈ disk := by
  simp [disk]

theorem total_open : IsOpen total := by
  change IsOpen ((Prod.snd : Point → ℂ) ⁻¹' disk)
  exact disk_open.preimage continuous_snd

theorem total_eq : total = Set.prod (Set.univ : Set ℂ) disk := by
  apply Set.ext
  intro p
  change p.2 ∈ disk ↔ p.1 ∈ (Set.univ : Set ℂ) ∧ p.2 ∈ disk
  exact ⟨fun h => ⟨Set.mem_univ p.1, h⟩, fun h => h.2⟩

theorem bundle_surjective : Set.SurjOn bundleMap total Set.univ := by
  intro s _
  exact ⟨(s, 0), zero_mem_disk, rfl⟩

theorem bundle_derivative (p : Point) :
    HasFDerivAt bundleMap (ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt

/-- The four real coordinate functionals on the product chart. -/
def sr : Point →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

def si : Point →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

def zr : Point →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

def zi : Point →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem sr_apply (p : Point) : sr p = p.1.re := rfl
private theorem si_apply (p : Point) : si p = p.1.im := rfl
private theorem zr_apply (p : Point) : zr p = p.2.re := rfl
private theorem zi_apply (p : Point) : zi p = p.2.im := rfl

private theorem norm_square (z : ℂ) :
    ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Real coordinate expansion of the potential in the example. -/
def phi (p : Point) : ℝ :=
  zr p * zr p + zi p * zi p + 2 * (sr p * sr p + si p * si p) +
  sr p * (zr p * zr p - zi p * zi p) + 2 * si p * (zr p * zi p)

theorem phi_formula (p : Point) :
    (phi p : ℂ) = ((‖p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 : ℝ) : ℂ) +
      ((1 / 2 : ℝ) : ℂ) *
        (conj p.1 * p.2 ^ 2 + p.1 * (conj p.2) ^ 2) := by
  simp only [norm_square]
  apply Complex.ext <;>
    simp only [phi, sr_apply, si_apply, zr_apply, zi_apply, pow_two,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring

theorem phi_smooth : ∀ n, ContDiff ℝ n phi := by
  intro n
  have x : ContDiff ℝ n zr := zr.contDiff
  have y : ContDiff ℝ n zi := zi.contDiff
  have a : ContDiff ℝ n sr := sr.contDiff
  have b : ContDiff ℝ n si := si.contDiff
  have two : ContDiff ℝ n (fun _ : Point => (2 : ℝ)) := contDiff_const
  have h₁ := (x.mul x).add (y.mul y)
  have h₂ := two.mul ((a.mul a).add (b.mul b))
  have h₃ := a.mul ((x.mul x).sub (y.mul y))
  have h₄ := (two.mul b).mul (x.mul y)
  exact ((h₁.add h₂).add h₃).add h₄

/-- An evaluated Fréchet derivative. The witness is the actual continuous
linear derivative, so the calculation rules also prove differentiability. -/
def Dir (p u : Point) (f : Point → ℝ) (v : ℝ) : Prop :=
  ∃ L : Point →L[ℝ] ℝ, HasFDerivAt f L p ∧ L u = v

namespace Dir

theorem coord (p u : Point) (L : Point →L[ℝ] ℝ) : Dir p u L (L u) :=
  ⟨L, L.hasFDerivAt, rfl⟩

theorem lit (p u : Point) (r : ℝ) : Dir p u (fun _ => r) 0 :=
  ⟨0, hasFDerivAt_const r p, rfl⟩

variable {p u : Point} {f g : Point → ℝ} {v w : ℝ}

theorem add (hf : Dir p u f v) (hg : Dir p u g w) :
    Dir p u (fun q => f q + g q) (v + w) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨_, hA.add hB, ?_⟩
  change A u + B u = v + w
  rw [eA, eB]

theorem sub (hf : Dir p u f v) (hg : Dir p u g w) :
    Dir p u (fun q => f q - g q) (v - w) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨_, hA.sub hB, ?_⟩
  change A u - B u = v - w
  rw [eA, eB]

theorem neg (hf : Dir p u f v) : Dir p u (fun q => -f q) (-v) := by
  obtain ⟨A, hA, eA⟩ := hf
  refine ⟨_, hA.neg, ?_⟩
  change -(A u) = -v
  rw [eA]

theorem mul (hf : Dir p u f v) (hg : Dir p u g w) :
    Dir p u (fun q => f q * g q) (v * g p + f p * w) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨_, hA.mul hB, ?_⟩
  simp [smul_eq_mul, eA, eB]
  ring

theorem value (hf : Dir p u f v) : fderiv ℝ f p u = v := by
  obtain ⟨A, hA, eA⟩ := hf
  rw [hA.fderiv, eA]

end Dir

private def dPhiPoly (v p : Point) : ℝ :=
  2 * (zr p * zr v + zi p * zi v) +
  4 * (sr p * sr v + si p * si v) +
  sr v * (zr p * zr p - zi p * zi p) +
  2 * sr p * (zr p * zr v - zi p * zi v) +
  2 * si v * (zr p * zi p) +
  2 * si p * (zr v * zi p + zr p * zi v)

private theorem dPhi (p v : Point) :
    fderiv ℝ phi p v = dPhiPoly v p := by
  have x := Dir.coord p v zr
  have y := Dir.coord p v zi
  have a := Dir.coord p v sr
  have b := Dir.coord p v si
  have two := Dir.lit p v 2
  have h₁ := (x.mul x).add (y.mul y)
  have h₂ := two.mul ((a.mul a).add (b.mul b))
  have h₃ := a.mul ((x.mul x).sub (y.mul y))
  have h₄ := (two.mul b).mul (x.mul y)
  have h := ((h₁.add h₂).add h₃).add h₄
  refine h.value.trans ?_
  simp only [dPhiPoly, zero_mul, zero_add]
  ring

private def hessPoly (p u v : Point) : ℝ :=
  2 * (zr u * zr v + zi u * zi v) +
  4 * (sr u * sr v + si u * si v) +
  2 * sr v * (zr p * zr u - zi p * zi u) +
  2 * sr u * (zr p * zr v - zi p * zi v) +
  2 * sr p * (zr u * zr v - zi u * zi v) +
  2 * si v * (zr u * zi p + zr p * zi u) +
  2 * si u * (zr v * zi p + zr p * zi v) +
  2 * si p * (zr v * zi u + zr u * zi v)

private theorem ddPhi (p u v : Point) :
    fderiv ℝ (fun q => -dPhiPoly v q) p u = -hessPoly p u v := by
  have x := Dir.coord p u zr
  have y := Dir.coord p u zi
  have a := Dir.coord p u sr
  have b := Dir.coord p u si
  have k := Dir.lit p u
  have h₁ := (k 2).mul ((x.mul (k (zr v))).add (y.mul (k (zi v))))
  have h₂ := (k 4).mul ((a.mul (k (sr v))).add (b.mul (k (si v))))
  have h₃ := (k (sr v)).mul ((x.mul x).sub (y.mul y))
  have h₄ := ((k 2).mul a).mul ((x.mul (k (zr v))).sub (y.mul (k (zi v))))
  have h₅ := ((k 2).mul (k (si v))).mul (x.mul y)
  have h₆ := ((k 2).mul b).mul (((k (zr v)).mul y).add (x.mul (k (zi v))))
  have h := ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  refine h.neg.value.trans ?_
  simp only [hessPoly, zero_mul, mul_zero, zero_add, add_zero]
  ring

/-- Multiplication by i on each complex coordinate. -/
def J : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ

theorem J_apply (w : ℂ) : J w = I * w := rfl

def rot (v : Point) : Point := (J v.1, J v.2)

def omega : Point → Point → Point → ℝ :=
  productLeviForm phi J.toLinearMap (fun _ : ℂ => J)

private theorem dCE_value (p a b : Point) :
    fderiv ℝ (fun q => dCE phi J.toLinearMap (fun _ : ℂ => J) q b) p a =
      -hessPoly p a (rot b) := by
  have e : (fun q => dCE phi J.toLinearMap (fun _ : ℂ => J) q b) =
      (fun q => -dPhiPoly (rot b) q) := by
    funext q
    change -(fderiv ℝ phi q (rot b)) = _
    rw [dPhi]
  rw [e, ddPhi]

private theorem sr_rot (v : Point) : sr (rot v) = -si v := by
  simp [sr_apply, si_apply, rot, J_apply, Complex.mul_re]

private theorem si_rot (v : Point) : si (rot v) = sr v := by
  simp [sr_apply, si_apply, rot, J_apply, Complex.mul_im]

private theorem zr_rot (v : Point) : zr (rot v) = -zi v := by
  simp [zr_apply, zi_apply, rot, J_apply, Complex.mul_re]

private theorem zi_rot (v : Point) : zi (rot v) = zr v := by
  simp [zr_apply, zi_apply, rot, J_apply, Complex.mul_im]

private def fixedPart (a b : Point) : ℝ :=
  4 * (sr a * si b - si a * sr b) + 2 * (zr a * zi b - zi a * zr b)

private def xPart (a b : Point) : ℝ :=
  2 * (zr a * si b - zi a * sr b + sr a * zi b - si a * zr b)

private def yPart (a b : Point) : ℝ :=
  2 * (sr a * zr b + si a * zi b - zr a * sr b - zi a * si b)

private theorem omega_coords (p a b : Point) :
    omega p a b = fixedPart a b + zr p * xPart a b + zi p * yPart a b := by
  unfold omega productLeviForm
  rw [dCE_value p a b, dCE_value p b a]
  simp only [hessPoly, fixedPart, xPart, yPart, sr_rot, si_rot, zr_rot, zi_rot]
  ring

/-- The Hermitian coefficient matrix in the order (s,z). Its first
argument is complex linear and its second argument is conjugate linear. -/
def herm (p a b : Point) : ℂ :=
  (2 * a.1 + p.2 * a.2) * conj b.1 +
  (conj p.2 * a.1 + a.2) * conj b.2

private theorem twice_complex (w : ℂ) : 2 * w = w + w := two_mul w

theorem omega_herm (p a b : Point) :
    omega p a b = -2 * (herm p a b).im := by
  simp only [omega_coords, fixedPart, xPart, yPart, sr_apply, si_apply,
    zr_apply, zi_apply, herm, twice_complex, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem gram (p : Point) :
    herm p (1,0) (1,0) = 2 ∧ herm p (1,0) (0,1) = conj p.2 ∧
    herm p (0,1) (1,0) = p.2 ∧ herm p (0,1) (0,1) = 1 := by
  simp [herm]

private theorem omega_smooth :
    ContDiff ℝ ∞ (fun q : Point × Point × Point => omega q.1 q.2.1 q.2.2) := by
  have z : ContDiff ℝ ∞ (fun q : Point × Point × Point => q.1.2) :=
    contDiff_fst.snd
  have a : ContDiff ℝ ∞ (fun q : Point × Point × Point => q.2.1.1) :=
    contDiff_snd.fst.fst
  have u : ContDiff ℝ ∞ (fun q : Point × Point × Point => q.2.1.2) :=
    contDiff_snd.fst.snd
  have b : ContDiff ℝ ∞ (fun q : Point × Point × Point => q.2.2.1) :=
    contDiff_snd.snd.fst
  have v : ContDiff ℝ ∞ (fun q : Point × Point × Point => q.2.2.2) :=
    contDiff_snd.snd.snd
  have cc : ContDiff ℝ ∞ (fun w : ℂ => conj w) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
  have two : ContDiff ℝ ∞ (fun _ : Point × Point × Point => (2 : ℂ)) :=
    contDiff_const
  have h₁ := ((two.mul a).add (z.mul u)).mul (cc.comp b)
  have h₂ := (((cc.comp z).mul a).add u).mul (cc.comp v)
  have hi : ContDiff ℝ ∞
      (fun q : Point × Point × Point => (herm q.1 q.2.1 q.2.2).im) :=
    Complex.imCLM.contDiff.comp (h₁.add h₂)
  have m : ContDiff ℝ ∞ (fun _ : Point × Point × Point => (-2 : ℝ)) :=
    contDiff_const
  simp only [omega_herm]
  exact m.mul hi

private theorem omega_add (p a b c : Point) :
    omega p (a + b) c = omega p a c + omega p b c := by
  simp only [omega_coords, fixedPart, xPart, yPart, map_add]
  ring

private theorem omega_smul (p : Point) (r : ℝ) (a b : Point) :
    omega p (r • a) b = r * omega p a b := by
  simp only [omega_coords, fixedPart, xPart, yPart, map_smul, smul_eq_mul]
  ring

private theorem omega_skew (p a b : Point) :
    omega p a b = -omega p b a := by
  unfold omega productLeviForm
  ring

private theorem omega_type11 (p a b : Point) :
    omega p (rot a) (rot b) = omega p a b := by
  have sq (w : ℂ) : J (J w) = -w := by
    rw [J_apply, J_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hA : DifferentiableAt ℝ (fun _ : ℂ => J) p.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) J p.2).differentiableAt
  exact productLeviForm_type11 phi J.toLinearMap (fun _ : ℂ => J)
    p.1 p.2 a b (phi_smooth 2).contDiffAt hA sq
    (Filter.Eventually.of_forall fun _ => sq) (by
      intro u v
      simp [fderiv_const_apply])

/-- The cyclic expression is dω on the three fixed coordinate fields. -/
theorem omega_closed (p a b c : Point) :
    fderiv ℝ (fun q => omega q b c) p a +
    fderiv ℝ (fun q => omega q c a) p b +
    fderiv ℝ (fun q => omega q a b) p c = 0 := by
  have df (u v w : Point) :
      fderiv ℝ (fun q => omega q v w) p u =
        zr u * xPart v w + zi u * yPart v w := by
    have k := Dir.lit p u
    have h₀ := k (fixedPart v w)
    have h₁ := (Dir.coord p u zr).mul (k (xPart v w))
    have h₂ := (Dir.coord p u zi).mul (k (yPart v w))
    have h := (h₀.add h₁).add h₂
    simp only [omega_coords]
    refine h.value.trans ?_
    ring
  rw [df a b c, df b c a, df c a b]
  unfold xPart yPart
  ring

/-- Completing the square exhibits the Schur complement 2 - |z|². -/
theorem omega_diagonal (p a : Point) :
    omega p a (rot a) =
      2 * ((2 - ‖p.2‖ ^ 2) * ‖a.1‖ ^ 2 + ‖a.2 + conj p.2 * a.1‖ ^ 2) := by
  simp only [omega_herm, herm, twice_complex, rot, J_apply, norm_square,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

theorem omega_positive (p : Point) (hp : p ∈ total) (a : Point) (ha : a ≠ 0) :
    0 < omega p a (rot a) := by
  have hz : ‖p.2‖ < 1 := hp
  have hb : 0 < 2 - ‖p.2‖ ^ 2 := by
    nlinarith only [hz, mul_nonneg (norm_nonneg p.2) (sub_nonneg.mpr hz.le)]
  rw [omega_diagonal]
  refine mul_pos (by norm_num) ?_
  by_cases hs : a.1 = 0
  · have hv : a.2 ≠ 0 := fun e => ha (Prod.ext hs e)
    simpa [hs] using (pow_pos (norm_pos_iff.mpr hv) 2)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hb (pow_pos (norm_pos_iff.mpr hs) 2)) (sq_nonneg _)

/-- The coordinate definition of a Kähler form on an open part of ℂ².
Smoothness is joint in the point and both tangent arguments. The closedness
identity is the exterior derivative evaluated on arbitrary fixed fields. -/
def KahlerOn (U : Set Point) (w : Point → Point → Point → ℝ) : Prop :=
  IsOpen U ∧
  ContDiffOn ℝ ∞ (fun q : Point × Point × Point => w q.1 q.2.1 q.2.2)
    {q | q.1 ∈ U} ∧
  ∀ p ∈ U,
    (∀ a b c : Point, w p (a + b) c = w p a c + w p b c) ∧
    (∀ (r : ℝ) (a b : Point), w p (r • a) b = r * w p a b) ∧
    (∀ a b c : Point, w p a (b + c) = w p a b + w p a c) ∧
    (∀ (r : ℝ) (a b : Point), w p a (r • b) = r * w p a b) ∧
    (∀ a b : Point, w p a b = -w p b a) ∧
    (∀ a : Point, w p a a = 0) ∧
    (∀ a b : Point, w p (rot a) (rot b) = w p a b) ∧
    (∀ a b c : Point,
      fderiv ℝ (fun q => w q b c) p a +
      fderiv ℝ (fun q => w q c a) p b +
      fderiv ℝ (fun q => w q a b) p c = 0) ∧
    (∀ a : Point, a ≠ 0 → 0 < w p a (rot a))

theorem kahler : KahlerOn total omega := by
  refine ⟨total_open, omega_smooth.contDiffOn, ?_⟩
  intro p hp
  refine ⟨omega_add p, omega_smul p, ?_, ?_, omega_skew p, ?_,
    omega_type11 p, omega_closed p, omega_positive p hp⟩
  · intro a b c
    rw [omega_skew p a (b + c), omega_add p b c a,
      omega_skew p b a, omega_skew p c a]
    ring
  · intro r a b
    rw [omega_skew p a (r • b), omega_smul p r b a, omega_skew p b a]
    ring
  · intro a
    unfold omega productLeviForm
    rw [sub_self, zero_div]

/-- Equation rel_kah_lift in fiber dimension one. -/
def Gamma (p : Point) : ℂ :=
  -((herm p (0,1) (0,1))⁻¹ * herm p (1,0) (0,1))

theorem Gamma_eq (p : Point) : Gamma p = -conj p.2 := by
  unfold Gamma
  rw [(gram p).2.2.2, (gram p).2.1, inv_one, one_mul]

theorem Gamma_smooth : ContDiff ℝ ∞ Gamma := by
  have e : Gamma = fun p : Point => -conj p.2 := funext Gamma_eq
  have h : ContDiff ℝ ∞ (fun p : Point => p.2) := contDiff_snd
  rw [e]
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h).neg

/-- The vertical tangent space is precisely the second factor. -/
def Horizontal (p a : Point) : Prop := ∀ v : ℂ, omega p a (0,v) = 0

private theorem detect_zero (c : ℂ)
    (h : ∀ w : ℂ, -2 * (c * conj w).im = 0) : c = 0 := by
  apply Complex.ext
  · have hi := h I
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, mul_neg,
      mul_one, add_zero] at hi ⊢
    linarith only [hi]
  · have h₁ := h 1
    simp only [map_one, mul_one, Complex.zero_im] at h₁ ⊢
    linarith only [h₁]

theorem horizontal_iff (p a : Point) :
    Horizontal p a ↔ a.2 = Gamma p * a.1 := by
  have e (v : ℂ) : omega p a (0,v) =
      -2 * ((a.2 - Gamma p * a.1) * conj v).im := by
    rw [omega_herm, Gamma_eq]
    simp [herm, sub_eq_add_neg, add_comm]
  constructor
  · intro h
    apply sub_eq_zero.mp
    exact detect_zero _ (fun v => (e v).symm.trans (h v))
  · intro h v
    rw [e v, h]
    simp

theorem horizontal_lift (p : Point) (u : ℂ) (a : Point) :
    (fderiv ℂ bundleMap p a = u ∧ Horizontal p a) ↔
      a = (u, Gamma p * u) := by
  rw [(bundle_derivative p).fderiv, horizontal_iff]
  change (a.1 = u ∧ a.2 = Gamma p * a.1) ↔ _
  constructor
  · rintro ⟨hu, hv⟩
    exact Prod.ext hu (by rw [hv, hu])
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Relative holomorphy requires holomorphy of this coefficient in z
for each fixed s. The failure occurs at every point of every fiber. -/
theorem Gamma_not_at (s z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w => Gamma (s,w)) z := by
  intro h
  apply conj_not_differentiableAt z
  have e : (fun w : ℂ => -Gamma (s,w)) = conj := by
    funext w
    simp [Gamma_eq]
  rw [← e]
  exact h.neg

private theorem not_on_of_not_at {U : Set ℂ} {g : ℂ → ℂ} (ho : IsOpen U)
    (hz : 0 ∈ U) (hn : ¬ DifferentiableAt ℂ g 0) :
    ¬ DifferentiableOn ℂ g U := by
  intro h
  exact hn ((h 0 hz).differentiableAt (ho.mem_nhds hz))

theorem Gamma_not_on (s : ℂ) :
    ¬ DifferentiableOn ℂ (fun w => Gamma (s,w)) disk :=
  not_on_of_not_at disk_open zero_mem_disk (Gamma_not_at s 0)

/-- The path is the real axis with its usual time parameter. -/
def path (t : ℝ) : ℂ := (t : ℂ)

private theorem cast_derivative {g : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun r => (g r : ℂ)) (v : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

theorem path_derivative (t : ℝ) : HasDerivAt path 1 t := by
  change HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t
  simpa using cast_derivative (hasDerivAt_id t)

/-- Both coordinate velocities are taken with respect to real time. -/
def HorizontalAt (w : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ u v : ℂ, HasDerivAt path u t ∧ HasDerivAt w v t ∧
    Horizontal (path t, w t) (u,v)

theorem lift_ode (w : ℝ → ℂ) (t : ℝ) :
    HorizontalAt w t ↔ HasDerivAt w (-conj (w t)) t := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    have eu : u = 1 := hu.unique (path_derivative t)
    have ev : v = -conj (w t) := by
      simpa [Gamma_eq, eu] using (horizontal_iff (path t, w t) (u,v)).mp h
    rw [ev] at hv
    exact hv
  · intro h
    refine ⟨1, -conj (w t), path_derivative t, h, ?_⟩
    simp [horizontal_iff, Gamma_eq]

/-- The ambient solution, subsequently restricted to the admissible disk domain. -/
def tau (t : ℝ) (z : ℂ) : ℂ :=
  ((Real.exp (-t) * z.re : ℝ) : ℂ) + I * ((Real.exp t * z.im : ℝ) : ℂ)

theorem tau_re (t : ℝ) (z : ℂ) : (tau t z).re = Real.exp (-t) * z.re := by
  simp only [tau, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    sub_zero, add_zero]

theorem tau_im (t : ℝ) (z : ℂ) : (tau t z).im = Real.exp t * z.im := by
  simp only [tau, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add]

theorem tau_formula (t x y : ℝ) :
    tau t ((x : ℂ) + I * (y : ℂ)) =
      ((Real.exp (-t) * x : ℝ) : ℂ) + I * ((Real.exp t * y : ℝ) : ℂ) := by
  simp only [tau, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    add_zero, sub_zero]

theorem tau_zero (z : ℂ) : tau 0 z = z := by
  apply Complex.ext
  · rw [tau_re, neg_zero, Real.exp_zero, one_mul]
  · rw [tau_im, Real.exp_zero, one_mul]

private theorem exp_minus_derivative (t : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
  have hn : HasDerivAt (fun r : ℝ => -r) (-1) t := (hasDerivAt_id t).neg
  simpa only [Function.comp_def, smul_eq_mul, mul_neg, neg_mul, mul_one,
    one_mul] using (Real.hasDerivAt_exp (-t)).comp t hn

theorem tau_derivative (t : ℝ) (z : ℂ) :
    HasDerivAt (fun r => tau r z) (-conj (tau t z)) t := by
  have dx := cast_derivative ((exp_minus_derivative t).mul_const z.re)
  have dy := cast_derivative ((Real.hasDerivAt_exp t).mul_const z.im)
  have e : -conj (tau t z) =
      ((-Real.exp (-t) * z.re : ℝ) : ℂ) + I * ((Real.exp t * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, tau_re, tau_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [e]
  exact dx.add (dy.const_mul I)

private theorem same_value {g : ℝ → ℝ} {t : ℝ}
    (h : ∀ r ∈ Set.uIcc 0 t, HasDerivAt g 0 r) : g t = g 0 := by
  have hc : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0 : ℝ)) h (hc.intervalIntegrable 0 t)
  apply sub_eq_zero.mp
  simpa using e.symm

/-- The two integrating factors give uniqueness on every intervening
segment, including segments traversed in the negative time direction. -/
theorem ode_unique (w : ℝ → ℂ) (t : ℝ)
    (h : ∀ r ∈ Set.uIcc 0 t, HasDerivAt w (-conj (w r)) r) :
    w t = tau t (w 0) := by
  have hx : ∀ r ∈ Set.uIcc 0 t,
      HasDerivAt (fun u => Real.exp u * (w u).re) 0 r := by
    intro r hr
    have hd : HasDerivAt (fun u => (w u).re) (-conj (w r)).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h r hr)
    have hprod := (Real.hasDerivAt_exp r).mul hd
    simp only [Complex.neg_re, Complex.conj_re, mul_neg, neg_mul,
      add_neg_cancel, neg_add_cancel, mul_comm, smul_eq_mul] at hprod
    exact hprod
  have hy : ∀ r ∈ Set.uIcc 0 t,
      HasDerivAt (fun u => Real.exp (-u) * (w u).im) 0 r := by
    intro r hr
    have hd : HasDerivAt (fun u => (w u).im) (-conj (w r)).im r :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h r hr)
    have hprod := (exp_minus_derivative r).mul hd
    simp only [Complex.neg_im, Complex.conj_im, neg_neg, mul_neg, neg_mul,
      add_neg_cancel, neg_add_cancel, mul_comm, smul_eq_mul] at hprod
    exact hprod
  have ex : Real.exp t * (w t).re = (w 0).re := by
    simpa only [Real.exp_zero, one_mul] using same_value hx
  have ey : Real.exp (-t) * (w t).im = (w 0).im := by
    simpa only [neg_zero, Real.exp_zero, one_mul] using same_value hy
  apply Complex.ext
  · rw [tau_re, ← ex, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  · rw [tau_im, ← ey, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]

/-- Admissibility requires every point between the initial and final
times to remain in the fiber. -/
def domain (t : ℝ) : Set ℂ :=
  {z | ∀ r ∈ Set.uIcc 0 t, tau r z ∈ disk}

private theorem initial_mem (t : ℝ) : (0 : ℝ) ∈ Set.uIcc 0 t :=
  ⟨inf_le_left, le_sup_left⟩

private theorem final_mem (t : ℝ) : t ∈ Set.uIcc 0 t :=
  ⟨inf_le_right, le_sup_right⟩

private theorem segment_inside {t r u : ℝ}
    (hr : r ∈ Set.uIcc 0 t) (hu : u ∈ Set.uIcc 0 r) : u ∈ Set.uIcc 0 t :=
  ⟨le_trans (le_inf inf_le_left hr.1) hu.1,
    le_trans hu.2 (sup_le le_sup_left hr.2)⟩

private theorem disk_iff (z : ℂ) :
    z ∈ disk ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  have e : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_square]
    ring
  rw [e]
  change ‖z‖ < 1 ↔ ‖z‖ ^ 2 < 1
  constructor
  · intro h
    nlinarith only [h, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h.le)]
  · intro h
    nlinarith only [h, sq_nonneg (‖z‖ - 1)]

private def rate (r : ℝ) : ℝ := Real.exp r ^ 2

private theorem rate_mono : Monotone rate := by
  intro a b hab
  have e := Real.exp_le_exp.mpr hab
  unfold rate
  simp only [pow_two]
  exact mul_le_mul e e (Real.exp_pos a).le (Real.exp_pos b).le

private theorem tau_mem_iff (r : ℝ) (z : ℂ) :
    tau r z ∈ disk ↔ z.re ^ 2 + z.im ^ 2 * rate r ^ 2 < rate r := by
  have cancel : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e : ((Real.exp (-r) * z.re) ^ 2 + (Real.exp r * z.im) ^ 2) * rate r =
      z.re ^ 2 + z.im ^ 2 * rate r ^ 2 := by
    calc
      _ = (Real.exp (-r) * Real.exp r) ^ 2 * z.re ^ 2 +
          z.im ^ 2 * rate r ^ 2 := by
        unfold rate
        ring
      _ = _ := by
        rw [cancel]
        ring
  rw [disk_iff, tau_re, tau_im, ← e]
  have hp : 0 < rate r := pow_pos (Real.exp_pos r) 2
  constructor
  · intro h
    simpa only [one_mul] using mul_lt_mul_of_pos_right h hp
  · intro h
    by_contra hn
    have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hp.le
    rw [one_mul] at hle
    exact (not_le_of_gt h) hle

/-- An upward quadratic that is strictly negative at two endpoints
is strictly negative throughout their interval. -/
private theorem quadratic_between {c b l u h : ℝ} (hb : 0 ≤ b)
    (hl : c + b * l ^ 2 < l) (hh : c + b * h ^ 2 < h)
    (hu : l ≤ u) (hv : u ≤ h) : c + b * u ^ 2 < u := by
  by_cases H : b * (u + l) ≤ 1
  · have m := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr H)
    nlinarith only [hl, m]
  · have H' : 1 ≤ b * (h + u) := by
      have e : 1 < b * (u + l) := lt_of_not_ge H
      exact e.le.trans (mul_le_mul_of_nonneg_left (add_le_add hv hu) hb)
    have m := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr H')
    nlinarith only [hh, m]

/-- Here the entire trajectory stays in the disk exactly when its two
endpoints do. This identifies the full domain of the local transport. -/
theorem domain_eq (t : ℝ) : domain t = disk ∩ (tau t ⁻¹' disk) := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    have h₀ := hz 0 (initial_mem t)
    rw [tau_zero] at h₀
    exact ⟨h₀, hz t (final_mem t)⟩
  · rintro ⟨hz, ht⟩ r hr
    have h₀ : tau 0 z ∈ disk := by
      rw [tau_zero]
      exact hz
    have h₁ : tau t z ∈ disk := ht
    rw [tau_mem_iff] at h₀ h₁ ⊢
    rcases le_total (0 : ℝ) t with e | e
    · rw [Set.uIcc_of_le e] at hr
      exact quadratic_between (sq_nonneg z.im) h₀ h₁
        (rate_mono hr.1) (rate_mono hr.2)
    · rw [Set.uIcc_of_ge e] at hr
      exact quadratic_between (sq_nonneg z.im) h₁ h₀
        (rate_mono hr.1) (rate_mono hr.2)

theorem tau_continuous (t : ℝ) : Continuous (tau t) := by
  have hx : Continuous (fun z : ℂ => Real.exp (-t) * z.re) :=
    continuous_const.mul Complex.reCLM.continuous
  have hy : Continuous (fun z : ℂ => Real.exp t * z.im) :=
    continuous_const.mul Complex.imCLM.continuous
  have co : Continuous (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.continuous
  have hi : Continuous (fun _ : ℂ => I) := continuous_const
  exact (co.comp hx).add (hi.mul (co.comp hy))

theorem domain_open (t : ℝ) : IsOpen (domain t) := by
  rw [domain_eq]
  exact disk_open.inter (disk_open.preimage (tau_continuous t))

theorem zero_mem_domain (t : ℝ) : (0 : ℂ) ∈ domain t := by
  intro r _
  have e : tau r 0 = 0 := by
    apply Complex.ext <;> simp [tau_re, tau_im]
  rw [e]
  exact zero_mem_disk

theorem locally_defined (z : ℂ) (hz : z ∈ disk) :
    {t : ℝ | z ∈ domain t} ∈ 𝓝 (0 : ℝ) := by
  have hc : Continuous (fun t : ℝ => tau t z) :=
    continuous_iff_continuousAt.mpr fun t => (tau_derivative t z).continuousAt
  have h₀ : tau 0 z ∈ disk := by
    rw [tau_zero]
    exact hz
  have hp : (fun t : ℝ => tau t z) ⁻¹' disk ∈ 𝓝 (0 : ℝ) :=
    (disk_open.preimage hc).mem_nhds h₀
  refine Filter.mem_of_superset hp ?_
  intro t ht
  change z ∈ domain t
  rw [domain_eq]
  exact ⟨hz, ht⟩

/-- A lift of the given base path through the initial fiber point.
Only its behavior on the intervening segment enters the definition. -/
def IsLift (t : ℝ) (z : ℂ) (w : ℝ → ℂ) : Prop :=
  w 0 = z ∧ ∀ r ∈ Set.uIcc 0 t,
    (path r, w r) ∈ total ∧ HorizontalAt w r

theorem tau_isLift (t : ℝ) (z : ℂ) (hz : z ∈ domain t) :
    IsLift t z (fun r => tau r z) := by
  refine ⟨tau_zero z, ?_⟩
  intro r hr
  exact ⟨hz r hr, (lift_ode (fun u => tau u z) r).mpr (tau_derivative r z)⟩

theorem lift_values {t : ℝ} {z : ℂ} {w : ℝ → ℂ} (hw : IsLift t z w)
    (r : ℝ) (hr : r ∈ Set.uIcc 0 t) : w r = tau r z := by
  have e := ode_unique w r (fun u hu =>
    (lift_ode w u).mp (hw.2 u (segment_inside hr hu)).2)
  rw [hw.1] at e
  exact e

/-- The graph of parallel transport, including existence and uniqueness
of the endpoint and the exact condition on the initial point. -/
theorem transport_graph (t : ℝ) (z q : ℂ) :
    (∃ w : ℝ → ℂ, IsLift t z w ∧ w t = q) ↔
      z ∈ domain t ∧ q = tau t z := by
  constructor
  · rintro ⟨w, hw, hq⟩
    refine ⟨?_, hq.symm.trans (lift_values hw t (final_mem t))⟩
    intro r hr
    rw [← lift_values hw r hr]
    exact (hw.2 r hr).1
  · rintro ⟨hz, hq⟩
    exact ⟨fun r => tau r z, tau_isLift t z hz, hq.symm⟩

/-- At nonzero time the conjugate-linear part has a nonzero coefficient.
Recovering conjugation from τ and the identity contradicts the project's
complex differentiability obstruction. -/
theorem tau_not_at (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
    ¬ DifferentiableAt ℂ (tau t) z := by
  let a : ℂ := (Real.exp (-t) : ℂ)
  let b : ℂ := (Real.exp t : ℂ)
  have hn : a - b ≠ 0 := by
    intro h
    have he : Real.exp (-t) = Real.exp t := by
      simpa only [a, b, Complex.ofReal_re] using
        congrArg Complex.re (sub_eq_zero.mp h)
    have e : -t = t := le_antisymm (Real.exp_le_exp.mp he.le)
      (Real.exp_le_exp.mp he.symm.le)
    exact ht (by linarith only [e])
  have recover : (fun w : ℂ =>
      (tau t w + tau t w - (a + b) * w) * (a - b)⁻¹) = conj := by
    funext w
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hn).mpr
    apply Complex.ext <;>
      simp only [a, b, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, tau_re, tau_im] <;>
      ring
  intro h
  apply conj_not_differentiableAt z
  rw [← recover]
  exact ((h.add h).sub (differentiableAt_id.const_mul (a + b))).mul_const ((a - b)⁻¹)

theorem tau_not_on (t : ℝ) (ht : t ≠ 0) :
    ¬ DifferentiableOn ℂ (tau t) (domain t) :=
  not_on_of_not_at (domain_open t) (zero_mem_domain t) (tau_not_at t ht 0)

end Disk415

open Disk415

/-- Example 4.15. The potential, Kähler form, horizontal coefficient,
real-time ODE and the local parallel transport are all in the same
product chart. Both failures of holomorphy are asserted on their actual
open domains. -/
theorem example415 :
    (total = Set.prod (Set.univ : Set ℂ) disk ∧
      (∀ p : Point, bundleMap p = p.1) ∧
      Set.SurjOn bundleMap total Set.univ ∧ Differentiable ℂ bundleMap ∧
      (∀ p : Point, fderiv ℂ bundleMap p = ContinuousLinearMap.fst ℂ ℂ ℂ)) ∧
    (ContDiff ℝ ∞ phi ∧
      (∀ p : Point, (phi p : ℂ) = ((‖p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 : ℝ) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * (conj p.1 * p.2 ^ 2 + p.1 * (conj p.2) ^ 2)) ∧
      omega = productLeviForm phi J.toLinearMap (fun _ : ℂ => J) ∧
      KahlerOn total omega ∧
      (∀ p a b : Point, omega p a b = -2 * (herm p a b).im) ∧
      (∀ p : Point, herm p (1,0) (1,0) = 2 ∧
        herm p (1,0) (0,1) = conj p.2 ∧
        herm p (0,1) (1,0) = p.2 ∧ herm p (0,1) (0,1) = 1)) ∧
    (ContDiff ℝ ∞ Gamma ∧
      (∀ p : Point, Gamma p = -conj p.2) ∧
      (∀ (p : Point) (u : ℂ) (a : Point),
        (fderiv ℂ bundleMap p a = u ∧ Horizontal p a) ↔
          a = (u, Gamma p * u)) ∧
      (∀ s z : ℂ, ¬ DifferentiableAt ℂ (fun w => Gamma (s,w)) z) ∧
      (∀ s : ℂ, ¬ DifferentiableOn ℂ (fun w => Gamma (s,w)) disk)) ∧
    ((∀ t : ℝ, path t = (t : ℂ) ∧ HasDerivAt path 1 t) ∧
      (∀ (w : ℝ → ℂ) (t : ℝ),
        HorizontalAt w t ↔ HasDerivAt w (-conj (w t)) t) ∧
      (∀ z : ℂ, tau 0 z = z) ∧
      (∀ (t : ℝ) (z : ℂ),
        HasDerivAt (fun r => tau r z) (-conj (tau t z)) t) ∧
      (∀ (w : ℝ → ℂ) (t : ℝ),
        (∀ r ∈ Set.uIcc 0 t, HasDerivAt w (-conj (w r)) r) →
        w t = tau t (w 0)) ∧
      (∀ t x y : ℝ, tau t ((x : ℂ) + I * (y : ℂ)) =
        ((Real.exp (-t) * x : ℝ) : ℂ) + I * ((Real.exp t * y : ℝ) : ℂ))) ∧
    ((∀ t : ℝ, domain t = disk ∩ (tau t ⁻¹' disk) ∧
        IsOpen (domain t) ∧ (0 : ℂ) ∈ domain t) ∧
      (∀ z ∈ disk, {t : ℝ | z ∈ domain t} ∈ 𝓝 (0 : ℝ)) ∧
      (∀ (t : ℝ) (z : ℂ), z ∈ domain t → IsLift t z (fun r => tau r z)) ∧
      (∀ (t : ℝ) (z q : ℂ),
        (∃ w : ℝ → ℂ, IsLift t z w ∧ w t = q) ↔
          z ∈ domain t ∧ q = tau t z) ∧
      (∀ t : ℝ, t ≠ 0 →
        (∀ z : ℂ, ¬ DifferentiableAt ℂ (tau t) z) ∧
          ¬ DifferentiableOn ℂ (tau t) (domain t))) := by
  exact ⟨⟨total_eq, fun _ => rfl, bundle_surjective,
      fun p => (bundle_derivative p).differentiableAt,
      fun p => (bundle_derivative p).fderiv⟩,
    ⟨phi_smooth ∞, phi_formula, rfl, kahler, omega_herm, gram⟩,
    ⟨Gamma_smooth, Gamma_eq, horizontal_lift, Gamma_not_at, Gamma_not_on⟩,
    ⟨fun t => ⟨rfl, path_derivative t⟩, lift_ode, tau_zero, tau_derivative,
      ode_unique, tau_formula⟩,
    ⟨fun t => ⟨domain_eq t, domain_open t, zero_mem_domain t⟩,
      locally_defined, tau_isLift, transport_graph,
      fun t ht => ⟨tau_not_at t ht, tau_not_on t ht⟩⟩⟩

end NzLean.RelativelyKahlerFibrations

end
