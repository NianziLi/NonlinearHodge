import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicAdjointSwap
import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
import Mathlib.Tactic.NormNum

/-!
ArXiv:2602.13838v3, §6, proof of Proposition 6.25 near line 2761.

We work on the fixed curve in the holomorphic adjoint frames of the
Higgs bundle. The normalization a = Φ/(2i) is the one used for the two
differential equations in HarmonicAdjointSwap. Vertical classes are
smooth cocycles modulo the pointwise infinitesimal gauge derivative.

The Green identity below uses the global canonical one-form obtained
by pairing a smooth gauge parameter with the second coefficient of a
cocycle. The compact-curve Stokes calculation proves uniqueness.
The fiber A structure is characterized by multiplication by i in the
real derivative of the flat connection comparison.
-/

noncomputable section

open Complex
open scoped ContDiff ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}

abbrev Fields (ι : Type*) (L : Type*) := (ι → ℂ → L) × (ι → ℂ → L)

/-- The invariant Lie-algebra form of the compact reduction, in adjoint
frames. Its transition law expresses G-invariance and its positivity
uses the compact-adjoint convention of the paper. -/
structure CompactPairing (R : RealFormAtlas J) where
  form : L →ₗ[ℂ] L →ₗ[ℂ] ℂ
  invariant : ∀ a s t : L, form ⁅a,s⁆ t = -form s ⁅a,t⁆
  transition : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ s t : L, form (J.g i k x s) (J.g i k x t) = form s t
  positive : ∀ i z, z ∈ (j.e i).target → ∀ u : L, u ≠ 0 →
    0 < (form u (R.adj i z u)).re

/-- Smooth infinitesimal complex gauge parameters. -/
abbrev GaugeSection (R : RealFormAtlas J) :=
  {s : ι → ℂ → L //
    (∀ i z, z ∉ (j.e i).target → s i z = 0) ∧
    (∀ i z, z ∈ (j.e i).target →
      ContDiffAt ℝ ∞ (fun w => R.frame (s i w)) z) ∧
    ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      s i (j.e i x) = J.g i k x (s k (j.e k x))}

/-- The kernel of the degree-one fixed-curve Higgs differential. -/
abbrev Cocycle (R : RealFormAtlas J) (Φ : HiggsField J) :=
  {v : Fields ι L // R.Form (starRingEnd ℂ) v.1 ∧ R.Form id v.2 ∧
    ∀ i z, z ∈ (j.e i).target → doubleOne R Φ v.1 v.2 i z = 0}

abbrev HarmonicPair (R : RealFormAtlas J) (Φ : HiggsField J) :=
  {v : Fields ι L // VerticalHarmonic R Φ v.1 v.2}

variable {R : RealFormAtlas J} {Φ : HiggsField J}

def asCocycle (v : HarmonicPair R Φ) : Cocycle R Φ :=
  ⟨v.val, v.property.1, v.property.2.1, fun i z hz => (v.property.2.2 i z hz).1⟩

/-- The pair-level signed adjoint interchange and preservation of both
harmonic equations furnished by HarmonicAdjointSwap. -/
def rotate (v : HarmonicPair R Φ) : HarmonicPair R Φ :=
  ⟨(fun i z => I • R.adj i z (v.val.2 i z),
    fun i z => (-I) • R.adj i z (v.val.1 i z)),
    verticalHarmonicSignedAdjoint R Φ v.val.1 v.val.2 v.property⟩

lemma harmonic_ext (u v : HarmonicPair R Φ)
    (h : ∀ i z, z ∈ (j.e i).target →
      u.val.1 i z = v.val.1 i z ∧ u.val.2 i z = v.val.2 i z) : u = v := by
  have he (i : ι) (z : ℂ) :
      u.val.1 i z = v.val.1 i z ∧ u.val.2 i z = v.val.2 i z := by
    by_cases hz : z ∈ (j.e i).target
    · exact h i z hz
    · exact ⟨(u.property.1.1 i z hz).trans (v.property.1.1 i z hz).symm,
        (u.property.2.1.1 i z hz).trans (v.property.2.1.1 i z hz).symm⟩
  apply Subtype.ext
  exact Prod.ext (funext fun i => funext fun z => (he i z).1)
    (funext fun i => funext fun z => (he i z).2)

lemma frame_adj (R : RealFormAtlas J) (i : ι) (z : ℂ) (u : L) :
    R.frame (R.adj i z u) = -R.rho i z (R.frame u) := by
  change R.frame (-(R.frame.symm (R.rho i z (R.frame u)))) = _
  rw [map_neg, LinearEquiv.apply_symm_apply]

lemma adj_add (R : RealFormAtlas J) (i : ι) (z : ℂ) (u v : L) :
    R.adj i z (u + v) = R.adj i z u + R.adj i z v := by
  apply R.frame.injective
  simp only [frame_adj, map_add]
  abel

lemma adj_sub (R : RealFormAtlas J) (i : ι) (z : ℂ) (u v : L) :
    R.adj i z (u - v) = R.adj i z u - R.adj i z v := by
  apply R.frame.injective
  simp only [frame_adj, map_sub]
  abel

lemma adj_zero (R : RealFormAtlas J) (i : ι) (z : ℂ) : R.adj i z 0 = 0 := by
  apply R.frame.injective
  simp only [frame_adj, map_zero, neg_zero]

lemma adj_scalar (R : RealFormAtlas J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (c : ℂ) (u : L) :
    R.adj i z (c • u) = conj c • R.adj i z u := by
  apply R.frame.injective
  simp only [frame_adj, map_smul, R.anti i z hz, smul_neg]

lemma adj_involution (R : RealFormAtlas J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u : L) : R.adj i z (R.adj i z u) = u := by
  apply R.frame.injective
  simp only [frame_adj, map_neg, R.square i z hz, neg_neg]

lemma adj_I_adj (R : RealFormAtlas J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u : L) :
    R.adj i z (I • R.adj i z u) = (-I) • u := by
  rw [adj_scalar R i z hz, conj_I, adj_involution R i z hz]

lemma adj_negI_adj (R : RealFormAtlas J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u : L) :
    R.adj i z ((-I) • R.adj i z u) = I • u := by
  rw [adj_scalar R i z hz, map_neg, conj_I, neg_neg, adj_involution R i z hz]

lemma frame_covBar (R : RealFormAtlas J) (u : ℂ → L) (z : ℂ) :
    R.frame (R.covBar u z) = dbar (fun w => R.frame (u w)) z := by
  unfold RealFormAtlas.covBar
  rw [LinearEquiv.apply_symm_apply] <;> rfl

lemma covBar_sub (R : RealFormAtlas J) (u v : ℂ → L) (z : ℂ)
    (hu : ContDiffAt ℝ ∞ (fun w => R.frame (u w)) z)
    (hv : ContDiffAt ℝ ∞ (fun w => R.frame (v w)) z) :
    R.covBar (fun w => u w - v w) z = R.covBar u z - R.covBar v z := by
  apply R.frame.injective
  simp only [map_sub, frame_covBar]
  exact dbar_sub (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))

lemma covBar_zero (R : RealFormAtlas J) (z : ℂ) :
    R.covBar (fun _ => 0) z = 0 := by
  apply R.frame.injective
  rw [frame_covBar]
  simp [dbar]

lemma form_sub {t : ℂ → ℂ} {u v : ι → ℂ → L}
    (hu : R.Form t u) (hv : R.Form t v) :
    R.Form t (fun i z => u i z - v i z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z hz
    simp only [hu.1 i z hz, hv.1 i z hz, sub_zero]
  · intro i z hz
    simp only [map_sub]
    exact (hu.2.1 i z hz).sub (hv.2.1 i z hz)
  · intro i k x hi hk
    simp only [hu.2.2 i k x hi hk, hv.2.2 i k x hi hk, map_sub, smul_sub]

def cocycleDifference (u v : Cocycle R Φ) : Cocycle R Φ := by
  refine ⟨(fun i z => u.val.1 i z - v.val.1 i z,
    fun i z => u.val.2 i z - v.val.2 i z),
    form_sub u.property.1 v.property.1,
    form_sub u.property.2.1 v.property.2.1, ?_⟩
  intro i z hz
  have hu := u.property.2.2 i z hz
  have hv := v.property.2.2 i z hz
  unfold doubleOne at hu hv
  change ⁅(scaledHiggs Φ).a i z, u.val.1 i z - v.val.1 i z⁆ -
    R.covBar (fun w => u.val.2 i w - v.val.2 i w) z = 0
  rw [lie_sub, covBar_sub R _ _ z (u.property.2.1.2.1 i z hz)
    (v.property.2.1.2.1 i z hz), sub_eq_zero.mp hu, sub_eq_zero.mp hv, sub_self]

def zeroGauge (R : RealFormAtlas J) : GaugeSection R := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro i z hz
    rfl
  · intro i z hz
    simp only [map_zero]
    apply contDiffAt_const
  · intro i k x hi hk
    rw [map_zero]

def gaugeDifference (s t : GaugeSection R) : GaugeSection R := by
  refine ⟨fun i z => s.val i z - t.val i z, ?_, ?_, ?_⟩
  · intro i z hz
    simp only [s.property.1 i z hz, t.property.1 i z hz, sub_zero]
  · intro i z hz
    simp only [map_sub]
    exact (s.property.2.1 i z hz).sub (t.property.2.1 i z hz)
  · intro i k x hi hk
    simp only [s.property.2.2 i k x hi hk, t.property.2.2 i k x hi hk, map_sub]

/-- Equality modulo D₀s = (∂̄s,[a,s]), imposed on the smooth
coefficients themselves in every chart of the fixed curve. -/
def GaugeStep (u v : Cocycle R Φ) : Prop :=
  ∃ s : GaugeSection R, ∀ i z, z ∈ (j.e i).target →
    u.val.1 i z - v.val.1 i z = R.covBar (s.val i) z ∧
    u.val.2 i z - v.val.2 i z = ⁅(scaledHiggs Φ).a i z, s.val i z⁆

lemma gauge_refl (u : Cocycle R Φ) : GaugeStep u u := by
  refine ⟨zeroGauge R, ?_⟩
  intro i z hz
  simp [zeroGauge, covBar_zero]

lemma gauge_common {u v w : Cocycle R Φ}
    (h : GaugeStep u v) (h' : GaugeStep u w) : GaugeStep v w := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  refine ⟨gaugeDifference t s, ?_⟩
  intro i z hz
  constructor
  · change v.val.1 i z - w.val.1 i z =
      R.covBar (fun q => t.val i q - s.val i q) z
    rw [covBar_sub R _ _ z (t.property.2.1 i z hz) (s.property.2.1 i z hz),
      ← (ht i z hz).1, ← (hs i z hz).1]
    abel
  · change v.val.2 i z - w.val.2 i z =
      ⁅(scaledHiggs Φ).a i z, t.val i z - s.val i z⁆
    rw [lie_sub, ← (ht i z hz).2, ← (hs i z hz).2]
    abel

def gaugeSetoid (R : RealFormAtlas J) (Φ : HiggsField J) : Setoid (Cocycle R Φ) where
  r := GaugeStep
  iseqv := by
    constructor
    · intro u
      exact gauge_refl u
    · intro u v h
      exact gauge_common h (gauge_refl u)
    · intro u v w h h'
      exact gauge_common (gauge_common h (gauge_refl u)) h'

abbrev VerticalClass (R : RealFormAtlas J) (Φ : HiggsField J) :=
  Quotient (gaugeSetoid R Φ)

def project (v : HarmonicPair R Φ) : VerticalClass R Φ :=
  Quotient.mk (gaugeSetoid R Φ) (asCocycle v)

/-- Express the invariant bilinear form in the finite-dimensional
coordinates used for differentiating the adjoint fields. -/
def coordinatePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (F : L ≃ₗ[ℂ] E) (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) :
    E →L[ℂ] E →L[ℂ] ℂ := by
  let Q : E →ₗ[ℂ] (E →L[ℂ] ℂ) :=
    { toFun := fun x =>
        ⟨(B (F.symm x)).comp F.symm.toLinearMap,
          ((B (F.symm x)).comp F.symm.toLinearMap).continuous_of_finiteDimensional⟩
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro t
        change B (F.symm (x + y)) (F.symm t) =
          B (F.symm x) (F.symm t) + B (F.symm y) (F.symm t)
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro t
        change B (F.symm (c • x)) (F.symm t) = c • B (F.symm x) (F.symm t)
        simp only [map_smul, LinearMap.smul_apply] }
  exact ⟨Q, Q.continuous_of_finiteDimensional⟩

lemma coordinatePair_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (F : L ≃ₗ[ℂ] E) (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (u v : L) :
    coordinatePair F B (F u) (F v) = B u v := by
  change B (F.symm (F u)) (F.symm (F v)) = B u v
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

lemma pairing_rule (k : CompactPairing R) (s t : ℂ → L) (z : ℂ)
    (hs : ContDiffAt ℝ ∞ (fun w => R.frame (s w)) z)
    (ht : ContDiffAt ℝ ∞ (fun w => R.frame (t w)) z) :
    ContDiffAt ℝ 1 (fun w => k.form (s w) (t w)) z ∧
    dbar (fun w => k.form (s w) (t w)) z =
      k.form (R.covBar s z) (t z) + k.form (s z) (R.covBar t z) := by
  have hs1 : ContDiffAt ℝ 1 (fun w => R.frame (s w)) z := hs.of_le (by simp)
  have ht1 : ContDiffAt ℝ 1 (fun w => R.frame (t w)) z := ht.of_le (by simp)
  have hc := smooth_pair (coordinatePair R.frame k.form) hs1 ht1
  have hd := dbar_pair (coordinatePair R.frame k.form)
    (hs1.differentiableAt (by simp)) (ht1.differentiableAt (by simp))
  rw [← frame_covBar R s z, ← frame_covBar R t z] at hd
  constructor
  · simpa only [coordinatePair_apply] using hc
  · simpa only [coordinatePair_apply] using hd

/-- The global canonical one-form iκ(s,t₂) dz. -/
def greenForm (k : CompactPairing R) (s : GaugeSection R) (t : Cocycle R Φ) :
    ScalarOneForm j where
  coeff i z := I * k.form (s.val i z) (t.val.2 i z)
  off := by
    intro i z hz
    rw [s.property.1 i z hz, map_zero, LinearMap.zero_apply, mul_zero]
  smooth := by
    intro i z hz
    have h := (pairing_rule k (s.val i) (t.val.2 i) z
      (s.property.2.1 i z hz) (t.property.2.1.2.1 i z hz)).1
    exact contDiffAt_const.mul h
  glue := by
    intro i l x hi hl
    have he : t.val.2 i (j.e i x) =
        j.jac i l x • J.g i l x (t.val.2 l (j.e l x)) :=
      t.property.2.1.2.2 i l x hi hl
    rw [s.property.2.2 i l x hi hl, he, map_smul, smul_eq_mul,
      k.transition i l x hi hl]
    ring

/-- The coefficient Green identity follows from the product rule,
the degree-one cocycle equation and invariance of κ. -/
lemma green_identity (k : CompactPairing R) (s : GaugeSection R)
    (t : Cocycle R Φ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (greenForm k s t).divergence i z =
      (I * (k.form (R.covBar (s.val i) z) (t.val.2 i z) -
        k.form ⁅(scaledHiggs Φ).a i z, s.val i z⁆ (t.val.1 i z))).re := by
  have h := pairing_rule k (s.val i) (t.val.2 i) z
    (s.property.2.1 i z hz) (t.property.2.1.2.1 i z hz)
  have ht := t.property.2.2 i z hz
  unfold doubleOne at ht
  have hi : DifferentiableAt ℂ (fun _ : ℂ => I) z := by
    apply differentiableAt_const
  change (dbar (fun w => I * k.form (s.val i w) (t.val.2 i w)) z).re = _
  rw [dbar_mul (hi.restrictScalars ℝ) (h.1.differentiableAt (by simp)),
    dbar_hol hi, zero_mul, zero_add, h.2, ← sub_eq_zero.mp ht,
    k.invariant, sub_neg_eq_add]

def rotatedDifference (u v : HarmonicPair R Φ) : Cocycle R Φ :=
  cocycleDifference (asCocycle (rotate u)) (asCocycle (rotate v))

def CompactPairing.square (k : CompactPairing R) (i : ι) (z : ℂ) (a : L) : ℝ :=
  (k.form a (R.adj i z a)).re

lemma square_properties (k : CompactPairing R) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (a : L) :
    0 ≤ k.square i z a ∧ (k.square i z a = 0 → a = 0) := by
  by_cases ha : a = 0
  · subst a
    simp [CompactPairing.square]
  · have hp := k.positive i z hz a ha
    exact ⟨hp.le, fun he => (hp.ne' he).elim⟩

/-- When the difference is D₀s, the Green density for the rotated
difference is precisely the squared Hermitian norm of the difference. -/
lemma energy_identity (k : CompactPairing R) (s : GaugeSection R)
    (u v : HarmonicPair R Φ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hb : u.val.1 i z - v.val.1 i z = R.covBar (s.val i) z)
    (hp : u.val.2 i z - v.val.2 i z = ⁅(scaledHiggs Φ).a i z, s.val i z⁆) :
    (greenForm k s (rotatedDifference u v)).divergence i z =
      k.square i z (u.val.1 i z - v.val.1 i z) +
      k.square i z (u.val.2 i z - v.val.2 i z) := by
  have h1 : (rotatedDifference u v).val.1 i z =
      I • R.adj i z (u.val.2 i z - v.val.2 i z) := by
    change I • R.adj i z (u.val.2 i z) - I • R.adj i z (v.val.2 i z) = _
    rw [adj_sub, smul_sub]
  have h2 : (rotatedDifference u v).val.2 i z =
      (-I) • R.adj i z (u.val.1 i z - v.val.1 i z) := by
    change (-I) • R.adj i z (u.val.1 i z) - (-I) • R.adj i z (v.val.1 i z) = _
    rw [adj_sub, smul_sub]
  have he (a b : ℂ) : I * ((-I) * a - I * b) = a + b := by
    calc
      _ = -(I * I) * (a + b) := by ring
      _ = _ := by rw [I_mul_I, neg_neg, one_mul]
  rw [green_identity k s _ i z hz, ← hb, ← hp]
  simp only [h1, h2, map_smul, smul_eq_mul, he, Complex.add_re, CompactPairing.square]

/-- A smooth gauge difference of harmonic pairs vanishes. The exact
Green density is nonnegative, so the compact-curve Stokes theorem forces
both of its squared norm contributions to vanish. -/
theorem uniquePair [T2Space X] [CompactSpace X] (k : CompactPairing R)
    {u v : HarmonicPair R Φ} (h : project u = project v) : u = v := by
  have hstep : GaugeStep (asCocycle u) (asCocycle v) := by
    unfold project at h
    exact Quotient.exact h
  obtain ⟨s, hs⟩ := hstep
  let η := greenForm k s (rotatedDifference u v)
  have hn (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      0 ≤ η.divergence i z ∧ (η.divergence i z = 0 →
        u.val.1 i z = v.val.1 i z ∧ u.val.2 i z = v.val.2 i z) := by
    have he : η.divergence i z =
        k.square i z (u.val.1 i z - v.val.1 i z) +
        k.square i z (u.val.2 i z - v.val.2 i z) :=
      energy_identity k s u v i z hz (hs i z hz).1 (hs i z hz).2
    rw [he]
    obtain ⟨h1, e1⟩ := square_properties k i z hz (u.val.1 i z - v.val.1 i z)
    obtain ⟨h2, e2⟩ := square_properties k i z hz (u.val.2 i z - v.val.2 i z)
    refine ⟨add_nonneg h1 h2, ?_⟩
    intro h0
    exact ⟨sub_eq_zero.mp (e1 (le_antisymm ((le_add_of_nonneg_right h2).trans h0.le) h1)),
      sub_eq_zero.mp (e2 (le_antisymm ((le_add_of_nonneg_left h1).trans h0.le) h2))⟩
  apply harmonic_ext u v
  intro i z hz
  exact (hn i z hz).2 (η.divergence_eq_zero (fun l w hw => (hn l w hw).1) i z hz)

/-- Exactly the vertical classes admitting a harmonic representative. -/
abbrev HarmonicDomain (R : RealFormAtlas J) (Φ : HiggsField J) :=
  {w : VerticalClass R Φ // ∃ v : HarmonicPair R Φ, project v = w}

def ofPair (v : HarmonicPair R Φ) : HarmonicDomain R Φ :=
  ⟨project v, v, rfl⟩

/-- The real affine variation of the connection coefficients with the
background Chern connection suppressed. For a = Φ/(2i), the self-adjoint
part is a+a*. The unitary variation with (0,1) coefficient b has (1,0)
coefficient -b*. These conventions fix the comparison sign. -/
def comparisonPath (v : HarmonicPair R Φ) (i : ι) (z : ℂ) (t : ℝ) :=
  (R.frame ((t : ℂ) • v.val.1 i z +
    R.adj i z ((scaledHiggs Φ).a i z + (t : ℂ) • v.val.2 i z)),
   R.frame ((scaledHiggs Φ).a i z + (t : ℂ) • v.val.2 i z -
    R.adj i z ((t : ℂ) • v.val.1 i z)))

def comparisonDerivative (v : HarmonicPair R Φ) (i : ι) (z : ℂ) :=
  deriv (comparisonPath v i z) 0

lemma comparison_derivative (v : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    comparisonDerivative v i z =
      (R.frame (v.val.1 i z + R.adj i z (v.val.2 i z)),
       R.frame (v.val.2 i z - R.adj i z (v.val.1 i z))) := by
  let a := (scaledHiggs Φ).a i z
  let c := (R.frame (R.adj i z a), R.frame a)
  let d := (R.frame (v.val.1 i z + R.adj i z (v.val.2 i z)),
    R.frame (v.val.2 i z - R.adj i z (v.val.1 i z)))
  have he : comparisonPath v i z = fun t : ℝ => c + t • d := by
    funext t
    have hs (w : L) : R.frame ((t : ℂ) • w) = t • R.frame w :=
      (R.frame.map_smul (t : ℂ) w).trans (IsScalarTower.algebraMap_smul ℂ t _)
    have ha (w : L) : R.adj i z ((t : ℂ) • w) = (t : ℂ) • R.adj i z w := by
      rw [adj_scalar R i z hz, Complex.conj_ofReal]
    apply Prod.ext
    · change R.frame ((t : ℂ) • v.val.1 i z +
          R.adj i z (a + (t : ℂ) • v.val.2 i z)) =
        R.frame (R.adj i z a) + t • R.frame (v.val.1 i z + R.adj i z (v.val.2 i z))
      simp only [adj_add, ha, map_add, hs, smul_add]
      abel
    · change R.frame (a + (t : ℂ) • v.val.2 i z -
          R.adj i z ((t : ℂ) • v.val.1 i z)) =
        R.frame a + t • R.frame (v.val.2 i z - R.adj i z (v.val.1 i z))
      simp only [ha, map_sub, map_add, hs, smul_sub]
      abel
  have hd : HasDerivAt (comparisonPath v i z) d 0 := by
    rw [he]
    have ht : HasDerivAt (fun t : ℝ => t) 1 (0 : ℝ) := hasDerivAt_id _
    simpa only [one_smul] using (ht.smul_const d).const_add c
  exact hd.deriv

/-- In the normalized fixed-fiber coordinates the positive signed
interchange carries the actual comparison derivative to i times itself. -/
lemma comparison_rotate (v : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    comparisonDerivative (rotate v) i z = I • comparisonDerivative v i z := by
  rw [comparison_derivative (rotate v) i z hz, comparison_derivative v i z hz]
  apply Prod.ext
  · change R.frame (I • R.adj i z (v.val.2 i z) +
        R.adj i z ((-I) • R.adj i z (v.val.1 i z))) =
      I • R.frame (v.val.1 i z + R.adj i z (v.val.2 i z))
    rw [adj_negI_adj R i z hz, ← R.frame.map_smul, smul_add, add_comm]
  · change R.frame ((-I) • R.adj i z (v.val.1 i z) -
        R.adj i z (I • R.adj i z (v.val.2 i z))) =
      I • R.frame (v.val.2 i z - R.adj i z (v.val.1 i z))
    rw [adj_I_adj R i z hz, ← R.frame.map_smul]
    apply congrArg R.frame
    simp only [neg_smul, smul_sub]
    abel

lemma comparison_injective (u v : HarmonicPair R Φ)
    (h : ∀ i z, z ∈ (j.e i).target →
      comparisonDerivative u i z = comparisonDerivative v i z) : u = v := by
  apply harmonic_ext u v
  intro i z hz
  have he := h i z hz
  rw [comparison_derivative u i z hz, comparison_derivative v i z hz] at he
  have h1 : u.val.1 i z + R.adj i z (u.val.2 i z) =
      v.val.1 i z + R.adj i z (v.val.2 i z) :=
    R.frame.injective (congrArg Prod.fst he)
  have h2 : u.val.2 i z - R.adj i z (u.val.1 i z) =
      v.val.2 i z - R.adj i z (v.val.1 i z) :=
    R.frame.injective (congrArg Prod.snd he)
  have hc := congrArg (R.adj i z) h2
  simp only [adj_sub, adj_involution R i z hz] at hc
  have ht : (2 : ℂ) • u.val.1 i z = (2 : ℂ) • v.val.1 i z := by
    rw [two_smul, two_smul]
    calc
      _ = (u.val.1 i z + R.adj i z (u.val.2 i z)) -
          (R.adj i z (u.val.2 i z) - u.val.1 i z) := by abel
      _ = _ := by
        rw [h1, hc]
        abel
  have hb : u.val.1 i z = v.val.1 i z := by
    have hn : (2 : ℂ) ≠ 0 := by norm_num
    have hd := congrArg (fun a : L => (2 : ℂ)⁻¹ • a) ht
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hd
  simp only [hb, sub_eq_add_neg] at h2
  exact ⟨hb, add_right_cancel h2⟩

/-- The defining comparison property of the fiber Betti complex
structure on harmonic vertical classes. -/
def IsAImage (w y : HarmonicDomain R Φ) : Prop :=
  ∃ u v : HarmonicPair R Φ, project u = w.val ∧ project v = y.val ∧
    ∀ i z, z ∈ (j.e i).target →
      comparisonDerivative v i z = I • comparisonDerivative u i z

lemma exists_AImage (w : HarmonicDomain R Φ) : ∃ y, IsAImage w y := by
  obtain ⟨u, hu⟩ := w.property
  exact ⟨ofPair (rotate u), u, rotate u, hu, rfl, comparison_rotate u⟩

lemma unique_AImage [T2Space X] [CompactSpace X] (k : CompactPairing R)
    {w y y' : HarmonicDomain R Φ} (h : IsAImage w y) (h' : IsAImage w y') :
    y = y' := by
  obtain ⟨u, v, hu, hv, hc⟩ := h
  obtain ⟨u', v', hu', hv', hc'⟩ := h'
  have eu : u = u' := uniquePair k (hu.trans hu'.symm)
  have ev : v = v' := by
    apply comparison_injective v v'
    intro i z hz
    rw [hc i z hz, hc' i z hz, eu]
  apply Subtype.ext
  exact hv.symm.trans ((congrArg project ev).trans hv')

/-- Pullback of multiplication by i in the connection comparison.
The preceding uniqueness theorem makes the choice independent of all
harmonic representatives. -/
def JA (w : HarmonicDomain R Φ) : HarmonicDomain R Φ :=
  Classical.choose (exists_AImage w)

lemma JA_spec (w : HarmonicDomain R Φ) : IsAImage w (JA w) :=
  Classical.choose_spec (exists_AImage w)

lemma class_of_rotation [T2Space X] [CompactSpace X] (k : CompactPairing R)
    (w : HarmonicDomain R Φ) (u : HarmonicPair R Φ) (hu : project u = w.val) :
    project (rotate u) = (JA w).val := by
  have h : IsAImage w (ofPair (rotate u)) :=
    ⟨u, rotate u, hu, rfl, comparison_rotate u⟩
  exact congrArg Subtype.val (unique_AImage k h (JA_spec w))

lemma rotate_twice (u : HarmonicPair R Φ) : (rotate (rotate u)).val = -u.val := by
  have he (i : ι) (z : ℂ) :
      (rotate (rotate u)).val.1 i z = -(u.val.1 i z) ∧
      (rotate (rotate u)).val.2 i z = -(u.val.2 i z) := by
    change I • R.adj i z ((-I) • R.adj i z (u.val.1 i z)) = -(u.val.1 i z) ∧
      (-I) • R.adj i z (I • R.adj i z (u.val.2 i z)) = -(u.val.2 i z)
    by_cases hz : z ∈ (j.e i).target
    · constructor
      · rw [adj_negI_adj R i z hz, smul_smul, I_mul_I, neg_one_smul]
      · rw [adj_I_adj R i z hz, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]
    · simp [u.property.1.1 i z hz, u.property.2.1.1 i z hz, adj_zero]
  exact Prod.ext (funext fun i => funext fun z => (he i z).1)
    (funext fun i => funext fun z => (he i z).2)

lemma JA_square [T2Space X] [CompactSpace X] (k : CompactPairing R)
    (w : HarmonicDomain R Φ) (u : HarmonicPair R Φ) (hu : project u = w.val) :
    (JA (JA w)).val = project (rotate (rotate u)) ∧
    (rotate (rotate u)).val = -u.val := by
  exact ⟨(class_of_rotation k (JA w) (rotate u) (class_of_rotation k w u hu)).symm,
    rotate_twice u⟩

/-- The fixed-fiber passage in Proposition 6.25. For the compact
adjoint data of a stable Higgs bundle, every harmonic representative
(b,p) of w gives the same vertical class [(ip*,-ib*)], equal to J_A w.
The proof also identifies the harmonic representatives themselves.
Stability is unnecessary once the compact reduction is fixed. -/
theorem harmonicFiberRotation [T2Space X] [CompactSpace X]
    (R : RealFormAtlas J) (Φ : HiggsField J) (k : CompactPairing R)
    (w : HarmonicDomain R Φ) (b p : ι → ℂ → L)
    (h : VerticalHarmonic R Φ b p)
    (hw : project (R := R) (Φ := Φ) ⟨(b,p), h⟩ = w.val) :
    VerticalHarmonic R Φ
      (fun i z => I • R.adj i z (p i z))
      (fun i z => (-I) • R.adj i z (b i z)) ∧
    project (R := R) (Φ := Φ)
      ⟨(fun i z => I • R.adj i z (p i z),
        fun i z => (-I) • R.adj i z (b i z)),
        verticalHarmonicSignedAdjoint R Φ b p h⟩ = (JA w).val ∧
    ∀ (b' p' : ι → ℂ → L) (h' : VerticalHarmonic R Φ b' p'),
      project (R := R) (Φ := Φ) ⟨(b',p'), h'⟩ = w.val →
      b = b' ∧ p = p' ∧
      project (rotate (R := R) (Φ := Φ) ⟨(b,p), h⟩) =
        project (rotate (R := R) (Φ := Φ) ⟨(b',p'), h'⟩) := by
  let u : HarmonicPair R Φ := ⟨(b,p), h⟩
  refine ⟨verticalHarmonicSignedAdjoint R Φ b p h, ?_, ?_⟩
  · exact class_of_rotation k w u hw
  · intro b' p' h' hw'
    let v : HarmonicPair R Φ := ⟨(b',p'), h'⟩
    have he : u = v := uniquePair k (u := u) (v := v) (hw.trans hw'.symm)
    exact ⟨congrArg (fun q : HarmonicPair R Φ => q.val.1) he,
      congrArg (fun q : HarmonicPair R Φ => q.val.2) he,
      congrArg (fun q : HarmonicPair R Φ => project (rotate q)) he⟩

end ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses

end
