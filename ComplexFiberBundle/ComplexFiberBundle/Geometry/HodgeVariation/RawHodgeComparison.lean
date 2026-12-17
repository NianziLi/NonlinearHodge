import ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses

/-!
# Comparison of raw and normalized vertical coordinates

The fields β, ψ are the unscaled semiharmonic coordinates at zero Beltrami
variation.  In the affine comparison of connection coefficients the inputs
are β/(2i), ψ/(2i).  Rescaling intertwines the two signed adjoint interchanges
with a minus sign.  Compact conjugation then restores the positive sign.
All differential identities below concern the actual real path derivative
of the fixed-curve comparison, in the order (0,1), (1,0).
-/

noncomputable section

open Complex
open scoped ContDiff ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  {R : RealFormAtlas J} {Φ : HiggsField J}

lemma smul_form {t : ℂ → ℂ} {u : ι → ℂ → L}
    (c : ℂ) (h : R.Form t u) : R.Form t (fun i z => c • u i z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z hz
    simp only [h.1 i z hz, smul_zero]
  · intro i z hz
    simp only [map_smul]
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    exact hc.smul (h.2.1 i z hz)
  · intro i k x hi hk
    dsimp only
    rw [h.2.2 i k x hi hk, map_smul, smul_comm]

lemma covBar_smul {t : ℂ → ℂ} {u : ι → ℂ → L}
    (c : ℂ) (h : R.Form t u) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    R.covBar (fun w => c • u i w) z = c • R.covBar (u i) z := by
  let f := fun w => R.frame (u i w)
  have hd : DifferentiableAt ℝ f z := (h.2.1 i z hz).differentiableAt (by simp)
  have hs : HasFDerivAt (fun w => c • f w) (c • fderiv ℝ f z) z :=
    hd.hasFDerivAt.const_smul c
  unfold RealFormAtlas.covBar barCoord
  dsimp [f] at hs
  simp only [map_smul R.frame, hs.fderiv, smul_apply]
  rw [smul_comm I c, ← smul_add, smul_comm ((2 : ℂ)⁻¹) c, map_smul]

lemma covZ_smul {t : ℂ → ℂ} {u : ι → ℂ → L}
    (c : ℂ) (h : R.Form t u) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    R.covZ i (fun w => c • u i w) z = c • R.covZ i (u i) z := by
  have he : R.twist 1 (fun i z => c • u i z) = R.twist (conj c) u := by
    funext k w
    unfold RealFormAtlas.twist
    dsimp only
    by_cases hw : w ∈ (j.e k).target
    · rw [R.adj_smul k w hw, one_smul]
    · rw [h.1 k w hw, smul_zero, R.adj_zero, smul_zero, smul_zero]
  have ht := R.covBar_twist 1 (smul_form c h) i z hz
  rw [he, R.covBar_twist (conj c) h i z hz, one_smul,
    ← R.adj_smul i z hz] at ht
  exact (Function.LeftInverse.injective (f := R.adj i z) (g := R.adj i z)
    (R.adj_adj i z hz)) ht.symm

/-- Simultaneous complex rescaling preserves both harmonic equations. -/
def rescale (c : ℂ) (u : HarmonicPair R Φ) : HarmonicPair R Φ := by
  refine ⟨(fun i z => c • u.val.1 i z, fun i z => c • u.val.2 i z),
    smul_form c u.property.1, smul_form c u.property.2.1, ?_⟩
  intro i z hz
  obtain ⟨h₁, h₂⟩ := u.property.2.2 i z hz
  unfold doubleOne primeOne at *
  dsimp only
  rw [lie_smul, lie_smul, covBar_smul c u.property.2.1 i z hz,
      covZ_smul c u.property.1 i z hz, ← smul_sub, ← smul_sub,
      h₁, h₂, smul_zero]
  exact ⟨rfl, rfl⟩

theorem rotate_rescale (c : ℂ) (u : HarmonicPair R Φ) :
    rotate (rescale c u) = rescale (conj c) (rotate u) := by
  apply harmonic_ext
  intro i z hz
  constructor
  · change I • R.adj i z (c • u.val.2 i z) = conj c • I • R.adj i z (u.val.2 i z)
    rw [R.adj_smul i z hz, smul_comm]
  · change (-I) • R.adj i z (c • u.val.1 i z) = conj c • (-I) • R.adj i z (u.val.1 i z)
    rw [R.adj_smul i z hz, smul_comm]

def factor : ℂ := ((2 : ℂ) * I)⁻¹

theorem conj_factor : conj factor = -factor := by
  simp [factor, map_ofNat]

theorem rotation_normalization (u : HarmonicPair R Φ) :
    (rotate (rescale factor u)).val = -(rescale factor (rotate u)).val := by
  rw [rotate_rescale, conj_factor]
  exact Prod.ext (funext fun _ => funext fun _ => neg_smul _ _)
    (funext fun _ => funext fun _ => neg_smul _ _)

/-- The comparison differential with unscaled coordinates supplied as input. -/
def dH (u : HarmonicPair R Φ) (i : ι) (z : ℂ) :=
  comparisonDerivative (rescale factor u) i z

theorem dH_formula (u : HarmonicPair R Φ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    dH u i z =
      (R.frame (factor • (u.val.1 i z - R.adj i z (u.val.2 i z))),
       R.frame (factor • (u.val.2 i z + R.adj i z (u.val.1 i z)))) := by
  unfold dH
  rw [comparison_derivative _ i z hz]
  simp only [rescale, R.adj_smul i z hz, conj_factor, neg_smul, smul_neg, smul_add,
    sub_eq_add_neg, neg_neg]

/-- The same rotation gives opposite signs on the raw and normalized inputs. -/
theorem dH_rotate (u : HarmonicPair R Φ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    dH (rotate u) i z = (-I) • dH u i z := by
  rw [neg_smul, dH, dH, ← comparison_rotate _ i z hz,
      comparison_derivative _ i z hz, comparison_derivative _ i z hz,
      rotation_normalization]
  have hn (a : L) : R.adj i z (-a) = -R.adj i z a := by
    simp only [RealFormAtlas.adj, RealFormAtlas.sigma, inFiber, map_neg]
  apply Prod.ext <;>
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, hn, map_neg, map_add,
      sub_eq_add_neg, neg_add, neg_neg]

/-- A real form on a Lie algebra conjugates the basis forms dż and dz
as well, so its action interchanges the two coefficient slots. -/
def compact (R : RealFormAtlas J) (i : ι) (z : ℂ)
    (v : Column R.rank × Column R.rank) :=
  (R.rho i z v.2, R.rho i z v.1)

lemma compact_smul (R : RealFormAtlas J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (c : ℂ) (v : Column R.rank × Column R.rank) :
    compact R i z (c • v) = conj c • compact R i z v := by
  exact Prod.ext (R.anti i z hz c v.2) (R.anti i z hz c v.1)

lemma compact_compact (R : RealFormAtlas J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (v : Column R.rank × Column R.rank) :
    compact R i z (compact R i z v) = v := by
  exact Prod.ext (R.square i z hz v.1) (R.square i z hz v.2)

def dSigmaH (u : HarmonicPair R Φ) (i : ι) (z : ℂ) :=
  compact R i z (dH u i z)

theorem dSigmaH_rotate (u : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    dSigmaH (rotate u) i z = I • dSigmaH u i z := by
  unfold dSigmaH
  rw [dH_rotate _ i z hz, compact_smul R i z hz, map_neg, conj_I, neg_neg]

/-- Compact conjugation fixes the unitary variation and changes the sign
of the Higgs variation. This is the coefficient formula for (β,−ψ). -/
theorem dSigmaH_formula (u : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    dSigmaH u i z =
      (R.frame (factor • (u.val.1 i z + R.adj i z (u.val.2 i z))),
       R.frame (factor • (-u.val.2 i z + R.adj i z (u.val.1 i z)))) := by
  have hs (a : L) : R.rho i z (R.frame (factor • a)) =
      R.frame (factor • R.adj i z a) := by
    rw [map_smul, R.anti i z hz, conj_factor, map_smul, frame_adj, neg_smul, smul_neg]
  unfold dSigmaH
  rw [dH_formula u i z hz]
  apply Prod.ext
  · change R.rho i z (R.frame (factor • (u.val.2 i z + R.adj i z (u.val.1 i z)))) = _
    rw [hs, adj_add, R.adj_adj i z hz, add_comm]
  · change R.rho i z (R.frame (factor • (u.val.1 i z - R.adj i z (u.val.2 i z)))) = _
    rw [hs, R.adj_sub, R.adj_adj i z hz, sub_eq_add_neg, add_comm]

/-- The real derivative of the compact-conjugated connection path. -/
theorem hasDerivAt_compact_path (u : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => compact R i z (comparisonPath (rescale factor u) i z t))
      (dSigmaH u i z) 0 := by
  let v := rescale factor u
  let a := (scaledHiggs Φ).a i z
  let c := (R.frame (R.adj i z a), R.frame a)
  have he : (fun t : ℝ => compact R i z (comparisonPath v i z t)) =
      fun t : ℝ => compact R i z c + t • dSigmaH u i z := by
    funext t
    have hs (w : L) : R.frame ((t : ℂ) • w) = t • R.frame w :=
      (R.frame.map_smul (t : ℂ) w).trans (IsScalarTower.algebraMap_smul ℂ t _)
    have ha (w : L) : R.adj i z ((t : ℂ) • w) = (t : ℂ) • R.adj i z w := by
      rw [adj_scalar R i z hz, Complex.conj_ofReal]
    have h0 : comparisonPath v i z t = c + t • comparisonDerivative v i z := by
      rw [comparison_derivative v i z hz]
      apply Prod.ext
      · change R.frame ((t : ℂ) • v.val.1 i z + R.adj i z (a + (t : ℂ) • v.val.2 i z)) =
          R.frame (R.adj i z a) + t • R.frame (v.val.1 i z + R.adj i z (v.val.2 i z))
        simp only [adj_add, ha, map_add, hs, smul_add]
        abel
      · change R.frame (a + (t : ℂ) • v.val.2 i z - R.adj i z ((t : ℂ) • v.val.1 i z)) =
          R.frame a + t • R.frame (v.val.2 i z - R.adj i z (v.val.1 i z))
        simp only [ha, map_sub, map_add, hs, smul_sub]
        abel
    rw [h0]
    change compact R i z (c + t • comparisonDerivative v i z) =
      compact R i z c + t • compact R i z (comparisonDerivative v i z)
    apply Prod.ext <;> simp only [compact, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, map_add, map_smul]
  rw [he]
  have ht : HasDerivAt (fun t : ℝ => t) 1 (0 : ℝ) := hasDerivAt_id _
  simpa only [one_smul] using (ht.smul_const (dSigmaH u i z)).const_add (compact R i z c)

/-- Harmonic representative of the given Dolbeault class.
Independence on a compact curve follows from the imported Stokes proof. -/
def representative (w : HarmonicDomain R Φ) : HarmonicPair R Φ :=
  Classical.choose w.property

theorem representative_project (w : HarmonicDomain R Φ) :
    project (representative w) = w.val :=
  Classical.choose_spec w.property

variable [T2Space X] [CompactSpace X]

theorem representative_ofPair (k : CompactPairing R) (u : HarmonicPair R Φ) :
    representative (ofPair u) = u :=
  uniquePair k (representative_project (ofPair u))

theorem representative_JA (k : CompactPairing R) (w : HarmonicDomain R Φ) :
    representative (JA w) = rotate (representative w) := by
  exact uniquePair k ((representative_project (JA w)).trans
    (class_of_rotation k w _ (representative_project w)).symm)

/-- Both comparison rules on the original quotient of vertical cocycles,
restricted precisely to the classes admitting harmonic representatives. -/
theorem markedComparisonSigns (k : CompactPairing R) (w : HarmonicDomain R Φ)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    dH (representative (JA w)) i z = (-I) • dH (representative w) i z ∧
    dSigmaH (representative (JA w)) i z = I • dSigmaH (representative w) i z := by
  rw [representative_JA k]
  exact ⟨dH_rotate _ i z hz, dSigmaH_rotate _ i z hz⟩

/-- The signs expressed directly as equalities of derivatives. -/
theorem markedPathSigns (k : CompactPairing R) (w : HarmonicDomain R Φ)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let path := fun y : HarmonicDomain R Φ => comparisonPath (rescale factor (representative y)) i z
    deriv (path (JA w)) 0 = (-I) • deriv (path w) 0 ∧
    deriv (fun t => compact R i z (path (JA w) t)) 0 =
      I • deriv (fun t => compact R i z (path w t)) 0 := by
  obtain ⟨h, h'⟩ := markedComparisonSigns k w i z hz
  refine ⟨h, ?_⟩
  dsimp only
  rw [(hasDerivAt_compact_path (representative (JA w)) i z hz).deriv,
      (hasDerivAt_compact_path (representative w) i z hz).deriv]
  exact h'

end ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison

end
