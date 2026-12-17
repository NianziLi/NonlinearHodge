import Mathlib.Geometry.Manifold.VectorField.LieBracket
import ComplexFiberBundle.Geometry.DolbeaultOperators.MixedBracketCalculus
import ComplexFiberBundle.Geometry.KahlerFibrations.ConjugateMixedLieBracket
import ComplexFiberBundle.Geometry.KahlerFibrations.SplitChartDifferential

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology VectorField
open scoped Manifold ContDiff
open Complex (I I_mul_I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.MixedBracketTensor
open NzLean.RelativelyKahlerFibrations.ConjugateMixedLieBracket
open ComplexFiberBundle.Geometry.KahlerFibrations.SplitChartDifferential

namespace ComplexFiberBundle.Geometry.KahlerFibrations.MixedBracketInSplitCoordinates

attribute [local instance] Submersion.underlyingRealManifold

/- Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
§4, Example 4.16, around line 1650. We transport the mixed commutator
appearing in the adapted frame calculation. The calculation only uses the
complex manifold underlying the total space of the fibration. -/

variable {d e : ℕ}

private abbrev rModel (X : ComplexManifold) := 𝓘(ℝ, X.model)

private def assemble (u v : TVec d e) : Tang d e :=
  (u + I • v, toConj (u - I • v))

private def rePart (Z : TVec d e → Tang d e) (p : TVec d e) : TVec d e :=
  realC (Z p)

private def imPart (Z : TVec d e → Tang d e) (p : TVec d e) : TVec d e :=
  imagC (Z p)

private lemma ordinaryFormula (a b : TVec d e → TVec d e) (p : TVec d e) :
    VectorField.lieBracket ℝ a b p =
      fderiv ℝ b p (a p) - fderiv ℝ a p (b p) := by
  first
  | rfl
  | simp only [VectorField.lieBracket, VectorField.lieBracketWithin,
      fderivWithin_univ]

private lemma ordinaryCongr {a b a' b' : TVec d e → TVec d e} {p : TVec d e}
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') :
    VectorField.lieBracket ℝ a b p = VectorField.lieBracket ℝ a' b' p := by
  rw [ordinaryFormula, ordinaryFormula, ha.fderiv_eq, hb.fderiv_eq,
    ha.eq_of_nhds, hb.eq_of_nhds]

private lemma ordinaryNeg {a : TVec d e → TVec d e} {p : TVec d e}
    (ha : DifferentiableAt ℝ a p) (b : TVec d e → TVec d e) :
    VectorField.lieBracket ℝ (fun z => -a z) b p =
      -VectorField.lieBracket ℝ a b p := by
  have hn : fderiv ℝ (fun z => -a z) p = -fderiv ℝ a p :=
    ha.hasFDerivAt.neg.fderiv
  rw [ordinaryFormula, ordinaryFormula, hn, map_neg, ContinuousLinearMap.neg_apply]
  abel

/-- Recover the derivatives of the two real components of a split field.
The factor one half agrees with `realC` in MixedBracketCalculus. -/
private lemma partDerivatives {Z : TVec d e → Tang d e} {p : TVec d e}
    (hZ : FieldSmooth Z p) :
    (∀ w, realC (dRealField Z p w) = fderiv ℝ (rePart Z) p w) ∧
    (∀ w, imagC (dRealField Z p w) = fderiv ℝ (imPart Z) p w) ∧
    DifferentiableAt ℝ (imPart Z) p := by
  let u : TVec d e → TVec d e := fun t => (Z t).1
  let v : TVec d e → TVec d e := fun t => ofConj (Z t).2
  let c := (2 : ℝ)⁻¹
  have hu : DifferentiableAt ℝ u p := hZ.1.differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v p := hZ.2.differentiableAt (by simp)
  have hr : HasFDerivAt (rePart Z)
      (c • (fderiv ℝ u p + fderiv ℝ v p)) p := by
    exact (hu.hasFDerivAt.add hv.hasFDerivAt).const_smul c
  have hi : HasFDerivAt (imPart Z)
      (c • ((-I) • fderiv ℝ u p + I • fderiv ℝ v p)) p := by
    have he : imPart Z = fun t => c • ((-I) • u t + I • v t) := by
      funext t
      exact imagC_formula (Z t)
    rw [he]
    exact ((hu.hasFDerivAt.const_smul (-I)).add
      (hv.hasFDerivAt.const_smul I)).const_smul c
  refine ⟨?_, ?_, hi.differentiableAt⟩
  · intro w
    rw [hr.fderiv] <;> rfl
  · intro w
    rw [hi.fderiv]
    exact imagC_formula (dRealField Z p w)

/-- The split derivative difference is the complexified real commutator.
We write the imaginary component of the first field with a reversed sign
so that the formula applies directly to a conjugated field. -/
private lemma splitFormula {A Y : TVec d e → Tang d e} {p : TVec d e}
    (hA : FieldSmooth A p) (hY : FieldSmooth Y p) :
    lieC A Y p = assemble
      (VectorField.lieBracket ℝ (rePart A) (rePart Y) p +
        VectorField.lieBracket ℝ (fun t => -imPart A t) (imPart Y) p)
      (VectorField.lieBracket ℝ (rePart A) (imPart Y) p -
        VectorField.lieBracket ℝ (fun t => -imPart A t) (rePart Y) p) := by
  obtain ⟨har, hai, hia⟩ := partDerivatives hA
  obtain ⟨hyr, hyi, _⟩ := partDerivatives hY
  have sr (z w : Tang d e) : realC (z - w) = realC z - realC w := by
    rw [eq_sub_iff_add_eq, ← realC_add, sub_add_cancel]
  have si (z w : Tang d e) : imagC (z - w) = imagC z - imagC w := by
    rw [eq_sub_iff_add_eq, ← imagC_add, sub_add_cancel]
  have decode (z : Tang d e) : z = assemble (realC z) (imagC z) := by
    exact Prod.ext (recover z).1
      (congrArg (@toConj (TVec d e)) (recover z).2)
  rw [ordinaryNeg hia (imPart Y), ordinaryNeg hia (rePart Y)]
  refine (decode (lieC A Y p)).trans (congrArg₂ assemble ?_ ?_)
  · simp only [lieC, sr, dField, realC_add, realC_I, har, hai, hyr, hyi,
      ordinaryFormula, rePart, imPart]
    abel
  · simp only [lieC, si, dField, imagC_add, imagC_I, har, hai, hyr, hyi,
      ordinaryFormula, rePart, imPart]
    abel

/-- The native complex tangent projection used by SplitChartDifferential. -/
def chartLinear (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (x : X.carrier) :
    X.model →ₗ[ℂ] TVec d e :=
  TangentSequence.projection (E := X.model) (B := TVec d e) φ x

/-- A complexified real vector with components `u,v` has holomorphic
component `u + i v`. This is its image by the holomorphic chart. -/
def tenCoordinate (X : ComplexManifold) {U : Set X.carrier}
    (φ : OpenPartialHomeomorph X.carrier (TVec d e))
    (Z : ComplexFieldOn X U) (x : U) : TVec d e :=
  chartLinear X φ x.val
    ((show X.model from Z.1 x) + I • (show X.model from Z.2 x))

/-- The map `C_x` on the real and imaginary components used by
ConjugateMixedLieBracket. Its split linear map is precisely the projection
identified by `SplitChartDifferential.transportSplitting`. -/
def splitChartValue (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (x : X.carrier)
    (z : ComplexTangentValue X x) : Tang d e :=
  let u : X.model := z.1
  let v : X.model := z.2
  ComplexConnections.projection (chartLinear X φ x)
    (u + I • v, toConj (u - I • v))

private def realD (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (x : X.carrier) :
    X.model →L[ℝ] TVec d e :=
  mfderiv (rModel X) 𝓘(ℝ, TVec d e) φ x

private lemma chartReal (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) {x : X.carrier}
    (h : MDifferentiableAt 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) φ x) :
    MDifferentiableAt (rModel X) 𝓘(ℝ, TVec d e) φ x ∧
      ∀ u : X.model, realD X φ x u = chartLinear X φ x u := by
  let D : X.model →L[ℂ] TVec d e :=
    mfderiv 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) φ x
  have hr : HasMFDerivAt (rModel X) 𝓘(ℝ, TVec d e) φ x
      (D.restrictScalars ℝ) := by
    have hc := h.hasMFDerivAt
    refine ⟨hc.1, ?_⟩
    have hd := hc.2
    have full : Set.range (𝓘(ℂ, X.model) : X.model → X.model) = Set.univ := by
      apply Set.ext
      intro v
      exact ⟨fun _ => Set.mem_univ v, fun _ => ⟨v, rfl⟩⟩
    rw [full, hasFDerivWithinAt_univ] at hd
    apply HasFDerivAt.hasFDerivWithinAt
    have rem := (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℂ)).mp hd
    exact (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ)).mpr rem
  refine ⟨hr.mdifferentiableAt, ?_⟩
  intro u
  exact congrArg (fun g : X.model →L[ℝ] TVec d e => g u) hr.mfderiv

private lemma inverseReal (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) {p : TVec d e}
    (h : ContMDiffAt 𝓘(ℂ, TVec d e) 𝓘(ℂ, X.model) ∞ φ.symm p) :
    ContMDiffAt 𝓘(ℝ, TVec d e) (rModel X) ∞ φ.symm p := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  first
  | exact h.2.restrictScalars ℝ
  | exact h.2.restrict_scalars ℝ

private lemma splitChartValue_real (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) {x : X.carrier}
    (h : MDifferentiableAt 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) φ x)
    (z : ComplexTangentValue X x) :
    splitChartValue X φ x z = assemble (realD X φ x z.1) (realD X φ x z.2) := by
  let D := chartLinear X φ x
  let u : X.model := z.1
  let v : X.model := z.2
  have he := (chartReal X φ h).2
  change (D (u + I • v), toConj (D (u - I • v))) =
    assemble (realD X φ x u) (realD X φ x v)
  rw [he u, he v, map_add, map_sub, map_smul] <;> rfl

private lemma splitChartValue_zero (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (x : X.carrier) :
    splitChartValue X φ x 0 = 0 := by
  change ComplexConnections.projection (chartLinear X φ x)
    ((0 : X.model) + I • (0 : X.model),
      toConj ((0 : X.model) - I • (0 : X.model))) = 0
  rw [smul_zero, add_zero, sub_zero]
  exact map_zero (ComplexConnections.projection (chartLinear X φ x))

private def Represents (X : ComplexManifold) {U : Set X.carrier}
    (φ : OpenPartialHomeomorph X.carrier (TVec d e))
    (a : RealFieldOn X U) (u : TVec d e → TVec d e) : Prop :=
  ∀ x ∈ φ.source, realD X φ x (extendLocal X U a x) = u (φ x)

private def pull (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e))
    (V : (x : X.carrier) → TangentSpace (rModel X) x) (p : TVec d e) : TVec d e :=
  VectorField.mpullback 𝓘(ℝ, TVec d e) (rModel X) φ.symm V p

/-- Pulling back along the inverse chart gives the forward differential.
The inverse is identified by differentiating the local inverse identity. -/
private lemma pull_eq (X : ComplexManifold)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e))
    (hφ : ∀ x ∈ φ.source, MDifferentiableAt (rModel X) 𝓘(ℝ, TVec d e) φ x)
    (hψ : ∀ p ∈ φ.target, ContMDiffAt 𝓘(ℝ, TVec d e) (rModel X) ∞ φ.symm p)
    (V : (x : X.carrier) → TangentSpace (rModel X) x)
    (x : X.carrier) (hx : x ∈ φ.source) :
    pull X φ V (φ x) = realD X φ x (V x) := by
  have hj (p : TVec d e) (hp : p ∈ φ.target) :
      MDifferentiableAt 𝓘(ℝ, TVec d e) (rModel X) φ.symm p :=
    (hψ p hp).mdifferentiableAt (by simp)
  let j : φ.symm.MDifferentiable 𝓘(ℝ, TVec d e) (rModel X) :=
    ⟨fun p hp => (hj p hp).mdifferentiableWithinAt,
      fun y hy => (hφ y hy).mdifferentiableWithinAt⟩
  have hp := φ.map_source hx
  let D : TVec d e ≃L[ℝ] X.model := j.mfderiv hp
  have germ : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [φ.open_target.mem_nhds hp] with y hy
    exact φ.right_inv hy
  have he := germ.mfderiv_eq (I := 𝓘(ℝ, TVec d e)) (I' := 𝓘(ℝ, TVec d e))
  rw [mfderiv_comp (φ x) (hφ _ (φ.map_target hp)) (hj _ hp), mfderiv_id] at he
  have hleft (v : TVec d e) : realD X φ (φ.symm (φ x)) (D v) = v :=
    congrArg (fun g : TVec d e →L[ℝ] TVec d e => g v) he
  have hinv (w : X.model) :
      (D : TVec d e →L[ℝ] X.model).inverse w = realD X φ (φ.symm (φ x)) w := by
    rw [ContinuousLinearMap.inverse_equiv]
    exact (hleft (D.symm w)).symm.trans
      (congrArg (realD X φ (φ.symm (φ x))) (D.apply_symm_apply w))
  exact (hinv (V (φ.symm (φ x)))).trans
    (congrArg (fun y : X.carrier => realD X φ y (V y)) (φ.left_inv hx))

private lemma fieldDiff (X : ComplexManifold) {U : Set X.carrier} (hU : IsOpen U)
    {a : RealFieldOn X U} (ha : SmoothRealOn X U a) (x : X.carrier) (hx : x ∈ U) :
    MDifferentiableAt (rModel X) (rModel X).tangent
      (fun y => (extendLocal X U a y : TangentBundle (rModel X) X.carrier)) x := by
  unfold SmoothRealOn at ha
  exact ((ha x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)

private lemma modelBracket (a b : TVec d e → TVec d e) (p : TVec d e) :
    (show TVec d e from VectorField.mlieBracket 𝓘(ℝ, TVec d e)
      (fun z => a z) (fun z => b z) p) = VectorField.lieBracket ℝ a b p := by
  first
  | erw [VectorField.mlieBracket_eq_lieBracket] <;> rfl
  | erw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ] <;> rfl
  | simp [VectorField.mlieBracket, VectorField.mlieBracketWithin,
      VectorField.mpullback, VectorField.mpullbackWithin, mfld_simps]

private def realBracket (X : ComplexManifold) {U : Set X.carrier}
    (a b : RealFieldOn X U) (x : X.carrier) : X.model :=
  VectorField.mlieBracket (rModel X) (extendLocal X U a) (extendLocal X U b) x

/-- Naturality of the real commutator, followed by replacement of the two
coordinate fields by any representatives agreeing on the open target. -/
private lemma realTransport (X : ComplexManifold) {U : Set X.carrier}
    (hU : IsOpen U) (φ : OpenPartialHomeomorph X.carrier (TVec d e))
    (hs : φ.source ⊆ U)
    (hφ : ∀ x ∈ φ.source, MDifferentiableAt (rModel X) 𝓘(ℝ, TVec d e) φ x)
    (hψ : ∀ p ∈ φ.target, ContMDiffAt 𝓘(ℝ, TVec d e) (rModel X) ∞ φ.symm p)
    {a b : RealFieldOn X U} (ha : SmoothRealOn X U a) (hb : SmoothRealOn X U b)
    {u v : TVec d e → TVec d e}
    (hu : Represents X φ a u) (hv : Represents X φ b v)
    (x : X.carrier) (hx : x ∈ φ.source) :
    realD X φ x (realBracket X a b x) = VectorField.lieBracket ℝ u v (φ x) := by
  letI : CompleteSpace X.model := FiniteDimensional.completeSpace ℂ X.model
  let V := extendLocal X U a
  let W := extendLocal X U b
  have hp := φ.map_source hx
  have hxU := hs (φ.map_target hp)
  have hn : pull X φ (VectorField.mlieBracket (rModel X) V W) (φ x) =
      (show TVec d e from VectorField.mlieBracket 𝓘(ℝ, TVec d e)
        (fun q => pull X φ V q) (fun q => pull X φ W q) (φ x)) := by
    have hmin : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      simpa using (show 2 ≤ (∞ : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
    haveI : IsManifold (rModel X) (minSmoothness ℝ 2) X.carrier := by
      first
      | exact IsManifold.of_le hmin
      | simpa using (inferInstance : IsManifold (rModel X) 2 X.carrier)
    exact VectorField.mpullback_mlieBracket
      (I := 𝓘(ℝ, TVec d e)) (I' := rModel X) (f := φ.symm)
      (V := V) (W := W) (x₀ := φ x)
      (fieldDiff X hU ha _ hxU) (fieldDiff X hU hb _ hxU)
      (hψ _ hp) hmin
  have germ (c : RealFieldOn X U) (w : TVec d e → TVec d e)
      (hc : Represents X φ c w) :
      pull X φ (extendLocal X U c) =ᶠ[𝓝 (φ x)] w := by
    filter_upwards [φ.open_target.mem_nhds hp] with q hq
    have h := (pull_eq X φ hφ hψ (extendLocal X U c) (φ.symm q)
      (φ.map_target hq)).trans (hc _ (φ.map_target hq))
    rw [φ.right_inv hq] at h
    exact h
  refine (pull_eq X φ hφ hψ (VectorField.mlieBracket (rModel X) V W) x hx).symm.trans ?_
  refine hn.trans ((modelBracket (pull X φ V) (pull X φ W) (φ x)).trans ?_)
  exact ordinaryCongr (germ a u hu) (germ b v hv)

/-- A pure field is represented by the holomorphic axis. The inverse
conversion to real and imaginary components uses its eigenvector equation. -/
private lemma pureRepresentatives (X : ComplexManifold) {U : Set X.carrier}
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (hs : φ.source ⊆ U)
    (hφ : ∀ x ∈ φ.source,
      MDifferentiableAt 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) φ x)
    (Z : ComplexFieldOn X U) (hZ : SmoothTenField X U Z)
    (z : TVec d e → TVec d e)
    (hz : ∀ (x : X.carrier) (hx : x ∈ φ.source),
      z (φ x) = tenCoordinate X φ Z ⟨x, hs hx⟩) :
    Represents X φ Z.1 (fun p => realC (z p, 0)) ∧
    Represents X φ Z.2 (fun p => imagC (z p, 0)) := by
  have hext (a : RealFieldOn X U) (x : X.carrier) (hx : x ∈ φ.source) :
      extendLocal X U a x = a ⟨x, hs hx⟩ := by
    classical
    simp [extendLocal, hs hx]
  have both (x : X.carrier) (hx : x ∈ φ.source) :
      realD X φ x (extendLocal X U Z.1 x) = realC (z (φ x), 0) ∧
      realD X φ x (extendLocal X U Z.2 x) = imagC (z (φ x), 0) := by
    let y : U := ⟨x, hs hx⟩
    let u : X.model := Z.1 y
    let v : X.model := Z.2 y
    let D := chartLinear X φ x
    have hv : v = -(I • u) := hZ.1 y
    have hz' : z (φ x) = D (u + I • v) := hz x hx
    rw [hv, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, map_add] at hz'
    rw [hext Z.1 x hx, hext Z.2 x hx]
    change realD X φ x u = realC (z (φ x), 0) ∧
      realD X φ x v = imagC (z (φ x), 0)
    have hr := (chartReal X φ (hφ x hx)).2
    rw [hr u, hr v, hz']
    constructor
    · change D u = (2 : ℝ)⁻¹ • ((D u + D u) + 0)
      rw [add_zero, average_same]
    · rw [imagC_formula]
      change D v = (2 : ℝ)⁻¹ • ((-I) • (D u + D u) + I • (0 : TVec d e))
      rw [hv, map_neg, map_smul, smul_zero, add_zero, smul_add,
        average_same, neg_smul]
  exact ⟨fun x hx => (both x hx).1, fun x hx => (both x hx).2⟩

private lemma barParts (w : TVec d e) :
    realC ((w, 0) : Tang d e) =
        realC (splitConjugation ((w, 0) : Tang d e)) ∧
    imagC ((w, 0) : Tang d e) =
        -imagC (splitConjugation ((w, 0) : Tang d e)) := by
  constructor
  · change (2 : ℝ)⁻¹ • (w + 0) = (2 : ℝ)⁻¹ • (0 + w)
    rw [add_zero, zero_add]
  · rw [imagC_formula, imagC_formula]
    change (2 : ℝ)⁻¹ • ((-I) • w + I • (0 : TVec d e)) =
      -((2 : ℝ)⁻¹ • ((-I) • (0 : TVec d e) + I • w))
    simp only [smul_zero, add_zero, zero_add, neg_smul, smul_neg]

private lemma conjugateExpansion (X : ComplexManifold) {U : Set X.carrier}
    (hU : IsOpen U) (B R : ComplexFieldOn X U) (hB : SmoothTenField X U B)
    (x : U) (P : X.model →L[ℝ] TVec d e) :
    assemble (P (complexBracket X U (conjugateField X U B) R x).1)
      (P (complexBracket X U (conjugateField X U B) R x).2) =
    assemble
      (P (realBracket X B.1 R.1 x.val) + P (realBracket X B.2 R.2 x.val))
      (P (realBracket X B.1 R.2 x.val) - P (realBracket X B.2 R.1 x.val)) := by
  letI : CompleteSpace X.model := FiniteDimensional.completeSpace ℂ X.model
  have hn : extendLocal X U ((-1 : ℝ) • B.2) =
      (-1 : ℝ) • extendLocal X U B.2 := by
    classical
    funext y
    by_cases hy : y ∈ U <;> simp [extendLocal, hy]
  have negLeft (a : RealFieldOn X U) :
      VectorField.mlieBracket (rModel X) (extendLocal X U ((-1 : ℝ) • B.2))
          (extendLocal X U a) x.val =
        -VectorField.mlieBracket (rModel X) (extendLocal X U B.2)
          (extendLocal X U a) x.val := by
    rw [hn]
    erw [VectorField.mlieBracket_const_smul_left
      (fieldDiff X hU hB.2.2 x.val x.property)] <;> exact neg_one_smul _ _
  rw [← map_add, ← map_sub,
    sub_eq_add_neg (realBracket X B.1 R.2 x.val) (realBracket X B.2 R.1 x.val)]
  simp only [complexBracket, conjugateField, negLeft,
    sub_eq_add_neg, neg_neg] <;> rfl

/-- Compatibility of the manifold mixed bracket with the split coordinate
bracket in Example 4.16. We use the smooth complex atlas formulation of a
holomorphic chart on its two open domains. The ambient representatives
are required to be smooth only on the chart target. The result applies to
any total space of relative dimension `m` over a base of dimension `n`. -/
theorem transportMixedBracket (X : ComplexManifold) {m n : ℕ}
    (_hdim : d + e = m + n) (U : Set X.carrier) (hU : IsOpen U)
    (φ : OpenPartialHomeomorph X.carrier (TVec d e)) (hs : φ.source ⊆ U)
    (hφ : ContMDiffOn 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) ∞ φ φ.source)
    (hψ : ContMDiffOn 𝓘(ℂ, TVec d e) 𝓘(ℂ, X.model) ∞ φ.symm φ.target)
    (B R : ComplexFieldOn X U) (hB : SmoothTenField X U B)
    (hR : SmoothTenField X U R)
    (b r : TVec d e → TVec d e)
    (hbs : ContDiffOn ℝ ∞ b φ.target) (hrs : ContDiffOn ℝ ∞ r φ.target)
    (hb : ∀ (x : X.carrier) (hx : x ∈ φ.source),
      b (φ x) = tenCoordinate X φ B ⟨x, hs hx⟩)
    (hr : ∀ (x : X.carrier) (hx : x ∈ φ.source),
      r (φ x) = tenCoordinate X φ R ⟨x, hs hx⟩) :
    (∀ (x : X.carrier) (hx : x ∈ φ.source),
      splitChartValue X φ x
          (complexBracket X U (conjugateField X U B) R ⟨x, hs hx⟩) =
        lieC (fun z => (0, toConj (b z))) (fun z => (r z, 0)) (φ x)) ∧
    ((∀ x : U, complexBracket X U B (conjugateField X U R) x = 0) →
      ∀ z ∈ φ.target,
        lieC (fun t => (0, toConj (b t))) (fun t => (r t, 0)) z = 0) := by
  let A : TVec d e → Tang d e := fun t => (0, toConj (b t))
  let Y : TVec d e → Tang d e := fun t => (r t, 0)
  have hc (x : X.carrier) (hx : x ∈ φ.source) :
      MDifferentiableAt 𝓘(ℂ, X.model) 𝓘(ℂ, TVec d e) φ x :=
    ((hφ x hx).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd (x : X.carrier) (hx : x ∈ φ.source) :
      MDifferentiableAt (rModel X) 𝓘(ℝ, TVec d e) φ x :=
    (chartReal X φ (hc x hx)).1
  have hj (p : TVec d e) (hp : p ∈ φ.target) :
      ContMDiffAt 𝓘(ℝ, TVec d e) (rModel X) ∞ φ.symm p :=
    inverseReal X φ ((hψ p hp).contMDiffAt (φ.open_target.mem_nhds hp))
  obtain ⟨hb₁, hb₂⟩ := pureRepresentatives X φ hs hc B hB b hb
  obtain ⟨hr₁, hr₂⟩ := pureRepresentatives X φ hs hc R hR r hr
  have ha₁ : Represents X φ B.1 (rePart A) := by
    intro x hx
    exact (hb₁ x hx).trans (barParts (b (φ x))).1
  have ha₂ : Represents X φ B.2 (fun t => -imPart A t) := by
    intro x hx
    exact (hb₂ x hx).trans (barParts (b (φ x))).2
  have hy₁ : Represents X φ R.1 (rePart Y) := hr₁
  have hy₂ : Represents X φ R.2 (imPart Y) := hr₂
  have compatible (x : X.carrier) (hx : x ∈ φ.source) :
      splitChartValue X φ x
          (complexBracket X U (conjugateField X U B) R ⟨x, hs hx⟩) =
        lieC A Y (φ x) := by
    have hp := φ.map_source hx
    have ht := φ.open_target.mem_nhds hp
    have hA : FieldSmooth A (φ x) := by
      constructor
      · change ContDiffAt ℝ ∞ (fun _ : TVec d e => (0 : TVec d e)) (φ x)
        exact contDiffAt_const
      · change ContDiffAt ℝ ∞ b (φ x)
        exact (hbs _ hp).contDiffAt ht
    have hY : FieldSmooth Y (φ x) := by
      constructor
      · change ContDiffAt ℝ ∞ r (φ x)
        exact (hrs _ hp).contDiffAt ht
      · change ContDiffAt ℝ ∞ (fun _ : TVec d e => (0 : TVec d e)) (φ x)
        exact contDiffAt_const
    rw [splitChartValue_real X φ (hc x hx),
      conjugateExpansion X hU B R hB ⟨x, hs hx⟩ (realD X φ x)]
    rw [realTransport X hU φ hs hd hj hB.2.1 hR.2.1 ha₁ hy₁ x hx,
        realTransport X hU φ hs hd hj hB.2.2 hR.2.2 ha₂ hy₂ x hx,
        realTransport X hU φ hs hd hj hB.2.1 hR.2.2 ha₁ hy₂ x hx,
        realTransport X hU φ hs hd hj hB.2.2 hR.2.1 ha₂ hy₁ x hx]
    exact (splitFormula hA hY).symm
  refine ⟨compatible, ?_⟩
  intro hcomm z hz
  have hzero := (conjugate_mixed_lie_bracket X U hU B R hB hR).2 hcomm
  have he := compatible (φ.symm z) (φ.map_target hz)
  rw [hzero, φ.right_inv hz] at he
  exact he.symm.trans (splitChartValue_zero X φ (φ.symm z))

end ComplexFiberBundle.Geometry.KahlerFibrations.MixedBracketInSplitCoordinates

end
