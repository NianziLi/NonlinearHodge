import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.DolbeaultOperators.MixedBracketInAdaptedCoordinates

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open scoped Manifold ContDiff
open Complex (I I_mul_I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.MixedBracketTensor
open NzLean.ComplexGeometry.MixedBracketInAdaptedCoordinates

namespace NzLean.VariationNonabelianHodgeStructure.CommonTwistBracketVariation

/- Li–Sheng, arXiv:2602.13838v3, §6, Lemma 6.8, around line 2330.
   This is the mixed-bracket variation in the twisted affine-space argument.
   We use adapted charts of the complex fiber bundle. The first coordinate
   is the base coordinate and the second is holomorphic on each fiber.
   The split complexification, vertical (0,1) subspace and Lie bracket are
   the existing objects of MixedBracketTensor and MixedBracketInAdaptedCoordinates.
   Smoothness of local fields is imposed on their germs at the evaluation point. -/

universe u v w

variable {n m : ℕ}

abbrev GraphPart (n m : ℕ) := TVec n m → BVec n →ₗ[ℝ] BVec m
abbrev TwistPart (n m : ℕ) := TVec n m → BVec n →ₗ[ℂ] BVec m
abbrev AntiField (n m : ℕ) := TVec n m → vertical n m

def asTang (W : AntiField n m) (p : TVec n m) : Tang n m := (W p).1

/-- Smoothness of the evaluation map of a bundle homomorphism. -/
def smoothEval (G : TVec n m → BVec n → BVec m) (p : TVec n m) : Prop :=
  ∀ a : BVec n, ContDiffAt ℝ ∞ (fun t : TVec n m × BVec n => G t.1 t.2) (p,a)

abbrev SmoothGraph (H : GraphPart n m) (p : TVec n m) : Prop :=
  smoothEval (fun q a => H q a) p

abbrev SmoothTwist (A : TwistPart n m) (p : TVec n m) : Prop :=
  smoothEval (fun q a => A q a) p

/-- The graph of the real splitting with the real correction determined by A. -/
def graphLift (H : GraphPart n m) (A : TwistPart n m)
    (p : TVec n m) (a : BVec n) : TVec n m :=
  (a, H p a + A p a)

lemma graph_sum (a : BVec n) (v w : BVec m) :
    (a,v+w) = (a,v) + ((0 : BVec n),w) :=
  Prod.ext (add_zero a).symm rfl

/-- In the split complexification the real correction has both conjugate blocks. -/
lemma real_correction (H : GraphPart n m) (A : TwistPart n m)
    (p : TVec n m) (a : BVec n) :
    ((graphLift H A p a, toConj (graphLift H A p a)) : Tang n m) =
      (((a,H p a), toConj (a,H p a)) : Tang n m) +
        (frontIn ((0 : BVec n), A p a) + (antiAxis (n := n) (A p a)).1) := by
  let P : TVec n m := (a,H p a)
  let Q : TVec n m := (0,A p a)
  have he : graphLift H A p a = P + Q := graph_sum a (H p a) (A p a)
  change (graphLift H A p a, toConj (graphLift H A p a)) =
    (P + (Q + 0), toConj P + (0 + toConj Q))
  rw [add_zero, zero_add, he]
  rfl

/-- The real and imaginary directions of the base vector (b,0) are
    b/2 and -ib/2. Extending the real graph along these directions gives
    the following two blocks, with conjugation on the second block. -/
def liftC (H : GraphPart n m) (A : TwistPart n m)
    (b : BVec n → BVec n) (p : TVec n m) : Tang n m :=
  let a := (2 : ℝ)⁻¹ • b p.1
  let U := graphLift H A p a
  let V := graphLift H A p (I • a)
  (U - I • V, toConj (U + I • V))

lemma double_half (a : BVec n) :
    (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • a = a := by
  rw [← add_smul, show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]

lemma lift_projection (H : GraphPart n m) (A : TwistPart n m)
    (b : BVec n → BVec n) (p : TVec n m) :
    (liftC H A b p).1.1 = b p.1 ∧ (ofConj (liftC H A b p).2).1 = 0 := by
  let a := (2 : ℝ)⁻¹ • b p.1
  have hi : I • (I • a) = -a := by rw [smul_smul, I_mul_I, neg_one_smul]
  constructor
  · change a - I • (I • a) = b p.1
    rw [hi, sub_neg_eq_add]
    exact double_half (b p.1)
  · change a + I • (I • a) = 0
    rw [hi, add_neg_cancel]

/-- Complexifying cancels the common twist and kills the conjugate correction. -/
lemma lift_difference (H : GraphPart n m) (T D : TwistPart n m)
    (b : BVec n → BVec n) (p : TVec n m) :
    liftC H (T + D) b p - liftC H T b p =
      frontIn ((0 : BVec n), D p (b p.1)) := by
  let a := (2 : ℝ)⁻¹ • b p.1
  let U := graphLift H (T + D) p
  let V := graphLift H T p
  have hs (v : BVec n) : U v = V v + ((0 : BVec n), D p v) := by
    apply Prod.ext
    · exact (add_zero v).symm
    · exact (add_assoc (H p v) (T p v) (D p v)).symm
  have hi : ((0 : BVec n), D p (I • a)) = I • ((0 : BVec n), D p a) := by
    apply Prod.ext
    · exact (smul_zero I : I • (0 : BVec n) = 0).symm
    · exact map_smul (D p) I a
  have hd : ((0 : BVec n), D p a) + ((0 : BVec n), D p a) =
      ((0 : BVec n), D p (b p.1)) := by
    refine Prod.ext (zero_add (0 : BVec n)) ?_
    change D p a + D p a = D p (b p.1)
    rw [← map_add, show a + a = b p.1 from double_half (b p.1)]
  apply Prod.ext
  · change U a - I • U (I • a) - (V a - I • V (I • a)) =
      ((0 : BVec n), D p (b p.1))
    rw [hs a, hs (I • a), hi, smul_add, smul_smul, I_mul_I,
      neg_one_smul, ← hd]
    abel
  · change toConj (U a + I • U (I • a)) -
        toConj (V a + I • V (I • a)) = 0
    apply sub_eq_zero.mpr
    apply congrArg (fun z : TVec n m => toConj z)
    rw [hs a, hs (I • a), hi, smul_add, smul_smul, I_mul_I, neg_one_smul]
    abel

lemma smooth_apply {G : TVec n m → BVec n → BVec m}
    {c : TVec n m → BVec n} {p : TVec n m}
    (h : smoothEval G p) (hc : ContDiffAt ℝ ∞ c p) :
    ContDiffAt ℝ ∞ (fun q => G q (c q)) p := by
  have hid : ContDiffAt ℝ ∞ (fun q : TVec n m => q) p := contDiffAt_id
  exact (h (c p)).comp p (hid.prodMk hc)

lemma lift_smooth {H : GraphPart n m} {A : TwistPart n m}
    {b : BVec n → BVec n} {p : TVec n m}
    (hH : SmoothGraph H p) (hA : SmoothTwist A p)
    (hb : ContDiffAt ℝ ∞ b p.1) : FieldSmooth (liftC H A b) p := by
  let a : TVec n m → BVec n := fun q => (2 : ℝ)⁻¹ • b q.1
  have hf : ContDiffAt ℝ ∞ (fun q : TVec n m => q.1) p := contDiffAt_fst
  have hb' : ContDiffAt ℝ ∞ (fun q : TVec n m => b q.1) p := hb.comp p hf
  have ha : ContDiffAt ℝ ∞ a p :=
    (show ContDiffAt ℝ ∞ (fun _ : TVec n m => (2 : ℝ)⁻¹) p from
      contDiffAt_const).smul hb'
  have hi : ContDiffAt ℝ ∞ (fun q => I • a q) p :=
    (show ContDiffAt ℝ ∞ (fun _ : TVec n m => I) p from
      contDiffAt_const).smul ha
  have hg (c : TVec n m → BVec n) (hc : ContDiffAt ℝ ∞ c p) :
      ContDiffAt ℝ ∞ (fun q => graphLift H A q (c q)) p :=
    hc.prodMk ((smooth_apply hH hc).add (smooth_apply hA hc))
  have hU := hg a ha
  have hV := smooth_scalar I (hg (fun q => I • a q) hi)
  exact ⟨hU.sub hV, hU.add hV⟩

lemma vertical_pair (a : vertical n m) :
    a.1 = ((0 : TVec n m), toConj ((0 : BVec n), fiberRead a)) := by
  have h : a = antiAxis (n := n) (fiberRead a) := by
    apply fiberRead_injective
    rfl
  exact congrArg (fun v : vertical n m => v.1) h

lemma anti_real (a : vertical n m) :
    realC a.1 = ((0 : BVec n), (2 : ℝ)⁻¹ • fiberRead a) := by
  rw [vertical_pair a, realC_formula]
  change (2 : ℝ)⁻¹ • ((0 : TVec n m) + ((0 : BVec n), fiberRead a)) = _
  rw [zero_add]
  change ((2 : ℝ)⁻¹ • (0 : BVec n), (2 : ℝ)⁻¹ • fiberRead a) = _
  rw [smul_zero]

lemma anti_imag (a : vertical n m) :
    imagC a.1 = ((0 : BVec n), I • ((2 : ℝ)⁻¹ • fiberRead a)) := by
  rw [vertical_pair a, imagC_formula]
  change (2 : ℝ)⁻¹ • ((-I) • (0 : TVec n m) +
    I • ((0 : BVec n), fiberRead a)) = _
  rw [smul_zero, zero_add]
  change ((2 : ℝ)⁻¹ • (I • (0 : BVec n)),
    (2 : ℝ)⁻¹ • (I • fiberRead a)) = _
  rw [smul_zero, smul_zero, smul_comm ((2 : ℝ)⁻¹) I]

/-- The derivative of the first block of a vertical (0,1) field is zero. -/
lemma bracket_front (W : AntiField n m) (Y : TVec n m → Tang n m)
    (p : TVec n m) :
    (lieC (asTang W) Y p).1 =
      fderiv ℝ (fun q => (Y q).1) p (realC (W p).1) +
        I • fderiv ℝ (fun q => (Y q).1) p (imagC (W p).1) := by
  have hw : (fun q => (asTang W q).1) = (fun _ => (0 : TVec n m)) := by
    funext q
    exact congrArg Prod.fst (vertical_pair (W q))
  let K := fderiv ℝ (fun q => (Y q).1) p
  let L := fderiv ℝ (fun q => (asTang W q).1) p
  have hL : L = 0 := by
    change fderiv ℝ (fun q => (asTang W q).1) p = 0
    rw [hw]
    simp
  change K (realC (W p).1) + I • K (imagC (W p).1) -
    (L (realC (Y p)) + I • L (imagC (Y p))) = _
  rw [hL]
  simp [K]

/-- In fiber-holomorphic coordinates this is involutivity of the vertical
    (0,1) directions, giving independence of the lift representative. -/
lemma representative_independence (W U : AntiField n m)
    (Y : TVec n m → Tang n m) (p : TVec n m) :
    (lieC (asTang W) (fun q => Y q + (U q).1) p).1 =
      (lieC (asTang W) Y p).1 := by
  have he : (fun q => (Y q + (U q).1).1) = (fun q => (Y q).1) := by
    funext q
    change (Y q).1 + (U q).1.1 = (Y q).1
    rw [vertical_pair (U q)]
    exact add_zero _
  rw [bracket_front W (fun q => Y q + (U q).1), bracket_front W Y, he]

lemma derivative_base_front {Y : TVec n m → Tang n m} {p : TVec n m}
    (hy : FieldSmooth Y p) (a : Tang n m) :
    (dField Y p a).1.1 =
      fderiv ℝ (fun q => (Y q).1.1) p (realC a) +
        I • fderiv ℝ (fun q => (Y q).1.1) p (imagC a) := by
  let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  have h : HasFDerivAt (fun q => (Y q).1.1)
      (P.comp (fderiv ℝ (fun q => (Y q).1) p)) p :=
    P.hasFDerivAt.comp p (hy.1.differentiableAt (by simp)).hasFDerivAt
  rw [h.fderiv]
  rfl

lemma derivative_base_back {Y : TVec n m → Tang n m} {p : TVec n m}
    (hy : FieldSmooth Y p) (a : Tang n m) :
    (ofConj (dField Y p a).2).1 =
      fderiv ℝ (fun q => (ofConj (Y q).2).1) p (realC a) +
        starRingEnd ℂ I • fderiv ℝ (fun q => (ofConj (Y q).2).1) p (imagC a) := by
  let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  let K := fderiv ℝ (fun q => ofConj (Y q).2) p
  have h : HasFDerivAt (fun q => (ofConj (Y q).2).1) (P.comp K) p :=
    P.hasFDerivAt.comp p (hy.2.differentiableAt (by simp)).hasFDerivAt
  change (K (realC a) + ofConj (I • toConj (K (imagC a)))).1 = _
  rw [ofConj_smul, h.fderiv]
  rfl

/-- Both base components of the mixed bracket vanish. -/
lemma mixed_vertical {H : GraphPart n m} {A : TwistPart n m}
    {b : BVec n → BVec n} {W : AntiField n m} {p : TVec n m}
    (hH : SmoothGraph H p) (hA : SmoothTwist A p)
    (hb : ContDiffAt ℝ ∞ b p.1) (hw : FieldSmooth (asTang W) p) :
    (lieC (asTang W) (liftC H A b) p).1.1 = 0 ∧
      (ofConj (lieC (asTang W) (liftC H A b) p).2).1 = 0 := by
  let Y := liftC H A b
  have hy : FieldSmooth Y p := lift_smooth hH hA hb
  have yf : (fun q => (Y q).1.1) = (fun q => b q.1) :=
    funext fun q => (lift_projection H A b q).1
  have yg : (fun q => (ofConj (Y q).2).1) = (fun _ => (0 : BVec n)) :=
    funext fun q => (lift_projection H A b q).2
  have wf : (fun q => (asTang W q).1.1) = (fun _ => (0 : BVec n)) :=
    funext fun q => congrArg (fun z : Tang n m => z.1.1) (vertical_pair (W q))
  have wg : (fun q => (ofConj (asTang W q).2).1) = (fun _ => (0 : BVec n)) :=
    funext fun q => congrArg (fun z : Tang n m => (ofConj z.2).1)
      (vertical_pair (W q))
  have hv (v : BVec m) :
      fderiv ℝ (fun q : TVec n m => b q.1) p ((0 : BVec n),v) = 0 := by
    let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
    have h : HasFDerivAt (fun q : TVec n m => b q.1)
        ((fderiv ℝ b p.1).comp P) p :=
      (hb.differentiableAt (by simp)).hasFDerivAt.comp p P.hasFDerivAt
    rw [h.fderiv]
    exact map_zero (fderiv ℝ b p.1)
  constructor
  · change (dField Y p (W p).1).1.1 - (dField (asTang W) p (Y p)).1.1 = 0
    rw [derivative_base_front hy, derivative_base_front hw, yf, wf,
      anti_real, anti_imag, hv, hv]
    simp
  · change (ofConj (dField Y p (W p).1).2).1 -
      (ofConj (dField (asTang W) p (Y p)).2).1 = 0
    rw [derivative_base_back hy, derivative_base_back hw, yg, wg]
    simp

/-- Projection to the vertical holomorphic block. -/
def mixed (H : GraphPart n m) (A : TwistPart n m) (W : AntiField n m)
    (b : BVec n → BVec n) (p : TVec n m) : BVec m :=
  (lieC (asTang W) (liftC H A b) p).1.2

/-- The coefficients of the section D_s(v) in a fiber chart. -/
def fiberSection (D : TwistPart n m) (s v : BVec n) (z : BVec m) : BVec m :=
  D (s,z) v

/-- The tangent-bundle Dolbeault derivative in a holomorphic fiber frame.
    Here w represents the conjugate tangent vector antiAxis w. -/
def tangentDbar (g : BVec m → BVec m) (z w : BVec m) : BVec m :=
  fderiv ℝ g z ((2 : ℝ)⁻¹ • w) +
    I • fderiv ℝ g z (I • ((2 : ℝ)⁻¹ • w))

def fiberFront (Y : TVec n m → Tang n m) (s : BVec n) (z : BVec m) : BVec m :=
  (Y (s,z)).1.2

lemma slice_derivative (s : BVec n) (z : BVec m) :
    HasFDerivAt (fun t : BVec m => (s,t))
      ((0 : BVec m →L[ℝ] BVec n).prod (ContinuousLinearMap.id ℝ (BVec m))) z := by
  have hc : HasFDerivAt (fun _ : BVec m => s) (0 : BVec m →L[ℝ] BVec n) z := by
    apply hasFDerivAt_const
  have hi : HasFDerivAt (fun t : BVec m => t) (ContinuousLinearMap.id ℝ (BVec m)) z :=
    (ContinuousLinearMap.id ℝ (BVec m)).hasFDerivAt
  exact hc.prodMk hi

lemma fiber_section_real {D : TwistPart n m} {p : TVec n m}
    (hd : SmoothTwist D p) (v : BVec n) :
    DifferentiableAt ℝ (fiberSection D p.1 v) p.2 := by
  have hc : DifferentiableAt ℝ (fun _ : BVec m => v) p.2 := by
    apply differentiableAt_const
  exact ((hd v).differentiableAt (by simp)).comp p.2
    ((slice_derivative p.1 p.2).differentiableAt.prodMk hc)

lemma fiber_front_derivative {Y : TVec n m → Tang n m} {p : TVec n m}
    (hy : FieldSmooth Y p) :
    DifferentiableAt ℝ (fiberFront Y p.1) p.2 ∧
      ∀ v : BVec m, (fderiv ℝ (fun q => (Y q).1) p ((0 : BVec n),v)).2 =
        fderiv ℝ (fiberFront Y p.1) p.2 v := by
  have h := (hy.1.differentiableAt (by simp)).hasFDerivAt.comp p.2
    (slice_derivative p.1 p.2)
  have k := (ContinuousLinearMap.snd ℝ (BVec n) (BVec m)).hasFDerivAt.comp p.2 h
  refine ⟨k.differentiableAt, ?_⟩
  intro v
  exact (congrArg (fun L : BVec m →L[ℝ] BVec m => L v) k.fderiv).symm

/-- Restriction of the projected bracket to the fiber, by the chain rule. -/
lemma bracket_dbar (W : AntiField n m) {Y : TVec n m → Tang n m}
    {p : TVec n m} (hy : FieldSmooth Y p) :
    (lieC (asTang W) Y p).1.2 =
      tangentDbar (fiberFront Y p.1) p.2 (fiberRead (W p)) := by
  rw [bracket_front, anti_real, anti_imag]
  let a := (2 : ℝ)⁻¹ • fiberRead (W p)
  have he := (fiber_front_derivative hy).2
  exact congrArg₂ (fun x y : BVec m => x + I • y) (he a) (he (I • a))

lemma dbar_sub {g k : BVec m → BVec m} {z : BVec m}
    (hg : DifferentiableAt ℝ g z) (hk : DifferentiableAt ℝ k z) (w : BVec m) :
    tangentDbar g z w - tangentDbar k z w =
      tangentDbar (fun t => g t - k t) z w := by
  have he : fderiv ℝ (fun t => g t - k t) z = fderiv ℝ g z - fderiv ℝ k z :=
    (hg.hasFDerivAt.sub hk.hasFDerivAt).fderiv
  unfold tangentDbar
  rw [he]
  simp only [sub_apply, smul_sub]
  abel

lemma dbar_of_holomorphic {g : BVec m → BVec m} {z : BVec m}
    (hg : DifferentiableAt ℂ g z) (w : BVec m) : tangentDbar g z w = 0 := by
  let L := fderiv ℂ g z
  have hr : HasFDerivAt g (L.restrictScalars ℝ) z := by
    have h := hg.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
    exact h
  unfold tangentDbar
  rw [hr.fderiv]
  let a := (2 : ℝ)⁻¹ • w
  change L a + I • L (I • a) = 0
  rw [map_smul L I a, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]

/-- The Cauchy–Riemann implication, constructing the actual complex derivative. -/
lemma holomorphic_of_dbar {g : BVec m → BVec m} {z : BVec m}
    (hg : DifferentiableAt ℝ g z) (h : ∀ w : BVec m, tangentDbar g z w = 0) :
    DifferentiableAt ℂ g z := by
  let L := fderiv ℝ g z
  have hi (a : BVec m) : L (I • a) = I • L a := by
    have ht := h ((2 : ℝ) • a)
    have he : (2 : ℝ)⁻¹ • ((2 : ℝ) • a) = a := by
      rw [smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul]
    unfold tangentDbar at ht
    rw [he] at ht
    have hk : I • (L a + I • L (I • a)) = I • (0 : BVec m) :=
      congrArg (fun v : BVec m => I • v) ht
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero,
      ← sub_eq_add_neg] at hk
    exact (sub_eq_zero.mp hk).symm
  have hr (r : ℝ) (a : BVec m) : L ((r : ℂ) • a) = (r : ℂ) • L a := by
    have hcast (x : BVec m) : r • x = (r : ℂ) • x :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) r x
    calc
      L ((r : ℂ) • a) = L (r • a) :=
        congrArg (fun x : BVec m => L x) (hcast a).symm
      _ = r • L a := map_smul L r a
      _ = (r : ℂ) • L a := hcast (L a)
  have hc (c : ℂ) (a : BVec m) : L (c • a) = c • L a := by
    rw [scalar_parts c a, scalar_parts c (L a), map_add, hr, hr, hi]
  let K : BVec m →L[ℂ] BVec m :=
    { toFun := fun a => L a
      map_add' := fun a b => map_add L a b
      map_smul' := fun c a => hc c a
      cont := L.continuous }
  refine ⟨K, ?_⟩
  have hd := hg.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
  exact hd

lemma chart_variation (W : AntiField n m) {H : GraphPart n m}
    {T D : TwistPart n m} {b : BVec n → BVec n} {p : TVec n m}
    (hH : SmoothGraph H p) (hT : SmoothTwist T p) (hD : SmoothTwist D p)
    (hb : ContDiffAt ℝ ∞ b p.1) :
    mixed H (T + D) W b p - mixed H T W b p =
      tangentDbar (fiberSection D p.1 (b p.1)) p.2 (fiberRead (W p)) := by
  have hTD : SmoothTwist (T + D) p := fun v => (hT v).add (hD v)
  have hy := lift_smooth hH hTD hb
  have hz := lift_smooth hH hT hb
  have he : (fun z => fiberFront (liftC H (T + D) b) p.1 z -
      fiberFront (liftC H T b) p.1 z) = fiberSection D p.1 (b p.1) := by
    funext z
    exact congrArg (fun a : Tang n m => a.1.2) (lift_difference H T D b (p.1,z))
  unfold mixed
  rw [bracket_dbar W hy, bracket_dbar W hz,
    dbar_sub (fiber_front_derivative hy).1 (fiber_front_derivative hz).1, he]

/- The global data are given in an adapted atlas. The overlap conditions
   below are the real tangent change of coordinates for a graph splitting
   and the vertical tangent change of coordinates for a tensor. They allow
   arbitrary smooth dependence of the fiber coordinates on the base. -/

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]

structure BundleCharts (f : X → S) (ι : Type w) (n m : ℕ) where
  base : ι → OpenPartialHomeomorph S (BVec n)
  coord : ι → OpenPartialHomeomorph X (TVec n m)
  coverX : ∀ x : X, ∃ i : ι, x ∈ (coord i).source
  coverS : ∀ s : S, ∃ i : ι, s ∈ (base i).source
  above : ∀ i x, x ∈ (coord i).source → f x ∈ (base i).source
  project : ∀ i x, x ∈ (coord i).source → (coord i x).1 = base i (f x)
  baseChange : ∀ i j s, s ∈ (base i).source → s ∈ (base j).source →
    DifferentiableAt ℂ (fun t => base j ((base i).symm t)) (base i s)
  totalChange : ∀ i j x, x ∈ (coord i).source → x ∈ (coord j).source →
    ContDiffAt ℝ ∞ (fun t => coord j ((coord i).symm t)) (coord i x)
  fiberChange : ∀ i j x, x ∈ (coord i).source → x ∈ (coord j).source →
    DifferentiableAt ℂ
      (fun z : BVec m => (coord j ((coord i).symm ((coord i x).1,z))).2)
      (coord i x).2

variable {f : X → S} {ι : Type w}

def baseDerivative (C : BundleCharts f ι n m) (i j : ι) (s : S) :
    BVec n →L[ℂ] BVec n :=
  fderiv ℂ (fun t => C.base j ((C.base i).symm t)) (C.base i s)

def totalDerivative (C : BundleCharts f ι n m) (i j : ι) (x : X) :
    TVec n m →L[ℝ] TVec n m :=
  fderiv ℝ (fun t => C.coord j ((C.coord i).symm t)) (C.coord i x)

lemma baseDerivative_self (C : BundleCharts f ι n m) (i : ι) (s : S)
    (hs : s ∈ (C.base i).source) (a : BVec n) :
    baseDerivative C i i s a = a := by
  let e := C.base i
  have ht : e s ∈ e.target := e.map_source hs
  have he : (fun t : BVec n => e (e.symm t)) =ᶠ[𝓝 (e s)] (fun t => t) := by
    filter_upwards [e.open_target.mem_nhds ht] with t h
    exact e.right_inv h
  have hid : HasFDerivAt (fun t : BVec n => t) (ContinuousLinearMap.id ℂ (BVec n))
      (e s) := (ContinuousLinearMap.id ℂ (BVec n)).hasFDerivAt
  exact congrArg (fun L : BVec n →L[ℂ] BVec n => L a)
    (hid.congr_of_eventuallyEq he).fderiv

/-- In adapted coordinates every real splitting has graph (u,H(u)). -/
structure RealSplitting (C : BundleCharts f ι n m) (H : ι → GraphPart n m) : Prop where
  smooth : ∀ i x, x ∈ (C.coord i).source → SmoothGraph (H i) (C.coord i x)
  glue : ∀ i j x, x ∈ (C.coord i).source → x ∈ (C.coord j).source →
    ∀ a : BVec n, totalDerivative C i j x (a,H i (C.coord i x) a) =
      (baseDerivative C i j (f x) a,
        H j (C.coord j x) (baseDerivative C i j (f x) a))

/-- Smooth sections of the pullback holomorphic cotangent tensored with V. -/
structure VerticalTensor (C : BundleCharts f ι n m) (A : ι → TwistPart n m) : Prop where
  smooth : ∀ i x, x ∈ (C.coord i).source → SmoothTwist (A i) (C.coord i x)
  glue : ∀ i j x, x ∈ (C.coord i).source → x ∈ (C.coord j).source →
    ∀ a : BVec n, totalDerivative C i j x ((0 : BVec n),A i (C.coord i x) a) =
      ((0 : BVec n), A j (C.coord j x) (baseDerivative C i j (f x) a))

lemma tensor_add {C : BundleCharts f ι n m} {T D : ι → TwistPart n m}
    (hT : VerticalTensor C T) (hD : VerticalTensor C D) : VerticalTensor C (T + D) := by
  constructor
  · intro i x hx a
    exact (hT.smooth i x hx a).add (hD.smooth i x hx a)
  · intro i j x hi hj a
    change totalDerivative C i j x
        ((0 : BVec n), T i (C.coord i x) a + D i (C.coord i x) a) =
      ((0 : BVec n), T j (C.coord j x) (baseDerivative C i j (f x) a) +
        D j (C.coord j x) (baseDerivative C i j (f x) a))
    rw [graph_sum, map_add, hT.glue i j x hi hj a, hD.glue i j x hi hj a,
      ← graph_sum]

lemma corrected_graph_glues {C : BundleCharts f ι n m}
    {H : ι → GraphPart n m} {A : ι → TwistPart n m}
    (hH : RealSplitting C H) (hA : VerticalTensor C A)
    (i j : ι) (x : X) (hi : x ∈ (C.coord i).source) (hj : x ∈ (C.coord j).source)
    (a : BVec n) :
    totalDerivative C i j x (graphLift (H i) (A i) (C.coord i x) a) =
      graphLift (H j) (A j) (C.coord j x) (baseDerivative C i j (f x) a) := by
  unfold graphLift
  rw [graph_sum, map_add, hH.glue i j x hi hj a, hA.glue i j x hi hj a,
    ← graph_sum]

/-- Vanishing against all local base and vertical test fields. -/
def Vanishes (C : BundleCharts f ι n m) (H : ι → GraphPart n m)
    (A : ι → TwistPart n m) : Prop :=
  ∀ (i : ι) (x : X), x ∈ (C.coord i).source →
    ∀ (b : BVec n → BVec n) (W : AntiField n m),
      ContDiffAt ℝ ∞ b (C.coord i x).1 → FieldSmooth (asTang W) (C.coord i x) →
      mixed (H i) (A i) W b (C.coord i x) = 0

/-- A vector v at s can be given in any base chart i. Its coefficients in
    the chart j of a point of the fiber are obtained by baseDerivative.
    Holomorphicity of the tangent section is complex differentiability of
    its coefficients at every point in the holomorphic fiber charts. -/
def FiberwiseHolomorphic (C : BundleCharts f ι n m) (D : ι → TwistPart n m) : Prop :=
  ∀ (s : S) (i : ι), s ∈ (C.base i).source →
    ∀ (v : BVec n) (j : ι) (x : X), x ∈ (C.coord j).source → f x = s →
      DifferentiableAt ℂ
        (fiberSection (D j) (C.base j s) (baseDerivative C i j s v))
        (C.coord j x).2

/-- The fiberwise bracket difference and the resulting lifting criterion.
    Constant coordinate germs realize arbitrary values of the two test fields. -/
theorem cancellation (C : BundleCharts f ι n m) (H : ι → GraphPart n m)
    (theta D : ι → TwistPart n m) (hH : RealSplitting C H)
    (hT : VerticalTensor C theta) (hD : VerticalTensor C D) :
    (∀ (s : S) (i : ι) (x : X), x ∈ (C.coord i).source → f x = s →
      ∀ (b : BVec n → BVec n) (W : AntiField n m),
        ContDiffAt ℝ ∞ b (C.base i s) → FieldSmooth (asTang W) (C.coord i x) →
        mixed (H i) ((theta + D) i) W b (C.coord i x) -
          mixed (H i) (theta i) W b (C.coord i x) =
          tangentDbar (fiberSection (D i) (C.base i s) (b (C.base i s)))
            (C.coord i x).2 (fiberRead (W (C.coord i x)))) ∧
    (Vanishes C H theta →
      (Vanishes C H (theta + D) ↔ FiberwiseHolomorphic C D)) := by
  constructor
  · intro s i x hx hs b W hb _
    subst s
    rw [← C.project i x hx] at hb ⊢
    exact chart_variation W (hH.smooth i x hx) (hT.smooth i x hx)
      (hD.smooth i x hx) hb
  · intro hold
    constructor
    · intro hnew s i _ v j x hx hs
      subst s
      rw [← C.project j x hx]
      let a := baseDerivative C i j (f x) v
      apply holomorphic_of_dbar (fiber_section_real (hD.smooth j x hx) a)
      intro w
      let b : BVec n → BVec n := fun _ => a
      let W : AntiField n m := fun _ => antiAxis (n := n) w
      have hb : ContDiffAt ℝ ∞ b (C.coord j x).1 := contDiffAt_const
      have hw : FieldSmooth (asTang W) (C.coord j x) :=
        smooth_fixed (antiAxis (n := n) w).1
      have he := chart_variation W (hH.smooth j x hx) (hT.smooth j x hx)
        (hD.smooth j x hx) hb
      have hz : mixed (H j) (theta j + D j) W b (C.coord j x) = 0 :=
        hnew j x hx b W hb hw
      rw [hz, hold j x hx b W hb hw, sub_zero] at he
      exact he.symm
    · intro hhol i x hx b W hb hw
      have hg := hhol (f x) i (C.above i x hx) (b (C.coord i x).1) i x hx rfl
      rw [← C.project i x hx, baseDerivative_self C i (f x) (C.above i x hx)] at hg
      have he := chart_variation W (hH.smooth i x hx) (hT.smooth i x hx)
        (hD.smooth i x hx) hb
      rw [hold i x hx b W hb hw, sub_zero] at he
      exact he.trans (dbar_of_holomorphic hg (fiberRead (W (C.coord i x))))

end NzLean.VariationNonabelianHodgeStructure.CommonTwistBracketVariation

end
