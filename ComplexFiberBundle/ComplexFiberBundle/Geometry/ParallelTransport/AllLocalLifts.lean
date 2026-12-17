import ComplexFiberBundle.Geometry.ParallelTransport.RealBracketCondition

/-!
# Both lifting conditions on all local sections

In real coordinates a complexified vector field is a pair of real fields.
Write j = −i on the base for the (1,0) lift, and j = i for its conjugate.
Every section of the image is represented by (H B, H (j B)), where B is
an arbitrary smooth function of both variables, not just a vector field
from the base. See H_positive. A vertical (0,1) section is (V W, V (J W)).
This module proves that testing against all such sections in the sum of
subbundles is equivalent to the constant-base vertical test. In particular
the derivative terms from B do not have to vanish.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold NNReal
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
namespace ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000
universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}


def horiz (A : OneZeroConnection P) (i : S × Y)
    (B : TotalModel n m → Coord n) (z : TotalModel n m) := H A i (B z) z

theorem lie_variable (A : OneZeroConnection P) (i : S × Y) {z : TotalModel n m}
    (hz : z ∈ (P.chart i).target)
    {B : TotalModel n m → Coord n} (hB : DifferentiableAt ℝ B z)
    (W : TotalModel n m → Coord m) :
    VectorField.lieBracket ℝ (horiz A i B) (V W) z =
      VectorField.lieBracket ℝ (H A i (B z)) (V W) z -
      H A i (fderiv ℝ B z (0, W z)) z := by
  have hs := A.smooth i ((P.chart i).symm z) ((P.chart i).map_target hz)
  rw [(P.chart i).right_inv hz] at hs
  let T : LiftMatrix n m →L[ℝ] ((Coord n × Coord n) →L[ℝ] TotalModel n m) :=
    ContinuousLinearMap.restrictScalarsL ℂ (Coord n × Coord n) (TotalModel n m) ℝ ℝ
  have d := T.hasFDerivAt.comp z (hs.differentiableAt (by simp)).hasFDerivAt
  have d₁ := d.clm_apply ((velocityPair n).hasFDerivAt.comp z hB.hasFDerivAt)
  have d₂ := d.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (velocityPair n (B z)) z)
  let g := T ∘ A.coeff i
  have h : fderiv ℝ (horiz A i B) z (V W z) =
      H A i (fderiv ℝ B z (0, W z)) z + fderiv ℝ (H A i (B z)) z (V W z) := by
    change fderiv ℝ (fun y => g y ((velocityPair n ∘ B) y)) z (V W z) =
      _ + fderiv ℝ (fun y => g y (velocityPair n (B z))) z (V W z)
    unfold g
    rw [d₁.fderiv,d₂.fderiv]
    simp only [add_apply,zero_apply,ContinuousLinearMap.comp_apply,
      map_zero,zero_add]
    rfl
  unfold VectorField.lieBracket
  rw [h]
  change fderiv ℝ (V W) z (H A i (B z) z) - _ = _
  abel

def j0 (n : ℕ) : Coord n →L[ℝ] Coord n :=
  Complex.I • ContinuousLinearMap.id ℝ (Coord n)

theorem j0_sq (n : ℕ) (x : Coord n) : j0 n (j0 n x) = -x := by
  change Complex.I • Complex.I • x = _
  rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul]

theorem vertBracket_neg (A : OneZeroConnection P) (i : S × Y) (z : TotalModel n m)
    (b : Coord n) (W : TotalModel n m → Coord m) :
    vertBracket A i (-b) z W = -vertBracket A i b z W := by
  have e : H A i (-b) = -(H A i b) := funext fun x => map_neg (A.toReal.lift i x) b
  unfold vertBracket VectorField.lieBracket
  rw [e,fderiv_neg]
  simp only [Pi.neg_apply,map_neg,neg_apply,Prod.snd_sub,Prod.snd_neg]
  abel

/-- The complex bilinear Lie bracket of the horizontal section and an
arbitrary vertical (0,1) section, expanded in real and imaginary parts. -/
def bracketPair (A : OneZeroConnection P) (i : S × Y) (j : Coord n →L[ℝ] Coord n)
    (z : TotalModel n m) (B : TotalModel n m → Coord n) (W : TotalModel n m → Coord m) :=
  let X := horiz A i B
  let Y := horiz A i (j ∘ B)
  let U := V W
  let T := V (rotate P i W)
  (VectorField.lieBracket ℝ X U z - VectorField.lieBracket ℝ Y T z,
   VectorField.lieBracket ℝ X T z + VectorField.lieBracket ℝ Y U z)

/-- Membership in the horizontal image plus vertical (0,1) subspace. -/
def inSum (A : OneZeroConnection P) (i : S × Y) (j : Coord n →L[ℝ] Coord n)
    (z : TotalModel n m) (Z : TotalModel n m × TotalModel n m) : Prop :=
  ∃ b : Coord n, ∃ w : Coord m, Z = (H A i b z + (0,w),
      H A i (j b) z + (0,P.J i z w))

def Lifting (A : OneZeroConnection P) (j : Coord n →L[ℝ] Coord n) : Prop :=
  ∀ i, ∀ z ∈ (P.chart i).target,
    ∀ B : TotalModel n m → Coord n, ∀ W : TotalModel n m → Coord m,
      ContDiffAt ℝ ∞ B z → ContDiffAt ℝ ∞ W z →
      inSum A i j z (bracketPair A i j z B W)

theorem slice_iff (A : OneZeroConnection P) (i : S × Y) (j : Coord n →L[ℝ] Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target) (b : Coord n) (x y : Coord m) :
    inSum A i j z (H A i b z + (0,x), H A i (j b) z + (0,y)) ↔ y = P.J i z x := by
  constructor
  · rintro ⟨c,w,h⟩
    have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    have eq : b = c := by
      simpa only [Prod.fst_add, H_base A i _ z hz, add_zero] using congrArg Prod.fst e
    subst c
    have eq' := congrArg Prod.snd (add_left_cancel e)
    have ey := congrArg Prod.snd (add_left_cancel f)
    exact ey.trans (congrArg (P.J i z) eq'.symm)
  · rintro rfl
    exact ⟨b,x,rfl⟩

theorem vertical_lie (A : OneZeroConnection P) (i : S × Y) (b : Coord n) {z : TotalModel n m}
    (hz : z ∈ (P.chart i).target) {W : TotalModel n m → Coord m} (hW : DifferentiableAt ℝ W z) :
    VectorField.lieBracket ℝ (H A i b) (V W) z = (0,vertBracket A i b z W) := by
  unfold vertBracket
  rw [lie_formula A i b hz hW]


theorem pointwise_iff (A : OneZeroConnection P) (i : S × Y) (j : Coord n →L[ℝ] Coord n)
    (hj : ∀ b, j (j b) = -b) {z : TotalModel n m} (hz : z ∈ (P.chart i).target)
    {B : TotalModel n m → Coord n} (hB : DifferentiableAt ℝ B z)
    {W : TotalModel n m → Coord m} (hW : DifferentiableAt ℝ W z) :
    inSum A i j z (bracketPair A i j z B W) ↔
      vertBracket A i (B z) z (rotate P i W) + vertBracket A i (j (B z)) z W =
      P.J i z (vertBracket A i (B z) z W - vertBracket A i (j (B z)) z (rotate P i W)) := by
  let T := rotate P i W
  have hT : DifferentiableAt ℝ T z :=
    ((P.smooth_J i z hz).differentiableAt (by simp)).clm_apply hW
  have hJ := j.hasFDerivAt.comp z hB.hasFDerivAt
  let a := fderiv ℝ B z (0,W z)
  let b := fderiv ℝ B z (0,T z)
  let u := j b - a
  have ju : j u = -b - j a := by rw [show u = j b - a from rfl,map_sub,hj]
  have real :
      VectorField.lieBracket ℝ (horiz A i B) (V W) z -
      VectorField.lieBracket ℝ (horiz A i (j ∘ B)) (V T) z =
      H A i u z + (0,vertBracket A i (B z) z W - vertBracket A i (j (B z)) z T) := by
    rw [lie_variable A i hz hB,lie_variable A i hz hJ.differentiableAt,
      vertical_lie A i _ hz hW,vertical_lie A i _ hz hT,hJ.fderiv]
    change _ - H A i a z - ((0,vertBracket A i (j (B z)) z T) - H A i (j b) z) = _
    rw [show H A i u z = H A i (j b) z - H A i a z from map_sub (A.toReal.lift i z) _ _]
    rw [show ∀ v w : Coord m, ((0 : Coord n),v-w) = (0,v) - (0,w) from
      fun _ _ => Prod.ext (sub_self _).symm rfl]
    abel
  have imag :
      VectorField.lieBracket ℝ (horiz A i B) (V T) z +
      VectorField.lieBracket ℝ (horiz A i (j ∘ B)) (V W) z =
      H A i (j u) z + (0,vertBracket A i (B z) z T + vertBracket A i (j (B z)) z W) := by
    rw [lie_variable A i hz hB,lie_variable A i hz hJ.differentiableAt,
      vertical_lie A i _ hz hT,vertical_lie A i _ hz hW,hJ.fderiv]
    change _ - H A i b z + ((0,vertBracket A i (j (B z)) z W) - H A i (j a) z) = _
    rw [ju,show H A i (-b - j a) z = -H A i b z - H A i (j a) z by
      unfold H; rw [map_sub,map_neg]]
    rw [show ∀ v w : Coord m, ((0 : Coord n),v+w) = (0,v) + (0,w) from
      fun _ _ => Prod.ext (add_zero _).symm rfl]
    abel
  unfold bracketPair
  dsimp only
  rw [real,imag]
  exact slice_iff A i j hz u _ _

theorem lifting_iff (A : OneZeroConnection P) (j : Coord n →L[ℝ] Coord n)
    (hj : ∀ b, j (j b) = -b) :
    Lifting A j ↔
    ∀ i, ∀ z ∈ (P.chart i).target, ∀ b : Coord n, ∀ W : TotalModel n m → Coord m,
      ContDiffAt ℝ ∞ W z →
      vertBracket A i b z (rotate P i W) + vertBracket A i (j b) z W =
        P.J i z (vertBracket A i b z W - vertBracket A i (j b) z (rotate P i W)) := by
  constructor
  · intro h i z hz b W hW
    exact (pointwise_iff A i j hj hz (B := fun _ => b)
      (differentiableAt_const b) (hW.differentiableAt (by simp))).mp
      (h i z hz _ W contDiffAt_const hW)
  intro h i z hz B W hB hW
  exact (pointwise_iff A i j hj hz (hB.differentiableAt (by simp))
    (hW.differentiableAt (by simp))).mpr (h i z hz (B z) W hW)

theorem relative_iff (A : OneZeroConnection P) :
    Lifting A (-(j0 n)) ↔ RelativelyHolomorphic A := by
  have sj : ∀ b, (-j0 n) ((-j0 n) b) = -b := by
    intro b
    rw [neg_apply,neg_apply,map_neg,neg_neg,j0_sq]
  rw [lifting_iff A _ sj]
  unfold RelativelyHolomorphic
  simp only [neg_apply,vertBracket_neg,sub_neg_eq_add,
    ← sub_eq_add_neg]
  rfl

theorem mixed_iff (A : OneZeroConnection P) :
    Lifting A (j0 n) ↔ MixedRelativelyHolomorphic A :=
  lifting_iff A _ (j0_sq n)

/-- Both section conditions are exactly the vanishing of the tensor
J′ + J A − A J in every smooth real product chart. -/
theorem section_criterion (A : OneZeroConnection P) :
    Lifting A (-(j0 n)) ∧ Lifting A (j0 n) ↔ PreservesVerticalJ A := by
  rw [relative_iff,mixed_iff,bracket_iff]


end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
