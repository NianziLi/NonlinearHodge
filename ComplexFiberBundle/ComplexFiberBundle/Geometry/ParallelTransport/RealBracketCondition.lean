import ComplexFiberBundle.Geometry.ParallelTransport.IntrinsicVariation
import Mathlib.Analysis.Calculus.VectorField

/-!
# The two relative holomorphicity conditions

Use the intrinsic lifting conditions in Li–Sheng, lines 469–471,
536–547 and 624–654. The horizontal lifts of the constant real base
fields b and ib are H b and H (i • b). The two doubled complex lifts are
their combinations H b ∓ i H (i • b), see H_positive. The vertical fields
W + i JW generate the vertical (0,1) bundle, since J² = −id. Testing
against these generators suffices: the terms involving derivatives of
scalar coefficients in a bracket of multiples are themselves multiples
of the generators, hence lie in the prescribed sum of subbundles.
The horizontal base components are constant, so these tested brackets
are vertical. Membership in the sum then reduces to type (0,1).

Expanding both brackets with the real Lie bracket and adding and
subtracting the two identities gives exactly the vanishing Lie
derivative of J. The calculation uses the actual differential of J.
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

def H (A : OneZeroConnection P) (i : S × Y) (b : Coord n) (z : TotalModel n m) :=
  A.toReal.lift i z b

theorem H_positive (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) :
    doubledParts (positive (A.coeff i z) b) = (H A i b z,-H A i (Complex.I • b) z) := by
  change _ = (realBlock _ b, -realBlock _ (Complex.I • b))
  rw [realBlock_apply,realBlock_apply,positive_smul]
  simp only [doubledParts,Complex.star_def,Complex.conj_I,neg_smul,neg_add_rev,
    neg_neg,sub_eq_add_neg,smul_add,smul_neg]

theorem H_smooth (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) (hz : z ∈ (P.chart i).target) : ContDiffAt ℝ ∞ (H A i b) z := by
  have hs := A.smooth i ((P.chart i).symm z) ((P.chart i).map_target hz)
  rw [(P.chart i).right_inv hz] at hs
  let T : LiftMatrix n m →L[ℝ] ((Coord n × Coord n) →L[ℝ] TotalModel n m) :=
    ContinuousLinearMap.restrictScalarsL ℂ (Coord n × Coord n) (TotalModel n m) ℝ ℝ
  exact ((T.contDiff.contDiffAt.comp z hs).clm_apply
    (contDiffAt_const (c := velocityPair n b)))

theorem projection_real (P : ComplexBundle n m Y f) (i : S × Y) (x : X)
    (hi : x ∈ (P.chart i).source) :
    P.projectionD i x = ContinuousLinearMap.fst ℝ (Coord n) (Coord m) := by
  unfold ComplexBundle.projectionD
  have eq : (fun z => chartAt (Coord n) i.1 (f ((P.chart i).symm z))) =ᶠ[𝓝 (P.chart i x)]
      (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)) := by
    filter_upwards [(P.chart i).open_target.mem_nhds ((P.chart i).map_source hi)] with z hz
    have e := P.chart_eq i _ ((P.chart i).map_target hz)
    rw [(P.chart i).right_inv hz] at e
    exact (congrArg Prod.fst e).symm
  rw [eq.fderiv_eq]
  exact ContinuousLinearMap.fderiv _

theorem H_base (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) (hz : z ∈ (P.chart i).target) : (H A i b z).1 = b := by
  have hp := A.toReal.projects i ((P.chart i).symm z) ((P.chart i).map_target hz) b
  rw [projection_real P i _ ((P.chart i).map_target hz), (P.chart i).right_inv hz] at hp
  exact hp

def fiberLin (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) : Coord m →L[ℝ] Coord m :=
  fderiv ℝ (fun y => (H A i b (z.1,y)).2) z.2

def rate (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) : Coord m →L[ℝ] Coord m :=
  fderiv ℝ (P.J i) z (H A i b z)

theorem vertical_dH (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target) (v : Coord m) :
    fderiv ℝ (H A i b) z (0,v) = (0, fiberLin A i b z v) := by
  let U := H A i b
  have d : HasFDerivAt U (fderiv ℝ U z) z :=
    ((H_smooth A i b z hz).differentiableAt (by simp)).hasFDerivAt
  have h₀ : HasFDerivAt (𝕜 := ℝ) (fun x => (U x).1) 0 z := by
    apply (hasFDerivAt_const (𝕜 := ℝ) b z).congr_of_eventuallyEq
    filter_upwards [(P.chart i).open_target.mem_nhds hz] with x hx
    exact H_base A i b x hx
  have h₁ := d.fst
  let V := (0 : Coord m →L[ℝ] Coord n).prod (ContinuousLinearMap.id ℝ (Coord m))
  have s : HasFDerivAt (fun y => (z.1,y)) V z.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id _)
  have h₂ := d.snd.comp z.2 s
  apply Prod.ext
  · exact DFunLike.congr_fun (h₁.unique h₀) (0,v)
  · exact DFunLike.congr_fun h₂.fderiv.symm v

/-- A general vertical section W in real product coordinates. -/
def V (W : TotalModel n m → Coord m) (z : TotalModel n m) : TotalModel n m := (0,W z)

def vertBracket (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) (W : TotalModel n m → Coord m) : Coord m :=
  (VectorField.lieBracket ℝ (H A i b) (V W) z).2

theorem lie_formula (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target)
    {W : TotalModel n m → Coord m} (hW : DifferentiableAt ℝ W z) :
    VectorField.lieBracket ℝ (H A i b) (V W) z =
      (0, fderiv ℝ W z (H A i b z) - fiberLin A i b z (W z)) := by
  have hV := (hasFDerivAt_const (𝕜 := ℝ) (0 : Coord n) z).prodMk hW.hasFDerivAt
  unfold VectorField.lieBracket V
  rw [hV.fderiv,vertical_dH A i b hz]
  exact Prod.ext (sub_self _) rfl

def rotate (P : ComplexBundle n m Y f) (i : S × Y)
    (W : TotalModel n m → Coord m) (z : TotalModel n m) := P.J i z (W z)

def defect (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) (v : Coord m) :=
  rate A i b z v + P.J i z (fiberLin A i b z v) - fiberLin A i b z (P.J i z v)

theorem bracket_defect (A : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target)
    {W : TotalModel n m → Coord m} (hW : DifferentiableAt ℝ W z) :
    vertBracket A i b z (rotate P i W) - P.J i z (vertBracket A i b z W) =
      defect A i b z (W z) := by
  have hj := ((P.smooth_J i z hz).differentiableAt (by simp)).hasFDerivAt
  have hd := hj.clm_apply hW.hasFDerivAt
  unfold vertBracket
  rw [lie_formula A i b hz (W := rotate P i W) hd.differentiableAt,lie_formula A i b hz hW]
  unfold rotate
  rw [hd.fderiv]
  change (P.J i z (fderiv ℝ W z (H A i b z)) + rate A i b z (W z) -
    fiberLin A i b z (P.J i z (W z))) -
    P.J i z (fderiv ℝ W z (H A i b z) - fiberLin A i b z (W z)) = _
  unfold defect
  rw [map_sub]
  abel

/-- Bracket test for [H_b - i H_(ib), W + i JW] to be vertical of
type (0,1). These are generators over local smooth complex functions.
The horizontal sign is fixed by H_positive. The base part vanishes
by lie_formula. A factor of two has no effect on the test. -/
def RelativelyHolomorphic (A : OneZeroConnection P) : Prop :=
  ∀ i, ∀ z ∈ (P.chart i).target, ∀ b : Coord n, ∀ W : TotalModel n m → Coord m,
    ContDiffAt ℝ ∞ W z →
    vertBracket A i b z (rotate P i W) - vertBracket A i (Complex.I • b) z W =
      P.J i z (vertBracket A i b z W + vertBracket A i (Complex.I • b) z (rotate P i W))

/-- The conjugate lift is H_b + i H_(ib), with the same vertical test. -/
def MixedRelativelyHolomorphic (A : OneZeroConnection P) : Prop :=
  ∀ i, ∀ z ∈ (P.chart i).target, ∀ b : Coord n, ∀ W : TotalModel n m → Coord m,
    ContDiffAt ℝ ∞ W z →
    vertBracket A i b z (rotate P i W) + vertBracket A i (Complex.I • b) z W =
      P.J i z (vertBracket A i b z W - vertBracket A i (Complex.I • b) z (rotate P i W))

def PreservesVerticalJ (A : OneZeroConnection P) : Prop :=
  ∀ i, ∀ z ∈ (P.chart i).target, ∀ b v, defect A i b z v = 0

theorem bracket_iff (A : OneZeroConnection P) :
    RelativelyHolomorphic A ∧ MixedRelativelyHolomorphic A ↔ PreservesVerticalJ A := by
  constructor
  · rintro ⟨hp,hq⟩ i z hz b v
    let W : TotalModel n m → Coord m := fun _ => v
    have hW : ContDiffAt ℝ ∞ W z := contDiffAt_const
    have he := congrArg₂ (· + ·) (hp i z hz b W hW) (hq i z hz b W hW)
    rw [map_add,map_sub,sub_add_add_cancel,add_add_sub_cancel] at he
    rw [← bracket_defect A i b hz (hW.differentiableAt (by simp))]
    apply sub_eq_zero.mpr
    apply smul_right_injective (Coord m) (two_ne_zero' ℝ)
    simpa only [two_smul] using he
  · intro h
    have e (i : S × Y) (z) (hz : z ∈ (P.chart i).target) b W (hW : ContDiffAt ℝ ∞ W z) :
        vertBracket A i b z (rotate P i W) = P.J i z (vertBracket A i b z W) :=
      sub_eq_zero.mp ((bracket_defect A i b hz
        (hW.differentiableAt (by simp))).trans (h i z hz b (W z)))
    constructor
    · intro i z hz b W hW
      rw [e i z hz b W hW,e i z hz _ W hW,map_add,P.square_J i z hz,sub_eq_add_neg]
    · intro i z hz b W hW
      rw [e i z hz b W hW,e i z hz _ W hW,map_sub,P.square_J i z hz,sub_neg_eq_add]

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
