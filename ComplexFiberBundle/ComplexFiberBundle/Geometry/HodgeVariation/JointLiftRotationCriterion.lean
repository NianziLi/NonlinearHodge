import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultDifferenceOfLifts
import ComplexFiberBundle.Geometry.Twisting.RealConjugateTwist

/-
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, proof of Proposition 6.25, line 2761.

The comparison works for every smooth real splitting L, hence in
particular for the isomonodromic splitting of the joint fibration.
The base tangent is written in its model F. Lemma 6.22 uses toConj v
for v^(0,1) and the pair (u,0) for the class of u^(1,0).
-/

noncomputable section

namespace NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion

open NonlinearHodge.PaperGeometry.ComplexConnections (canonicalDolbeault toConj)
open NzLean.VariationNonabelianHodgeStructure.LiftComparison (modelProjection RealConnection lemma622)
open NzLean.VariationNonabelianHodgeStructure.Lemma623 (part10 barJReal)
open scoped Manifold ContDiff

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

/-- The real vertical tangent of a complex tangent projection. -/
abbrev vertical (p : E →ₗ[ℂ] F) : Submodule ℝ E :=
  LinearMap.ker (p.restrictScalars ℝ)

private lemma mapReal (p : E →ₗ[ℂ] F) (r : ℝ) (w : E) :
    p (r • w) = r • p w :=
  map_smul (p.restrictScalars ℝ) r w

private lemma rotateReal (r : ℝ) (w : E) :
    Complex.I • (r • w) = r • (Complex.I • w) :=
  mapReal (Complex.I • (LinearMap.id : E →ₗ[ℂ] E)) r w

/-- The first lift in Lemma 6.22. -/
private def firstMap (L : F →ₗ[ℝ] E) : F →ₗ[ℝ] E where
  toFun v := (2 : ℝ)⁻¹ • (L v - Complex.I • L (Complex.I • v))
  map_add' := by
    intro v w
    rw [map_add L, smul_add Complex.I, map_add L, smul_add Complex.I,
      add_sub_add_comm, smul_add]
  map_smul' := by
    intro r v
    change (2 : ℝ)⁻¹ • (L (r • v) - Complex.I • L (Complex.I • (r • v))) =
      r • ((2 : ℝ)⁻¹ • (L v - Complex.I • L (Complex.I • v)))
    rw [rotateReal r v, map_smul L, map_smul L,
      rotateReal r (L (Complex.I • v)), ← smul_sub,
      smul_comm ((2 : ℝ)⁻¹) r]

private lemma firstMap_splits (p : E →ₗ[ℂ] F) (L : F →ₗ[ℝ] E)
    (h : ∀ w : F, p (L w) = w) (v : F) :
    p (firstMap L v) = v := by
  change p ((2 : ℝ)⁻¹ • (L v - Complex.I • L (Complex.I • v))) = v
  rw [mapReal p, map_sub p, map_smul p, h v, h (Complex.I • v),
    smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℝ v, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

private lemma rotated_mem (p : E →ₗ[ℂ] F) (L : F →ₗ[ℝ] E)
    (h : ∀ w : F, p (L w) = w) (v : F) :
    (2 : ℝ)⁻¹ • (L v + Complex.I • L (Complex.I • v)) ∈ vertical p := by
  change p ((2 : ℝ)⁻¹ • (L v + Complex.I • L (Complex.I • v))) = 0
  rw [mapReal p, map_add p, map_smul p, h v, h (Complex.I • v),
    smul_smul, Complex.I_mul_I, neg_one_smul]
  simp

variable {X S : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [mX : IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace S] [ChartedSpace F S] [mS : IsManifold 𝓘(ℂ,F) ∞ S]

/-- Smoothness of the averaged lift follows in the same bundle charts
as the original connection, since the two chart differentials commute
with multiplication by i. -/
private def firstConnection {f : X → S}
    (L : RealConnection (E := E) (B := F) f) :
    RealConnection (E := E) (B := F) f where
  lift x := ⟨firstMap (L.lift x).val,
    firstMap_splits (modelProjection (E := E) (B := F) f x)
      (L.lift x).val (L.lift x).property⟩
  smooth := by
    intro a b
    let u := chartAt E a
    let w := chartAt F b
    let W : Set (E × F) :=
      {t | t.1 ∈ u.target ∧ f (u.symm t.1) ∈ w.source}
    let P : X → E →ₗ[ℂ] E := fun x =>
      modelProjection (E := E) (B := E) (fun y : X => u y) x
    let Q : X → F →ₗ[ℂ] F := fun x =>
      modelProjection (E := F) (B := F) (fun z : F => w.symm z) (w (f x))
    let G : E × F → E := fun t =>
      let x := u.symm t.1
      P x ((L.lift x).val (Q x t.2))
    let T : E × F → E × F := fun t => (t.1, Complex.I • t.2)
    let G' : E × F → E := fun t =>
      let x := u.symm t.1
      P x (firstMap (L.lift x).val (Q x t.2))
    have hG : ContDiffOn ℝ ∞ G W := L.smooth a b
    have hc : ContDiff ℝ ∞ (fun _ : E × F => Complex.I) := contDiff_const
    have hfst : ContDiff ℝ ∞ (fun t : E × F => t.1) := contDiff_fst
    have hsnd : ContDiff ℝ ∞ (fun t : E × F => t.2) := contDiff_snd
    have hT : ContDiff ℝ ∞ T := hfst.prodMk (hc.smul hsnd)
    have hW : Set.MapsTo T W W := by
      intro t ht
      exact ht
    have hGT : ContDiffOn ℝ ∞ (fun t => G (T t)) W :=
      hG.comp hT.contDiffOn hW
    have hhalf : ContDiffOn ℝ ∞ (fun _ : E × F => (2 : ℝ)⁻¹) W :=
      contDiff_const.contDiffOn
    have hform : G' = fun t : E × F =>
        (2 : ℝ)⁻¹ • (G t - Complex.I • G (T t)) := by
      funext t
      let x := u.symm t.1
      let m := (L.lift x).val
      change P x ((2 : ℝ)⁻¹ • (m (Q x t.2) -
          Complex.I • m (Complex.I • Q x t.2))) =
        (2 : ℝ)⁻¹ • (P x (m (Q x t.2)) -
          Complex.I • P x (m (Q x (Complex.I • t.2))))
      rw [mapReal (P x), map_sub (P x), map_smul (P x), map_smul (Q x)]
    change ContDiffOn ℝ ∞ G' W
    rw [hform]
    exact hhalf.smul (hG.sub (hc.contDiffOn.smul hGT))

section Fiber

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {K : ModelWithCorners ℝ V H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold K ∞ Y]

/-- Recover the real coordinate of a vector in the image of the actual
(1,0) map of Lemma 6.23. This converts its complexification convention
to the split coordinates of Lemma 6.22. -/
def realCoordinate (B : Lemma61.ComplexStructure K Y) (y : Y)
    (z : Set.range (fun w : TangentSpace K y => (part10 B y w).val)) :
    TangentSpace K y :=
  Classical.choose (show ∃ w : TangentSpace K y,
    (part10 B y w).val = z.val from z.property)

theorem realCoordinate_spec (B : Lemma61.ComplexStructure K Y) (y : Y)
    (z : Set.range (fun w : TangentSpace K y => (part10 B y w).val)) :
    (part10 B y (realCoordinate B y z)).val = z.val :=
  Classical.choose_spec (show ∃ w : TangentSpace K y,
    (part10 B y w).val = z.val from z.property)

/-- Lemma 6.23 gives the required image membership without imposing
any condition on the vertical vector t. -/
theorem barImage_mem (A B C : Lemma61.ComplexStructure K Y)
    (hC : ∀ (p : Y) (w : TangentSpace K p), C.J p w = A.J p (B.J p w))
    (y : Y) (t : TangentSpace K y) :
    Lemma61.complexify (A.J y) (Lemma61.bar (part10 B y t).val) ∈
      Set.range (fun w : TangentSpace K y => (part10 B y w).val) :=
  ⟨A.J y t, (barJReal A B C hC y (A.J y t) t).mp rfl⟩

private lemma rotatedComparison (A B C : Lemma61.ComplexStructure K Y)
    (hC : ∀ (p : Y) (w : TangentSpace K p), C.J p w = A.J p (B.J p w))
    (y : Y) (u t : TangentSpace K y) :
    A.J y u = B.J y t ↔
      u = B.J y (realCoordinate B y
        ⟨Lemma61.complexify (A.J y) (Lemma61.bar (part10 B y t).val),
          barImage_mem A B C hC y t⟩) := by
  let R (w : TangentSpace K y) : TangentSpace K y :=
    realCoordinate B y
      ⟨Lemma61.complexify (A.J y) (Lemma61.bar (part10 B y w).val),
        barImage_mem A B C hC y w⟩
  -- The reverse implication of Lemma 6.23 determines the coordinate
  -- uniquely, independently of the witness used to recover it.
  have hr (w : TangentSpace K y) : R w = A.J y w := by
    apply (barJReal A B C hC y (R w) w).mpr
    exact realCoordinate_spec B y
      ⟨Lemma61.complexify (A.J y) (Lemma61.bar (part10 B y w).val),
        barImage_mem A B C hC y w⟩
  have undo (z : TangentSpace K y) :
      A.J y z = B.J y t ↔ z = A.J y (-(B.J y t)) := by
    constructor
    · intro hz
      rw [← hz, map_neg, A.square y z, neg_neg]
    · intro hz
      rw [hz, A.square y (-(B.J y t)), neg_neg]
  -- In real coordinates multiplication by i on (1,0) vectors is B.
  -- This is the positive sign obtained by conjugating the factor -i
  -- in the (1,0) part of -Bt.
  have twist : R (-(B.J y t)) = B.J y (R t) := by
    rw [hr (-(B.J y t)), hr t]
    symm
    apply (undo (B.J y (A.J y t))).mp
    have hCB : A.J y t = -(C.J y (B.J y t)) := by
      rw [hC y (B.J y t), B.square y t, map_neg, neg_neg]
    rw [← hC y (A.J y t), hCB, map_neg, C.square y (B.J y t), neg_neg]
  change A.J y u = B.J y t ↔ u = B.J y (R t)
  rw [undo u, ← hr (-(B.J y t)), twist]

end Fiber

/- The hypercomplex structures are on the actual fiber over j. The
coordinate identification e writes its tangent space as ker(df), and
hB expresses precisely B = I restricted to the vertical tangent.
The displayed pair on the right is i A_C(conjugate(t_B^(1,0))) in
the Dolbeault quotient, using the real coordinate justified above. -/
include mX mS in
theorem dolbeault_iff (f : X → S)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f)
    (L : RealConnection (E := E) (B := F) f) (j : S)
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {K : ModelWithCorners ℝ V H}
    [ChartedSpace H {z : X // f z = j}]
    [IsManifold K ∞ {z : X // f z = j}]
    (A B C : Lemma61.ComplexStructure K {z : X // f z = j})
    (hC : ∀ (y : {z : X // f z = j}) (w : TangentSpace K y),
      C.J y w = A.J y (B.J y w))
    (x : {z : X // f z = j})
    (e : TangentSpace K x ≃ₗ[ℝ]
      vertical (modelProjection (E := E) (B := F) f x.val))
    (hB : ∀ w : TangentSpace K x,
      (e (B.J x w)).val = Complex.I • (e w).val)
    (v : F) :
    let p := modelProjection (E := E) (B := F) f x.val
    let U := (2 : ℝ)⁻¹ • ((L.lift x.val).val v +
      Complex.I • (L.lift x.val).val (Complex.I • v))
    let d := ((L.dbar x.val).val - (canonicalDolbeault p).val) (toConj v)
    ∃ hU : U ∈ vertical p,
      d = (U, 0) ∧
      ∀ t : vertical p,
        A.J x (e.symm ⟨U, hU⟩) = B.J x (e.symm t) ↔
          d = (Complex.I • (e (realCoordinate B x
            ⟨Lemma61.complexify (A.J x)
                (Lemma61.bar (part10 B x (e.symm t)).val),
              barImage_mem A B C hC x (e.symm t)⟩)).val, 0) := by
  intro p U d
  have hU : U ∈ vertical p :=
    rotated_mem p (L.lift x.val).val (L.lift x.val).property v
  have hd : d = (U, 0) :=
    (lemma622 (E := E) (B := F) f hf (firstConnection L) L
      (fun _ _ => rfl)).2.2 x.val v
  rw [hd]
  refine ⟨hU, rfl, ?_⟩
  intro t
  rw [rotatedComparison A B C hC x (e.symm ⟨U, hU⟩) (e.symm t), ← hB]
  constructor
  · intro h
    have h' := congrArg e h
    rw [e.apply_symm_apply] at h'
    exact Prod.ext (congrArg Subtype.val h') rfl
  · intro h
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (congrArg Prod.fst h)

end NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion

end