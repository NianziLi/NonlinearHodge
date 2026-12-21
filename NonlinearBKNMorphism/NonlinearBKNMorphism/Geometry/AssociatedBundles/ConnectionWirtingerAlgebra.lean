import NonlinearBKNMorphism.Geometry.AssociatedBundles.AdjointSheafAction
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.RelativeLiftingTorsors
import NonlinearBKNMorphism.Geometry.AssociatedBundles.AssociatedActionOnOneForms
import NonlinearBKNMorphism.Geometry.AssociatedBundles.LiftEffectivePrincipalConnections
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv 2602.13838v3, Associated bundles, Lemma 2.31,
source line 1009, lem:affine_map_associated.

Principal forms use the smooth principal frames of Lemma 2.28.
The associated fiber is glued using the changes of these frames.
The two vertical entries of a full lift have opposite complex types
before conjugation. We check the lifting condition independently on
the real diagonal of the induced operator.

The effective group is the image of the action. Smooth local lifts
present its quotient smooth structure. We identify its infinitesimal
kernel by curves in the group kernel and compare the resulting
connection law with every smooth presentation of the quotient.
-/

noncomputable section

open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.AssociatedCharts231

universe u v w

section LiftingFormula

variable {U V : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

def onSum (r : U → V × Conj V) (p : U × Conj U) : V × Conj U :=
  ((r p.1).1 + unbarVector (r (unbarVector p.2)).2,p.2)

variable {X B : Type v} [TopologicalSpace X] [TopologicalSpace B]
  {ι κ : Type w} {f : X → B} (Z : C219.Atlas f U V ι κ)

theorem onSum219 (p : Z.RHLC) (x : Z.Point) (b : U) (d : Conj U) :
    ((Z.induced p).val x).val (b,d) = onSum (fun v => (p.val x).val v) (b,d) :=
  Z.induced_apply p x b d

/-- The two holomorphic tests of Corollary 2.19, with the other entry
required to be smooth and glued. -/
theorem tests219 (a : Z.Matrices) :
    Z.Admissible a ↔
      (Z.Good Z.shift10 (Z.read10 a) ∧ Z.SmoothGlued Z.shift01 (Z.read01 a)) ∧
      (Z.SmoothGlued Z.shift10 (Z.read10 a) ∧ Z.Good Z.shift01 (Z.read01 a)) := by
  constructor
  · intro h
    exact ⟨⟨h.1,Z.dropHol h.2⟩,⟨Z.dropHol h.1,h.2⟩⟩
  · intro h
    exact ⟨h.1.1,h.2.2⟩

end LiftingFormula

section Affine

variable {X : Type u} {Z : Type v} {R : Type w}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]

/-- The scalar coordinate multiplies the inhomogeneous term of the
connection transformation law. -/
abbrev Points (M : Submodule ℂ (ℂ × X)) := {a : X // ((1 : ℂ),a) ∈ M}

def Directions (M : Submodule ℂ (ℂ × X)) : Submodule ℂ X :=
  M.comap (LinearMap.inr ℂ ℂ X)

variable {M : Submodule ℂ (ℂ × X)} {N : Submodule ℂ (ℂ × Z)}
  {F : X →ₗ[ℂ] Z}

def translate (a : Points M) (d : Directions M) : Points M :=
  ⟨a.val + d.val,by
    have e := M.add_mem a.property (show ((0 : ℂ),d.val) ∈ M from d.property)
    change ((1 : ℂ) + 0,a.val + d.val) ∈ M at e
    rw [add_zero] at e
    exact e⟩

def difference (a b : Points M) : Directions M :=
  ⟨a.val - b.val,by
    have e := M.sub_mem a.property b.property
    change ((1 : ℂ) - 1,a.val - b.val) ∈ M at e
    rw [sub_self] at e
    exact e⟩

theorem translateZero (a : Points M) : translate a 0 = a := by
  apply Subtype.ext
  change a.val + (0 : X) = a.val
  exact add_zero _

theorem translateAdd (a : Points M) (d c : Directions M) :
    translate a (d + c) = translate (translate a c) d := by
  apply Subtype.ext
  change a.val + (d.val + c.val) = a.val + c.val + d.val
  abel

theorem uniqueDifference (a b : Points M) :
    ∃! d : Directions M, translate a d = b := by
  refine ⟨difference b a,?_,?_⟩
  · apply Subtype.ext
    change a.val + (b.val - a.val) = b.val
    abel
  · intro d hd
    have e : a.val + d.val = b.val := congrArg Subtype.val hd
    apply Subtype.ext
    change d.val = b.val - a.val
    rw [← e]
    abel

def Carries (M : Submodule ℂ (ℂ × X)) (N : Submodule ℂ (ℂ × Z))
    (F : X →ₗ[ℂ] Z) : Prop :=
  ∀ (c : ℂ) (a : X), (c,a) ∈ M → (c,F a) ∈ N

def pushPoint (hf : Carries M N F) (a : Points M) : Points N :=
  ⟨F a.val,hf 1 a.val a.property⟩

def pushDirection (hf : Carries M N F) : Directions M →ₗ[ℂ] Directions N where
  toFun d := ⟨F d.val,hf 0 d.val d.property⟩
  map_add' a b := Subtype.ext (map_add F a.val b.val)
  map_smul' z a := Subtype.ext (map_smul F z a.val)

theorem pushTranslate (hf : Carries M N F) (a : Points M) (d : Directions M) :
    pushPoint hf (translate a d) = translate (pushPoint hf a) (pushDirection hf d) :=
  Subtype.ext (map_add F a.val d.val)

def shift (e : Points M ≃ R) (p : R) (d : Directions M) : R :=
  e (translate (e.symm p) d)

theorem shiftZero (e : Points M ≃ R) (p : R) : shift e p 0 = p := by
  unfold shift
  rw [translateZero,Equiv.apply_symm_apply]

theorem shiftAdd (e : Points M ≃ R) (p : R) (d c : Directions M) :
    shift e p (d + c) = shift e (shift e p c) d := by
  unfold shift
  rw [Equiv.symm_apply_apply,translateAdd]

theorem uniqueShift (e : Points M ≃ R) (p q : R) :
    ∃! d : Directions M, shift e p d = q := by
  obtain ⟨d,hd,hu⟩ := uniqueDifference (e.symm p) (e.symm q)
  refine ⟨d,?_,?_⟩
  · exact (congrArg e hd).trans (e.apply_symm_apply q)
  · intro c hc
    change e (translate (e.symm p) c) = q at hc
    exact hu c (e.injective (hc.trans (e.apply_symm_apply q).symm))

theorem pushShift (hf : Carries M N F) (e : Points N ≃ R)
    (a : Points M) (d : Directions M) :
    e (pushPoint hf (translate a d)) =
      shift e (e (pushPoint hf a)) (pushDirection hf d) := by
  unfold shift
  rw [Equiv.symm_apply_apply]
  exact congrArg e (pushTranslate hf a d)

end Affine

section Wirtinger

abbrev Table (I U V : Type u) := I → I → U → V

variable {I U V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def coeffMap (L : V →ₗ[ℂ] W) : Table I U V →ₗ[ℂ] Table I U W where
  toFun a i s b := L (a i s b)
  map_add' a d := by
    funext i s b
    exact map_add L (a i s b) (d i s b)
  map_smul' z a := by
    funext i s b
    exact map_smul L z (a i s b)

theorem coeffMap_apply (L : V →ₗ[ℂ] W) (a : Table I U V) (i s : I) (b : U) :
    coeffMap L a i s b = L (a i s b) := rfl

def cut (k : ℂ) (x y : V) := (2 : ℂ)⁻¹ • (x - k • y)

theorem cut_add (k : ℂ) (a b c d : V) :
    cut k (a + b) (c + d) = cut k a c + cut k b d := by
  simp only [cut,smul_sub,smul_add]
  abel

theorem halfTwice (x : V) : (2 : ℂ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℂ x,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]

theorem halfCancel (x y : V) :
    (2 : ℂ)⁻¹ • (x - y) + (2 : ℂ)⁻¹ • (x + y) = x := by
  rw [← smul_add,show x - y + (x + y) = x + x by abel,halfTwice]

theorem cut_sum (x y : V) : cut Complex.I x y + cut (-Complex.I) x y = x := by
  unfold cut
  rw [neg_smul,sub_neg_eq_add,halfCancel]

variable [AddCommGroup U] [Module ℂ U]

def piece (k : ℂ) (a : Table I U V) : Table I U V :=
  fun i s b => cut k (a i s b) (a i s (Complex.I • b))

def part10 (a : Table I U V) : Table I U V :=
  fun i s b => (2 : ℂ)⁻¹ • (a i s b - Complex.I • a i s (Complex.I • b))

def part01 (a : Table I U V) : Table I U V :=
  fun i s b => (2 : ℂ)⁻¹ • (a i s b + Complex.I • a i s (Complex.I • b))

theorem piece_minus (a : Table I U V) : piece (-Complex.I) a = part01 a := by
  funext i s b
  simp only [piece,cut,neg_smul,sub_neg_eq_add,part01]

def polar (a : Table I U V) : Table I U V × Table I U V := (part10 a,part01 a)

theorem polar_add (a d : Table I U V) : polar (a + d) = polar a + polar d := by
  apply Prod.ext
  · change part10 (a + d) = part10 a + part10 d
    funext i s b
    simp only [part10,Pi.add_apply,smul_add,smul_sub]
    abel
  · change part01 (a + d) = part01 a + part01 d
    funext i s b
    simp only [part01,Pi.add_apply,smul_add]
    abel

theorem polar_map (L : V →ₗ[ℂ] W) (a : Table I U V) :
    polar (coeffMap L a) = (coeffMap L (part10 a),coeffMap L (part01 a)) := by
  apply Prod.ext
  · change part10 (coeffMap L a) = coeffMap L (part10 a)
    funext i s b
    simp only [part10,coeffMap_apply,map_smul,map_sub]
  · change part01 (coeffMap L a) = coeffMap L (part01 a)
    funext i s b
    simp only [part01,coeffMap_apply,map_smul,map_add]

theorem polar_difference (L : V →ₗ[ℂ] W) (a d : Table I U V) :
    polar (coeffMap L (a + d)) - polar (coeffMap L a) =
      (coeffMap L (part10 d),coeffMap L (part01 d)) := by
  rw [map_add,polar_add,← polar_map L d]
  abel

theorem iSq (x : V) : Complex.I • (Complex.I • x) = -x := by
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem parts_sum (a : Table I U V) : part10 a + part01 a = a := by
  funext i s b
  exact halfCancel (a i s b) (Complex.I • a i s (Complex.I • b))

theorem polar_type (a : Table I U V) (hn : ∀ i s b, a i s (-b) = -a i s b) :
    (∀ i s b,part10 a i s (Complex.I • b) = Complex.I • part10 a i s b) ∧
    (∀ i s b,part01 a i s (Complex.I • b) = (-Complex.I) • part01 a i s b) := by
  constructor
  · intro i s b
    unfold part10
    rw [iSq,hn,smul_neg,sub_neg_eq_add,smul_comm Complex.I ((2 : ℂ)⁻¹),
      smul_sub,iSq,sub_neg_eq_add,add_comm]
  · intro i s b
    unfold part01
    rw [iSq,hn,smul_neg,← sub_eq_add_neg,neg_smul,
      smul_comm Complex.I ((2 : ℂ)⁻¹),smul_add,iSq,
      ← sub_eq_add_neg,← smul_neg,neg_sub]

theorem recover (r t : Table I U V)
    (hr : ∀ i s b,r i s (Complex.I • b) = Complex.I • r i s b)
    (ht : ∀ i s b,t i s (Complex.I • b) = (-Complex.I) • t i s b) :
    polar (r + t) = (r,t) := by
  have h1 : part10 (r + t) = r := by
    funext i s b
    change (2 : ℂ)⁻¹ • ((r i s b + t i s b) - Complex.I •
      (r i s (Complex.I • b) + t i s (Complex.I • b))) = r i s b
    rw [hr,ht,neg_smul,smul_add Complex.I,smul_neg,iSq,iSq,neg_neg]
    have e : r i s b + t i s b - (-(r i s b) + t i s b) =
        r i s b + r i s b := by abel
    rw [e,halfTwice]
  have h2 := parts_sum (r + t)
  rw [h1] at h2
  exact Prod.ext h1 (add_left_cancel h2)

end Wirtinger

local instance realModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model

local instance modelTower (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model := by
  constructor
  intro r z v
  change (r • z) • v = (algebraMap ℝ ℂ r) • (z • v)
  rw [Algebra.smul_def,mul_smul]

attribute [local instance] Submersion.underlyingRealManifold

abbrev FormTable (S : ComplexManifold.{u}) (V : Type u) := Table S.carrier S.model V

end NzLean.DifferentialGeometry.AssociatedCharts231
end
