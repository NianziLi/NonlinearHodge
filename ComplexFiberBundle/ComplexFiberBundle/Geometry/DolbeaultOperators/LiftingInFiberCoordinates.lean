import ComplexFiberBundle.Geometry.DolbeaultOperators.SmoothGluingOfInducingLifts
import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv 2602.13838v3, §2, Lemma 2.9, lem:LC_coordinates and eq:LC.

The operator, its inverse-image distribution Ebar, the vertical kernel
Vbar and the inducing connections are those of SmoothGluingOfInducingLifts.
The bracket below is the commutator on the four coordinate blocks of
the actual split complexification. The two distribution identifications
are proved in verticalInChart and planeInChart.

A further coordinate system consists of partial homeomorphisms on X and
S. Its coefficients use the real derivative of the total coordinate
change and the inverse base derivative. The comparison with the given
atlas is proved in columnsInAtlas.

The pointwise and fixed-connection results need no separation or
countability conditions. For global existence we use the usual Hausdorff,
second-countable convention for finite-dimensional smooth manifolds.

The immediate parent is the subsequent curvature criterion. Its curvature
condition remains separate. Theorem 1.16 (= 6.32) still requires the
curve-family geometry, moduli spaces and nonabelian Hodge comparison.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.LocalDolbeault (dbar dbar_verticalSlice)
open NonlinearHodge.PaperGeometry.ComplexConnections
  (SplitComplexification toConj ofConj projection)
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.AdaptedLifts.Atlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.CoordinateLifting29

universe u v

variable {n m : ℕ}

abbrev CoordBasis (k : ℕ) := Module.Basis (Fin k) ℂ (BVec k)
abbrev CT (n m : ℕ) := SplitComplexification (TVec n m)
abbrev RealFrame (n m : ℕ) := BVec n →ₗ[ℝ] TVec n m

section Calculus

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
  [IsScalarTower ℝ ℂ P] [SMulCommClass ℝ ℂ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F]

private lemma realAction (r : ℝ) (x : F) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

private lemma halfAdd (x : F) : (2 : ℝ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul]

private lemma wirtinger (g : P → F) (p w : P) :
    dbar g p w = (2 : ℂ)⁻¹ •
      (fderiv ℝ g p w + Complex.I • fderiv ℝ g p (Complex.I • w)) := by
  unfold dbar
  first
  | rfl
  | simp only [one_div] <;> rfl
  | simp only [← realAction, one_div] <;> norm_num <;> rfl
  | norm_num [one_div, div_eq_mul_inv, smul_add, smul_smul, mul_comm] <;> rfl

private lemma wirtingerReal (g : P → F) (p w : P) :
    dbar g p w = (2 : ℝ)⁻¹ •
      (fderiv ℝ g p w + Complex.I • fderiv ℝ g p (Complex.I • w)) := by
  have e : (↑((2 : ℝ)⁻¹) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  rw [wirtinger, ← e, realAction]

private lemma constD (c : F) (p : P) :
    HasFDerivAt (fun _ : P => c) (0 : P →L[ℝ] F) p := by
  exact hasFDerivAt_const _ _

private lemma barConst (c : F) (p w : P) :
    dbar (fun _ : P => c) p w = 0 := by
  rw [wirtinger, (constD c p).fderiv]
  simp

private lemma barOrigin (g : P → F) (p : P) : dbar g p 0 = 0 := by
  rw [wirtinger]
  simp

private lemma barCongr {g h : P → F} {p : P}
    (e : g =ᶠ[𝓝 p] h) (hh : DifferentiableAt ℝ h p) (w : P) :
    dbar g p w = dbar h p w := by
  have hd := hh.hasFDerivAt.congr_of_eventuallyEq e
  rw [wirtinger, wirtinger, hd.fderiv]

private lemma barZero (g : P → F) (p w : P) :
    dbar g p w = 0 ↔
      fderiv ℝ g p (Complex.I • w) = Complex.I • fderiv ℝ g p w := by
  rw [wirtinger, smul_eq_zero,
    or_iff_right (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
  constructor
  · intro h
    have e := congrArg (fun z : F => Complex.I • z) h
    simp only [smul_zero, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at e
    exact e.symm
  · intro h
    rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

private lemma scalarAt (L : P →L[ℝ] F) {w : P}
    (h : L (Complex.I • w) = Complex.I • L w) (a : ℂ) :
    L (a • w) = a • L w := by
  rw [← Complex.re_add_im a]
  simp only [add_smul, mul_smul, realAction, map_add, map_smul, h]

private lemma barAdd {g h : P → F} {p : P}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) (w : P) :
    dbar (fun z => g z + h z) p w = dbar g p w + dbar h p w := by
  have e : fderiv ℝ (fun z => g z + h z) p =
      fderiv ℝ g p + fderiv ℝ h p :=
    (hg.hasFDerivAt.add hh.hasFDerivAt).fderiv
  simp only [wirtinger, e, ContinuousLinearMap.add_apply, smul_add] <;> abel

private lemma barProduct {c : P → ℂ} {g : P → F} {p : P}
    (hc : DifferentiableAt ℝ c p) (hg : DifferentiableAt ℝ g p) (w : P) :
    dbar (fun z => c z • g z) p w =
      c p • dbar g p w + dbar c p w • g p := by
  have e (a : P) : fderiv ℝ (fun z => c z • g z) p a =
      c p • fderiv ℝ g p a + fderiv ℝ c p a • g p := by
    exact DFunLike.congr_fun (hc.hasFDerivAt.smul hg.hasFDerivAt).fderiv a
  simp only [wirtinger, e, smul_eq_mul, smul_add, add_smul, smul_smul,
    mul_add, mul_assoc, mul_left_comm, mul_comm] <;> abel

private def CR (g : P → F) (p : P) : Prop :=
  DifferentiableAt ℝ g p ∧ ∀ w, dbar g p w = 0

private lemma addCR {g h : P → F} {p : P} (hg : CR g p) (hh : CR h p) :
    CR (fun z => g z + h z) p := by
  refine ⟨hg.1.add hh.1, fun w => ?_⟩
  rw [barAdd hg.1 hh.1 w, hg.2 w, hh.2 w, add_zero]

private lemma scaleCR (a : ℂ) {g : P → F} {p : P} (hg : CR g p) :
    CR (fun z => a • g z) p := by
  have ha := (constD a p).differentiableAt
  refine ⟨ha.smul hg.1, fun w => ?_⟩
  rw [barProduct ha hg.1 w, hg.2 w, barConst, zero_smul, smul_zero, add_zero]

private lemma sumCR (g : Fin n → P → F) (p : P) (h : ∀ j, CR (g j) p) :
    CR (fun z => ∑ j, g j z) p := by
  suffices s : ∀ t : Finset (Fin n), CR (fun z => ∑ j ∈ t, g j z) p from
    s Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(constD (0 : F) p).differentiableAt, fun w => barConst 0 p w⟩
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact addCR (h j) ih

private lemma inverseDerivative {g h : P → P} {p : P}
    {A B : P →L[ℝ] P} (hg : HasFDerivAt g A p)
    (hh : HasFDerivAt h B (g p)) (e : h ∘ g =ᶠ[𝓝 p] id) :
    Function.LeftInverse B A := by
  have h₁ : HasFDerivAt (id : P → P) (B.comp A) p :=
    (hh.comp p hg).congr_of_eventuallyEq e.symm
  have h₂ : HasFDerivAt (id : P → P) (ContinuousLinearMap.id ℝ P) p :=
    (ContinuousLinearMap.id ℝ P).hasFDerivAt
  intro w
  exact DFunLike.congr_fun (h₁.unique h₂) w

/-- The action of a split complexified tangent vector on a complex-valued
coordinate block. The two arguments are its holomorphic component and
the underlying vector of its conjugate component. -/
def act (a b : P) (g : P → F) (p : P) : F :=
  fderiv ℝ g p a - dbar g p a + dbar g p b

private lemma zeroAct (a b : P) {g : P → F} {p : P}
    (e : g =ᶠ[𝓝 p] fun _ => 0) : act a b g p = 0 := by
  have h := (constD (0 : F) p).congr_of_eventuallyEq e
  simp only [act, wirtinger, h.fderiv, ContinuousLinearMap.zero_apply,
    smul_zero, add_zero, sub_zero]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U] [SMulCommClass ℝ ℂ U]

/-- Differentiate a varying antiholomorphic input to a horizontal graph.
The second summand is the base component of the bracket evaluated by
the graph. It cancels in the normal quotient. -/
private lemma antiRule (g : P → U → F) (v : P → U) (p : P)
    (hg : DifferentiableAt ℝ (fun q : P × U => g q.1 q.2) (p,v p))
    (hv : DifferentiableAt ℝ v p)
    (L : U →L[ℝ] F) (hL : ∀ b, g p b = L b)
    (hI : ∀ b, L (Complex.I • b) = -(Complex.I • L b)) :
    DifferentiableAt ℝ (fun t => g t (v t)) p ∧
    ∀ w, dbar (fun t => g t (v t)) p w =
      dbar (fun t => g t (v p)) p w +
      g p (fderiv ℝ v p w - dbar v p w) := by
  let T := fderiv ℝ (fun q : P × U => g q.1 q.2) (p,v p)
  have graphD (a : P → U) (d : P →L[ℝ] U)
      (ha : HasFDerivAt a d p) (e : a p = v p) :
      HasFDerivAt (fun t => g t (a t))
        (T.comp ((ContinuousLinearMap.id ℝ P).prod d)) p := by
    let s : P → P × U := fun t => (t,a t)
    have hs : HasFDerivAt s ((ContinuousLinearMap.id ℝ P).prod d) p :=
      (ContinuousLinearMap.id ℝ P).hasFDerivAt.prodMk ha
    have hG : HasFDerivAt (fun q : P × U => g q.1 q.2) T (s p) := by
      have he : s p = (p,v p) := Prod.ext rfl e
      rw [he]
      exact hg.hasFDerivAt
    have hc := hG.comp p hs
    exact hc
  have h₁ := graphD v (fderiv ℝ v p) hv.hasFDerivAt rfl
  have h₂ := graphD (fun _ => v p) 0 (constD (v p) p) rfl
  have h₃ : HasFDerivAt (g p)
      (T.comp ((0 : U →L[ℝ] P).prod (ContinuousLinearMap.id ℝ U))) (v p) :=
    hg.hasFDerivAt.comp (v p)
      ((constD p (v p)).prodMk (ContinuousLinearMap.id ℝ U).hasFDerivAt)
  have h₄ : HasFDerivAt (g p) L (v p) := by
    have e : g p = ⇑L := funext hL
    rw [e]
    exact L.hasFDerivAt
  have e (b : U) : T (0,b) = L b :=
    DFunLike.congr_fun (h₃.unique h₄) b
  have decomp (w : P) : fderiv ℝ (fun t => g t (v t)) p w =
      fderiv ℝ (fun t => g t (v p)) p w + L (fderiv ℝ v p w) := by
    rw [h₁.fderiv, h₂.fderiv]
    change T (w,fderiv ℝ v p w) = T (w,0) + L (fderiv ℝ v p w)
    rw [← e, ← map_add]
    exact congrArg T (Prod.ext (add_zero _).symm (zero_add _).symm)
  have pass (a b : U) :
      L (a - (2 : ℝ)⁻¹ • (a + Complex.I • b)) =
        (2 : ℝ)⁻¹ • (L a + Complex.I • L b) := by
    rw [map_sub, map_smul, map_add, hI, sub_eq_iff_eq_add, ← smul_add]
    rw [show L a + Complex.I • L b + (L a + -(Complex.I • L b)) =
      L a + L a by abel, halfAdd]
  refine ⟨h₁.differentiableAt, fun w => ?_⟩
  rw [hL, wirtingerReal, wirtingerReal, wirtingerReal, decomp, decomp, pass]
  simp only [smul_add] <;> abel

end Calculus

/-- All scalar equations of (LC) in a specified fiber basis. -/
def Partials (W : CoordBasis m) (Γ : Fin n → BVec m → BVec m)
    (z : BVec m) : Prop :=
  ∀ (β γ : Fin m) (j : Fin n),
    dbar (fun w => W.coord γ (Γ j w)) z (W β) = 0

private lemma coordinateDerivative (W : CoordBasis m) (γ : Fin m)
    {g : BVec m → BVec m} {z : BVec m} (hg : DifferentiableAt ℝ g z)
    (w : BVec m) :
    dbar (fun t => W.coord γ (g t)) z w = W.coord γ (dbar g z w) := by
  let L := (W.coord γ).toContinuousLinearMap
  have hd : HasFDerivAt (fun t => W.coord γ (g t))
      ((L.restrictScalars ℝ).comp (fderiv ℝ g z)) z :=
    (L.restrictScalars ℝ).hasFDerivAt.comp z hg.hasFDerivAt
  simp only [wirtinger, hd.fderiv, ContinuousLinearMap.comp_apply,
    map_smul, map_add] <;> rfl

private lemma partialsIff (W : CoordBasis m) (Γ : Fin n → BVec m → BVec m)
    (z : BVec m) (hd : ∀ j, DifferentiableAt ℝ (Γ j) z) :
    Partials W Γ z ↔ ∀ j w, dbar (Γ j) z w = 0 := by
  constructor
  · intro h j w
    have hb (β : Fin m) : dbar (Γ j) z (W β) = 0 := by
      apply W.repr.injective
      apply Finsupp.ext
      intro γ
      change W.coord γ (dbar (Γ j) z (W β)) = W.coord γ 0
      rw [map_zero, ← coordinateDerivative W γ (hd j) (W β)]
      exact h β γ j
    let L := fderiv ℝ (Γ j) z
    have e (β : Fin m) (a : ℂ) : L (a • W β) = a • L (W β) :=
      scalarAt L ((barZero (Γ j) z (W β)).mp (hb β)) a
    apply (barZero (Γ j) z w).mpr
    have hw : L (Complex.I • (∑ β, W.repr w β • W β)) =
        Complex.I • L (∑ β, W.repr w β • W β) := by
      rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [smul_smul, e β (Complex.I * W.repr w β), e β (W.repr w β), smul_smul]
    rw [W.sum_repr w] at hw
    exact hw
  · intro h β γ j
    rw [coordinateDerivative W γ (hd j), h j (W β), map_zero]

private lemma antiReal (R : RealFrame n m) (r : ℝ) (b : BVec n) :
    antiPart R (r • b) = r • antiPart R b := by
  unfold antiPart
  rw [← smul_comm r Complex.I b, map_smul, map_smul,
    ← smul_comm r Complex.I (R (Complex.I • b)), ← smul_add,
    smul_comm ((2 : ℝ)⁻¹) r]

private def antiMatrix (R : RealFrame n m) : BVec n →L[ℝ] BVec m :=
  let L : BVec n →ₗ[ℝ] BVec m :=
    { toFun := fun b => (antiPart R b).2
      map_add' := by
        intro a b
        have e : antiPart R (a + b) = antiPart R a + antiPart R b := by
          simp only [antiPart, map_add, smul_add] <;> abel
        exact congrArg Prod.snd e
      map_smul' := by
        intro r b
        exact congrArg Prod.snd (antiReal R r b) }
  L.toContinuousLinearMap

private lemma antiMatrixI (R : RealFrame n m) (b : BVec n) :
    antiMatrix R (Complex.I • b) = -(Complex.I • antiMatrix R b) := by
  have e : antiPart R (Complex.I • b) = -(Complex.I • antiPart R b) := by
    unfold antiPart
    rw [← smul_comm ((2 : ℝ)⁻¹) Complex.I]
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg, smul_neg] <;> abel
  exact congrArg Prod.snd e

private lemma antiMatrixScale (R : RealFrame n m) (a : ℂ) (b : BVec n) :
    antiMatrix R (a • b) =
      ((a.re : ℂ) + (a.im : ℂ) * (-Complex.I)) • antiMatrix R b := by
  calc
    _ = antiMatrix R (((a.re : ℂ) + (a.im : ℂ) * Complex.I) • b) := by
      rw [Complex.re_add_im]
    _ = _ := by
      simp only [add_smul, mul_smul, realAction, map_add, map_smul,
        antiMatrixI, neg_smul]

private def fiberIn (n m : ℕ) : BVec m →L[ℝ] TVec n m :=
  (0 : BVec m →L[ℝ] BVec n).prod (ContinuousLinearMap.id ℝ (BVec m))

private lemma sliceD (s : BVec n) (z : BVec m) :
    HasFDerivAt (fun w : BVec m => (s,w)) (fiberIn n m) z := by
  exact (constD s z).prodMk (ContinuousLinearMap.id ℝ (BVec m)).hasFDerivAt

/-- The first and second derivatives used in differentiating a change
of fiber coordinate. This data is constructed from the actual charts below. -/
structure FiberJet (p : TVec n m) where
  F : TVec n m → BVec m
  regular : ContDiffAt ℝ 2 F p
  vertical : ∀ᶠ t in 𝓝 p, ∀ w : BVec m,
    fderiv ℝ F t (0,Complex.I • w) = Complex.I • fderiv ℝ F t (0,w)

namespace FiberJet

variable {p : TVec n m} (C : FiberJet p)

def jacZ : BVec m →L[ℝ] BVec m :=
  (fderiv ℝ C.F p).comp (fiberIn n m)

private def jets (z : BVec m) : TVec n m →L[ℝ] BVec m :=
  fderiv ℝ C.F (p.1,z)

private lemma jacZI (w : BVec m) :
    C.jacZ (Complex.I • w) = Complex.I • C.jacZ w :=
  C.vertical.self_of_nhds w

private lemma jetDiff : DifferentiableAt ℝ (fderiv ℝ C.F) p := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ C.F) p :=
    C.regular.fderiv_right (by norm_num)
  exact h.differentiableAt (by norm_num)

/-- Symmetry of the second real derivative exchanges the fixed direction
and the vertical direction. Differentiate fiberwise complex linearity. -/
private lemma fixedJet (u : TVec n m) :
    CR (fun z => C.jets z u) p.2 := by
  let Y (a : TVec n m) (t : TVec n m) := fderiv ℝ C.F t a
  let ev (a : TVec n m) :
      (TVec n m →L[ℝ] BVec m) →L[ℝ] BVec m :=
    ContinuousLinearMap.apply ℝ (BVec m) a
  have hy (a : TVec n m) : HasFDerivAt (Y a)
      ((ev a).comp (fderiv ℝ (fderiv ℝ C.F) p)) p :=
    (ev a).hasFDerivAt.comp p C.jetDiff.hasFDerivAt
  have hu₀ : HasFDerivAt (Y u ∘ (fun z : BVec m => (p.1,z)))
      (((ev u).comp (fderiv ℝ (fderiv ℝ C.F) p)).comp (fiberIn n m)) p.2 := by
    exact (hy u).comp p.2 (sliceD p.1 p.2)
  have hu : HasFDerivAt (fun z => C.jets z u)
      (((ev u).comp (fderiv ℝ (fderiv ℝ C.F) p)).comp (fiberIn n m)) p.2 := hu₀
  have exchange (w : BVec m) :
      fderiv ℝ (fun z => C.jets z u) p.2 w =
        fderiv ℝ (Y (0,w)) p u := by
    rw [hu.fderiv, (hy (0,w)).fderiv]
    exact (C.regular.isSymmSndFDerivAt (by simp)) ((0 : BVec n),w) u
  refine ⟨hu.differentiableAt, fun w => ?_⟩
  rw [barZero, exchange, exchange]
  let J : BVec m →L[ℝ] BVec m :=
    Complex.I • ContinuousLinearMap.id ℝ (BVec m)
  have e : Y (0,Complex.I • w) =ᶠ[𝓝 p] J ∘ Y (0,w) :=
    C.vertical.mono fun _ h => h w
  have h := (J.hasFDerivAt.comp p
    (hy (0,w)).differentiableAt.hasFDerivAt).congr_of_eventuallyEq e
  rw [h.fderiv] <;> rfl

private lemma affineTerm (u : TVec n m) :
    CR (fun z => dbar C.F (p.1,z) u) p.2 := by
  have e : (fun z : BVec m => dbar C.F (p.1,z) u) =
      (fun z => (2 : ℂ)⁻¹ •
        (C.jets z u + Complex.I • C.jets z (Complex.I • u))) := by
    funext z
    exact wirtinger C.F (p.1,z) u
  rw [e]
  exact scaleCR (2 : ℂ)⁻¹
    (addCR (C.fixedJet u) (scaleCR Complex.I (C.fixedJet (Complex.I • u))))

private lemma varyingJet (g : BVec m → BVec m)
    (hg : DifferentiableAt ℝ g p.2) :
    DifferentiableAt ℝ (fun z => C.jets z (0,g z)) p.2 ∧
    ∀ w, dbar (fun z => C.jets z (0,g z)) p.2 w =
      C.jacZ (dbar g p.2 w) := by
  have ht : DifferentiableAt ℝ C.jets p.2 :=
    C.jetDiff.comp p.2 (sliceD p.1 p.2).differentiableAt
  have hv : HasFDerivAt (fun z => ((0 : BVec n),g z))
      ((fiberIn n m).comp (fderiv ℝ g p.2)) p.2 :=
    (fiberIn n m).hasFDerivAt.comp p.2 hg.hasFDerivAt
  have hd := ht.hasFDerivAt.clm_apply hv
  let J (z : BVec m) := C.jets z (0,g p.2)
  let ev : (TVec n m →L[ℝ] BVec m) →L[ℝ] BVec m :=
    ContinuousLinearMap.apply ℝ (BVec m) ((0 : BVec n),g p.2)
  have hj : HasFDerivAt J (ev.comp (fderiv ℝ C.jets p.2)) p.2 :=
    ev.hasFDerivAt.comp p.2 ht.hasFDerivAt
  have splitD (v : BVec m) :
      fderiv ℝ (fun z => C.jets z (0,g z)) p.2 v =
        C.jacZ (fderiv ℝ g p.2 v) + fderiv ℝ J p.2 v := by
    rw [hd.fderiv, hj.fderiv] <;> rfl
  have lin (a : ℂ) (v : BVec m) : C.jacZ (a • v) = a • C.jacZ v :=
    scalarAt C.jacZ (C.jacZI v) a
  refine ⟨hd.differentiableAt, fun w => ?_⟩
  have e : dbar (fun z => C.jets z (0,g z)) p.2 w =
      C.jacZ (dbar g p.2 w) + dbar J p.2 w := by
    simp only [wirtinger, splitD, lin, map_add, smul_add] <;> abel
  have hz : dbar J p.2 w = 0 := (C.fixedJet (0,g p.2)).2 w
  rw [e, hz, add_zero]

/-- Chain rule on the fiber, with the derivative of the affine term and
that of the vertical Jacobian eliminated by the preceding calculations. -/
lemma rule (b : BVec n) (g k r : BVec m → BVec m)
    (hg : DifferentiableAt ℝ g p.2)
    (hr : DifferentiableAt ℝ r (C.F p)) (hr₀ : r (C.F p) = p.2)
    (hi : ∀ᶠ z in 𝓝 (C.F p), C.F (p.1,r z) = z)
    (e : ∀ᶠ z in 𝓝 p.2, k (C.F (p.1,z)) =
      dbar C.F (p.1,z) (b,0) + fderiv ℝ C.F (p.1,z) (0,g z)) :
    DifferentiableAt ℝ k (C.F p) ∧
    ∀ w, dbar k (C.F p) (C.jacZ w) = C.jacZ (dbar g p.2 w) := by
  let S (z : BVec m) := C.F (p.1,z)
  have hs : HasFDerivAt S C.jacZ p.2 :=
    (C.regular.differentiableAt (by norm_num)).hasFDerivAt.comp p.2
      (sliceD p.1 p.2)
  have h₁ := C.affineTerm (b,0)
  have h₂ := C.varyingJet g hg
  have he : k ∘ S =ᶠ[𝓝 p.2]
      (fun z => dbar C.F (p.1,z) (b,0) + C.jets z (0,g z)) := e
  have h₀ : DifferentiableAt ℝ (k ∘ S) p.2 :=
    ((h₁.1.add h₂.1).hasFDerivAt.congr_of_eventuallyEq he).differentiableAt
  have h₃ : DifferentiableAt ℝ (k ∘ S) (r (C.F p)) := by
    rw [hr₀]
    exact h₀
  have he' : k =ᶠ[𝓝 (C.F p)] (k ∘ S) ∘ r :=
    hi.mono fun _ h => (congrArg k h).symm
  have hk : DifferentiableAt ℝ k (C.F p) :=
    ((h₃.comp (C.F p) hr).hasFDerivAt.congr_of_eventuallyEq he').differentiableAt
  refine ⟨hk, fun w => ?_⟩
  have chain : dbar (k ∘ S) p.2 w = dbar k (C.F p) (C.jacZ w) := by
    rw [wirtinger, wirtinger, (hk.hasFDerivAt.comp p.2 hs).fderiv,
      ← C.jacZI w] <;> rfl
  rw [← chain, barCongr he (h₁.1.add h₂.1) w, barAdd h₁.1 h₂.1 w,
    h₁.2 w, zero_add, h₂.2 w]

end FiberJet

/-- An actual pair of total and base coordinates over the bundle map. -/
structure Patch (n m : ℕ) {X : Type u} {S : Type v}
    [TopologicalSpace X] [TopologicalSpace S] (f : X → S) where
  t : OpenPartialHomeomorph X (TVec n m)
  s : OpenPartialHomeomorph S (BVec n)
  adapted : ∀ y, y ∈ t.source → f y ∈ s.source ∧ (t y).1 = s (f y)

namespace Patch

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  {f : X → S} (a b : Patch n m f)

def change (p : TVec n m) : TVec n m := b.t (a.t.symm p)

def jac (y : X) : Jacobian n m := fderiv ℝ (change a b) (a.t y)

/-- Smooth changes of adapted charts have a complex base row and
complex-linear restriction to the vertical tangent. -/
def Fits : Prop :=
  ∀ y, y ∈ a.t.source → y ∈ b.t.source →
    ContDiffAt ℝ ∞ (change a b) (a.t y) ∧ Blocks (jac a b y)

def fiber (p : TVec n m) : BVec m := (change a b p).2

def leg (x : X) (z : BVec m) : BVec m := fiber a b ((a.t x).1,z)

def verticalMap (x : X) (w : BVec m) : BVec m := (jac a b x (0,w)).2

/-- The actual real tangent map on the output and the inverse base
Jacobian on the input of the connection. -/
def reexpress (R : X → RealFrame n m) (y : X) : RealFrame n m :=
  ((jac a b y).toLinearMap.comp (R y)).comp (basePart (jac b a y))

/-- The holomorphic vertical component for a conjugate base vector,
restricted to the coordinate fiber through x. -/
def column (R : X → RealFrame n m) (x : X) (u : BVec n) (z : BVec m) : BVec m :=
  (antiPart (R (a.t.symm ((a.t x).1,z))) u).2

def Equation (R : X → RealFrame n m) (x : X)
    (E : CoordBasis n) (W : CoordBasis m) : Prop :=
  Partials W (fun j => column a R x (E j)) (a.t x).2

def Vanishes (R : X → RealFrame n m) (x : X) : Prop :=
  ∀ u w, dbar (column a R x u) (a.t x).2 w = 0

private lemma basisIff (R : X → RealFrame n m) (x : X)
    (hd : ∀ u, DifferentiableAt ℝ (column a R x u) (a.t x).2)
    (E : CoordBasis n) (W : CoordBasis m) :
    Equation a R x E W ↔ Vanishes a R x := by
  unfold Equation
  rw [partialsIff W _ _ (fun j => hd (E j))]
  constructor
  · intro h u w
    let c (j : Fin n) : ℂ :=
      ((E.repr u j).re : ℂ) + ((E.repr u j).im : ℂ) * (-Complex.I)
    let L (z : BVec m) := R (a.t.symm ((a.t x).1,z))
    have he : column a R x u = fun z => ∑ j, c j • column a R x (E j) z := by
      funext z
      change antiMatrix (L z) u = ∑ j, c j • antiMatrix (L z) (E j)
      calc
        _ = antiMatrix (L z) (∑ j, E.repr u j • E j) := by rw [E.sum_repr u]
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ =>
            antiMatrixScale (L z) (E.repr u j) (E j)
    have hc (j : Fin n) : CR (column a R x (E j)) (a.t x).2 :=
      ⟨hd (E j), h j⟩
    rw [he]
    exact (sumCR (fun j z => c j • column a R x (E j) z) (a.t x).2
      (fun j => scaleCR (c j) (hc j))).2 w
  · intro h j w
    exact h (E j) w

private lemma near (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    ∀ᶠ p in 𝓝 (a.t x), p ∈ a.t.target ∧ a.t.symm p ∈ b.t.source := by
  have ht := a.t.map_source ha
  have hc := (a.t.symm.continuousAt ht).tendsto
  rw [a.t.left_inv ha] at hc
  have hv : ∀ᶠ y in 𝓝 x, y ∈ b.t.source := b.t.open_source.mem_nhds hb
  have hu : ∀ᶠ p in 𝓝 (a.t x), p ∈ a.t.target := a.t.open_target.mem_nhds ht
  exact hu.and (hc.eventually hv)

lemma fiberNear (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    ∀ᶠ z in 𝓝 (a.t x).2,
      ((a.t x).1,z) ∈ a.t.target ∧ a.t.symm ((a.t x).1,z) ∈ b.t.source := by
  have h : Tendsto (fun z : BVec m => ((a.t x).1,z))
      (𝓝 (a.t x).2) (𝓝 (a.t x)) :=
    (sliceD (a.t x).1 (a.t x).2).continuousAt.tendsto
  exact h.eventually (near a b x ha hb)

private lemma changeAt (x : X) (ha : x ∈ a.t.source) :
    change a b (a.t x) = b.t x := by
  unfold change
  rw [a.t.left_inv ha]

private lemma baseEq (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    (b.t x).1 = b.s (a.s.symm (a.t x).1) := by
  rw [(a.adapted x ha).2, a.s.left_inv (a.adapted x ha).1]
  exact (b.adapted x hb).2

private lemma sameBase (x y : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source)
    (ha' : y ∈ a.t.source) (hb' : y ∈ b.t.source)
    (e : (a.t y).1 = (a.t x).1) : (b.t y).1 = (b.t x).1 := by
  rw [baseEq a b y ha' hb', baseEq a b x ha hb, e]

/-- The base Jacobian is the derivative of the base coordinate change.
In particular it is constant along the chosen fiber. -/
private lemma baseDerivative (hab : Fits a b) (x : X)
    (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) (u : BVec n) :
    basePart (jac a b x) u =
      fderiv ℝ (fun s => b.s (a.s.symm s)) (a.t x).1 u := by
  let p := a.t x
  let path (s : BVec n) := (s,p.2)
  let D := (ContinuousLinearMap.id ℝ (BVec n)).prod (0 : BVec n →L[ℝ] BVec m)
  let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  have hp : HasFDerivAt path D p.1 :=
    (ContinuousLinearMap.id ℝ (BVec n)).hasFDerivAt.prodMk (constD p.2 p.1)
  have hd : HasFDerivAt (change a b) (jac a b x) (path p.1) :=
    ((hab x ha hb).1.differentiableAt (by simp)).hasFDerivAt
  have h : HasFDerivAt (fun s => (change a b (path s)).1)
      (P.comp ((jac a b x).comp D)) p.1 :=
    P.hasFDerivAt.comp p.1 (hd.comp p.1 hp)
  have he : (fun s => b.s (a.s.symm s)) =ᶠ[𝓝 p.1]
      fun s => (change a b (path s)).1 := by
    have ht : Tendsto path (𝓝 p.1) (𝓝 (a.t x)) := hp.continuousAt.tendsto
    filter_upwards [ht.eventually (near a b x ha hb)] with s hs
    have e := baseEq a b (a.t.symm (path s)) (a.t.map_target hs.1) hs.2
    rw [a.t.right_inv hs.1] at e
    exact e.symm
  rw [(h.congr_of_eventuallyEq he).fderiv] <;> rfl

private lemma jacLeft (hab : Fits a b) (hba : Fits b a) (x : X)
    (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    Function.LeftInverse (jac b a x) (jac a b x) := by
  have h₁ : HasFDerivAt (change a b) (jac a b x) (a.t x) :=
    ((hab x ha hb).1.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (change b a) (jac b a x) (change a b (a.t x)) := by
    rw [changeAt a b x ha]
    exact ((hba x hb ha).1.differentiableAt (by simp)).hasFDerivAt
  refine inverseDerivative h₁ h₂ ?_
  filter_upwards [near a b x ha hb] with p hp
  change a.t (b.t.symm (b.t (a.t.symm p))) = p
  rw [b.t.left_inv hp.2, a.t.right_inv hp.1]

lemma baseLeft (hab : Fits a b) (hba : Fits b a) (x : X)
    (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) (u : BVec n) :
    basePart (jac b a x) (basePart (jac a b x) u) = u := by
  have he := (hba x hb ha).2.first (jac a b x (u,0))
  exact he.symm.trans (congrArg Prod.fst (jacLeft a b hab hba x ha hb (u,0)))

private lemma verticalLeft (hab : Fits a b) (hba : Fits b a) (x : X)
    (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    Function.LeftInverse (verticalMap b a x) (verticalMap a b x) := by
  intro w
  have e : (jac a b x (0,w)).1 = 0 :=
    ((hab x ha hb).2.first (0,w)).trans (map_zero (basePart (jac a b x)))
  have h : ((0 : BVec n),(jac a b x (0,w)).2) = jac a b x (0,w) :=
    Prod.ext e.symm rfl
  change (jac b a x (0,(jac a b x (0,w)).2)).2 = w
  rw [h, jacLeft a b hab hba x ha hb (0,w)]

private lemma verticalZero (x : X) : verticalMap a b x 0 = 0 :=
  congrArg Prod.snd (map_zero (jac a b x))

private lemma legAt (x : X) (ha : x ∈ a.t.source) :
    leg a b x (a.t x).2 = (b.t x).2 :=
  congrArg Prod.snd (changeAt a b x ha)

private lemma legInverse (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source) :
    ∀ᶠ z in 𝓝 (a.t x).2, leg b a x (leg a b x z) = z := by
  filter_upwards [fiberNear a b x ha hb] with z hz
  let y := a.t.symm ((a.t x).1,z)
  have ey : a.t y = ((a.t x).1,z) := a.t.right_inv hz.1
  have ef := congrArg Prod.fst ey
  have es : (b.t y).1 = (b.t x).1 :=
    sameBase a b x y ha hb (a.t.map_target hz.1) hz.2 ef
  have h : ((b.t x).1,leg a b x z) = b.t y := Prod.ext es.symm rfl
  change (a.t (b.t.symm ((b.t x).1,leg a b x z))).2 = z
  rw [h, b.t.left_inv hz.2, ey]

private lemma fiberD (hab : Fits a b) (x : X) (ha : x ∈ a.t.source)
    (hb : x ∈ b.t.source) (v : TVec n m) :
    fderiv ℝ (fiber a b) (a.t x) v = (jac a b x v).2 := by
  let P := ContinuousLinearMap.snd ℝ (BVec n) (BVec m)
  have hd : HasFDerivAt (fiber a b) (P.comp (jac a b x)) (a.t x) :=
    P.hasFDerivAt.comp (a.t x)
      ((hab x ha hb).1.differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv] <;> rfl

private lemma fiberI (hab : Fits a b) (x : X) (ha : x ∈ a.t.source)
    (hb : x ∈ b.t.source) (w : BVec m) :
    fderiv ℝ (fiber a b) (a.t x) (0,Complex.I • w) =
      Complex.I • fderiv ℝ (fiber a b) (a.t x) (0,w) := by
  rw [fiberD a b hab x ha hb, fiberD a b hab x ha hb]
  exact congrArg Prod.snd ((hab x ha hb).2.fiber_i w)

private def jet (hab : Fits a b) (x : X) (ha : x ∈ a.t.source)
    (hb : x ∈ b.t.source) : FiberJet (a.t x) where
  F := fiber a b
  regular := by
    have h : ContDiffAt ℝ ∞ (fiber a b) (a.t x) :=
      (ContinuousLinearMap.snd ℝ (BVec n) (BVec m)).contDiff.contDiffAt.comp
        (a.t x) (hab x ha hb).1
    exact h.of_le (by norm_num)
  vertical := by
    filter_upwards [near a b x ha hb] with p hp
    intro w
    have h := fiberI a b hab (a.t.symm p) (a.t.map_target hp.1) hp.2 w
    rw [a.t.right_inv hp.1] at h
    exact h

private lemma legDiff (hab : Fits a b) (x : X) (ha : x ∈ a.t.source)
    (hb : x ∈ b.t.source) : DifferentiableAt ℝ (leg a b x) (a.t x).2 := by
  have hd := (jet a b hab x ha hb).regular.differentiableAt (by norm_num)
  have h := hd.comp (a.t x).2 (sliceD (a.t x).1 (a.t x).2).differentiableAt
  exact h

private lemma splitFrameDerivative (D : TVec n m →L[ℝ] BVec m)
    (R : RealFrame n m) (hr : ∀ u, (R u).1 = u)
    (hD : ∀ w, D (0,Complex.I • w) = Complex.I • D (0,w)) (u : BVec n) :
    (2 : ℝ)⁻¹ • (D (R u) + Complex.I • D (R (Complex.I • u))) =
      (2 : ℝ)⁻¹ • (D (u,0) + Complex.I • D (Complex.I • ((u,0) : TVec n m))) +
        D (0,(antiPart R u).2) := by
  have decomp (v : BVec n) : D (R v) = D (v,0) + D (0,(R v).2) := by
    rw [← map_add]
    exact congrArg D (Prod.ext ((hr v).trans (add_zero v).symm) (zero_add _).symm)
  have hi : Complex.I • ((u,0) : TVec n m) = (Complex.I • u,0) :=
    Prod.ext rfl (smul_zero _)
  have he : ((0 : BVec n),(antiPart R u).2) =
      (2 : ℝ)⁻¹ • (((0 : BVec n),(R u).2) +
        (0,Complex.I • (R (Complex.I • u)).2)) := by
    apply Prod.ext
    · change (0 : BVec n) = (2 : ℝ)⁻¹ • ((0 : BVec n) + 0)
      simp
    · rfl
  rw [decomp u, decomp (Complex.I • u), hi, he,
    map_smul D ((2 : ℝ)⁻¹), map_add D, hD]
  simp only [smul_add] <;> abel

private lemma frameValue (hab : Fits a b) (hba : Fits b a)
    (y : X) (ha : y ∈ a.t.source) (hb : y ∈ b.t.source)
    (R : X → RealFrame n m) (hr : ∀ u, (R y u).1 = u) (u : BVec n) :
    (antiPart (reexpress a b R y) u).2 =
      dbar (fiber a b) (a.t y) (basePart (jac b a y) u,0) +
      fderiv ℝ (fiber a b) (a.t y)
        (0,(antiPart (R y) (basePart (jac b a y) u)).2) := by
  have ev (v : BVec n) : reexpress a b R y v =
      jac a b y (R y (basePart (jac b a y) v)) := rfl
  change (2 : ℝ)⁻¹ • ((reexpress a b R y u).2 +
    Complex.I • (reexpress a b R y (Complex.I • u)).2) = _
  rw [ev u, ev (Complex.I • u), (hba y hb ha).2.base_i u,
    ← fiberD a b hab y ha hb, ← fiberD a b hab y ha hb, wirtingerReal]
  exact splitFrameDerivative _ _ hr (fiberI a b hab y ha hb) _

/-- The affine coefficient transformation holds as a germ along the
fiber. Both Jacobians in this identity come from the two given charts. -/
private lemma pulledColumn (hab : Fits a b) (hba : Fits b a)
    (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source)
    (R : X → RealFrame n m)
    (hr : ∀ y, y ∈ a.t.source → ∀ u, (R y u).1 = u) (u : BVec n) :
    ∀ᶠ z in 𝓝 (a.t x).2,
      column b (reexpress a b R) x u (leg a b x z) =
        dbar (fiber a b) ((a.t x).1,z) (basePart (jac b a x) u,0) +
        fderiv ℝ (fiber a b) ((a.t x).1,z)
          (0,column a R x (basePart (jac b a x) u) z) := by
  filter_upwards [fiberNear a b x ha hb] with z hz
  let y := a.t.symm ((a.t x).1,z)
  have hy : y ∈ a.t.source := a.t.map_target hz.1
  have hy' : y ∈ b.t.source := hz.2
  have ey : a.t y = ((a.t x).1,z) := a.t.right_inv hz.1
  have ef := congrArg Prod.fst ey
  have es : (b.t y).1 = (b.t x).1 :=
    sameBase a b x y ha hb hy hy' ef
  have ec : ((b.t x).1,leg a b x z) = b.t y := Prod.ext es.symm rfl
  have ej : basePart (jac b a y) u = basePart (jac b a x) u := by
    rw [baseDerivative b a hba y hy' hy, baseDerivative b a hba x hb ha, es]
  change (antiPart (reexpress a b R (b.t.symm ((b.t x).1,leg a b x z))) u).2 = _
  rw [ec, b.t.left_inv hy']
  have e := frameValue a b hab hba y hy hy' R (hr y hy) u
  rw [ey, ej] at e
  exact e

/-- Vector form of the transformation formula in the proof of Lemma 2.9.
The derivative is evaluated on the image of the old vertical direction.
The input uses the inverse base Jacobian. -/
lemma transitionLaw (hab : Fits a b) (hba : Fits b a)
    (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source)
    (R : X → RealFrame n m)
    (hr : ∀ y, y ∈ a.t.source → ∀ u, (R y u).1 = u)
    (hd : ∀ u, DifferentiableAt ℝ (column a R x u) (a.t x).2)
    (u : BVec n) :
    DifferentiableAt ℝ (column b (reexpress a b R) x u) (b.t x).2 ∧
    ∀ w, dbar (column b (reexpress a b R) x u) (b.t x).2 (verticalMap a b x w) =
      verticalMap a b x
        (dbar (column a R x (basePart (jac b a x) u)) (a.t x).2 w) := by
  let C := jet a b hab x ha hb
  have hc : C.F (a.t x) = (b.t x).2 := legAt a b x ha
  have hD : DifferentiableAt ℝ (leg b a x) (C.F (a.t x)) := by
    rw [hc]
    exact legDiff b a hba x hb ha
  have h₀ : leg b a x (C.F (a.t x)) = (a.t x).2 := by
    rw [hc]
    exact legAt b a x hb
  have hi : ∀ᶠ z in 𝓝 (C.F (a.t x)), leg a b x (leg b a x z) = z := by
    rw [hc]
    exact legInverse b a x hb ha
  have h := C.rule (basePart (jac b a x) u)
    (column a R x (basePart (jac b a x) u))
    (column b (reexpress a b R) x u) (leg b a x)
    (hd _) hD h₀ hi (pulledColumn a b hab hba x ha hb R hr u)
  have ej (w : BVec m) : C.jacZ w = verticalMap a b x w :=
    fiberD a b hab x ha hb (0,w)
  simpa only [hc, ej] using h

lemma changeIff (hab : Fits a b) (hba : Fits b a)
    (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source)
    (R : X → RealFrame n m)
    (hr : ∀ y, y ∈ a.t.source → ∀ u, (R y u).1 = u)
    (hd : ∀ u, DifferentiableAt ℝ (column a R x u) (a.t x).2) :
    Vanishes b (reexpress a b R) x ↔ Vanishes a R x := by
  have ht := transitionLaw a b hab hba x ha hb R hr hd
  have h₁ := verticalLeft a b hab hba x ha hb
  have h₂ : Function.RightInverse (verticalMap b a x) (verticalMap a b x) :=
    verticalLeft b a hba hab x hb ha
  constructor
  · intro h u w
    have e := (ht (basePart (jac a b x) u)).2 w
    rw [baseLeft a b hab hba x ha hb u, h _ _] at e
    apply h₁.injective
    rw [verticalZero a b x]
    exact e.symm
  · intro h u w
    obtain ⟨v,hv⟩ := h₂.surjective w
    rw [← hv, (ht u).2 v, h _ _, verticalZero a b x]

lemma equationIff (hab : Fits a b) (hba : Fits b a)
    (x : X) (ha : x ∈ a.t.source) (hb : x ∈ b.t.source)
    (R : X → RealFrame n m)
    (hr : ∀ y, y ∈ a.t.source → ∀ u, (R y u).1 = u)
    (hd : ∀ u, DifferentiableAt ℝ (column a R x u) (a.t x).2)
    (E : CoordBasis n) (W : CoordBasis m) :
    Equation b (reexpress a b R) x E W ↔ Vanishes a R x := by
  have ht := transitionLaw a b hab hba x ha hb R hr hd
  exact (basisIff b (reexpress a b R) x (fun u => (ht u).1) E W).trans
    (changeIff a b hab hba x ha hb R hr hd)

end Patch

/-- Underlying base vector of the conjugate block. -/
def baseBar (z : CT n m) : BVec n := (ofConj z.2).1

private lemma projSpec (z : CT n m) (b : BVec n) :
    projection (pr n m) z = (0,toConj b) ↔ z.1.1 = 0 ∧ baseBar z = b := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun v : SplitComplexification (BVec n) => ofConj v.2) h
    exact ⟨h₁,h₂⟩
  · rintro ⟨h,k⟩
    exact Prod.ext h (congrArg (fun v : BVec n => toConj v) k)

/-- The imported vertical submodule is exactly the antiholomorphic fiber
block inside the split complexification. -/
lemma verticalSpec (z : CT n m) :
    z ∈ Vbar n m ↔ z.1 = 0 ∧ baseBar z = 0 := by
  have hp : projection (pr n m) z = 0 ↔ z.1.1 = 0 ∧ baseBar z = 0 :=
    projSpec z 0
  constructor
  · intro h
    first
    | exact ⟨h.1, h.2⟩
    | exact ⟨h.2, h.1⟩
    | exact ⟨h.1, (hp.mp h.2).2⟩
    | exact ⟨h.2, (hp.mp h.1).2⟩
    | exact ⟨h.1, congrArg (fun v => ofConj v) h.2⟩
    | exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    | exact ⟨congrArg Prod.fst h, (hp.mp (congrArg Prod.snd h)).2⟩
    | exact ⟨congrArg Prod.snd h, (hp.mp (congrArg Prod.fst h)).2⟩
    | exact ⟨congrArg Prod.fst h,
        congrArg (fun v => ofConj v) (congrArg Prod.snd h)⟩
    | rcases h with ⟨v,rfl⟩
      exact ⟨rfl,rfl⟩
    | rcases h with ⟨v,hv,rfl⟩
      exact ⟨rfl,hv⟩
    | rcases h with ⟨v,hv,rfl⟩
      exact ⟨rfl,congrArg (fun q => ofConj q) hv⟩
  · rintro ⟨h₁,h₂⟩
    have h₃ := hp.mpr ⟨congrArg Prod.fst h₁,h₂⟩
    have hc := congrArg (fun b : BVec n => toConj b) h₂
    have he : ((0 : TVec n m),toConj ((0 : BVec n),(ofConj z.2).2)) = z := by
      have hv : ((0 : BVec n),(ofConj z.2).2) = ofConj z.2 :=
        Prod.ext h₂.symm rfl
      exact Prod.ext h₁.symm (congrArg (fun v : TVec n m => toConj v) hv)
    first
    | exact ⟨h₁,h₂⟩
    | exact ⟨h₂,h₁⟩
    | exact ⟨h₁,h₃⟩
    | exact ⟨h₃,h₁⟩
    | exact ⟨h₁,hc⟩
    | exact Prod.ext h₁ h₂
    | exact Prod.ext h₁ hc
    | exact Prod.ext h₁ h₃
    | exact Prod.ext h₃ h₁
    | exact ⟨toConj (ofConj z.2).2,he⟩
    | exact ⟨(ofConj z.2).2,he⟩
    | exact ⟨(ofConj z.2).2,he.symm⟩
    | exact ⟨z.2,h₂,Prod.ext h₁.symm rfl⟩
    | exact ⟨z.2,hc,Prod.ext h₁.symm rfl⟩

private lemma verticalSub (z w : CT n m) :
    z - w ∈ Vbar n m ↔ z.1 = w.1 ∧ baseBar z = baseBar w := by
  rw [verticalSpec]
  change (z.1 - w.1 = 0 ∧ baseBar z - baseBar w = 0) ↔ _
  rw [sub_eq_zero, sub_eq_zero]

private lemma pureVertical {z : CT n m} (h : z ∈ Vbar n m) :
    ∃ w : BVec m, z = (0,toConj ((0 : BVec n),w)) := by
  obtain ⟨h₁,h₂⟩ := (verticalSpec z).mp h
  have e : ofConj z.2 = ((0 : BVec n),(ofConj z.2).2) := Prod.ext h₂ rfl
  exact ⟨(ofConj z.2).2,Prod.ext h₁ (congrArg (fun v : TVec n m => toConj v) e)⟩

/-- Complexification of the real tangent coordinate change, in the
normalization of AdaptedLifts.reframe_components. -/
def transport (A : Jacobian n m) (z : CT n m) : CT n m :=
  let r := A (readReal z)
  let s := A (readReal ((-Complex.I) • z))
  ((2 : ℝ)⁻¹ • (r + Complex.I • s),toConj ((2 : ℝ)⁻¹ • (r - Complex.I • s)))

private lemma readFormula (z : CT n m) : readReal z = z.1 + ofConj z.2 := by
  first
  | rfl
  | exact add_comm _ _

private lemma readSub (z w : CT n m) :
    readReal (z - w) = readReal z - readReal w := by
  rw [readFormula (z - w), readFormula z, readFormula w]
  change z.1 - w.1 + (ofConj z.2 - ofConj w.2) =
    z.1 + ofConj z.2 - (w.1 + ofConj w.2)
  abel

private lemma transportSub (A : Jacobian n m) (z w : CT n m) :
    transport A (z - w) = transport A z - transport A w := by
  have plus (a b c d : TVec n m) :
      (2 : ℝ)⁻¹ • (a - b + Complex.I • (c - d)) =
        (2 : ℝ)⁻¹ • (a + Complex.I • c) - (2 : ℝ)⁻¹ • (b + Complex.I • d) := by
    simp only [smul_add, smul_sub] <;> abel
  have minus (a b c d : TVec n m) :
      (2 : ℝ)⁻¹ • (a - b - Complex.I • (c - d)) =
        (2 : ℝ)⁻¹ • (a - Complex.I • c) - (2 : ℝ)⁻¹ • (b - Complex.I • d) := by
    simp only [smul_sub] <;> abel
  dsimp only [transport]
  rw [readSub, smul_sub (-Complex.I) z w, readSub, map_sub, map_sub,
    plus, minus] <;> rfl

private lemma transportAdd (A : Jacobian n m) (z w : CT n m) :
    transport A (z + w) = transport A z + transport A w := by
  rw [← sub_eq_iff_eq_add, ← transportSub, add_sub_cancel_right]

private lemma transportVertical (A : Jacobian n m) (hA : Blocks A) (w : BVec m) :
    transport A (0,toConj ((0 : BVec n),w)) = (0,toConj (A (0,w))) := by
  let v : TVec n m := (0,w)
  have hi : (-Complex.I) • toConj v = toConj (Complex.I • v) := by
    first
    | exact (conj_i v).symm
    | change toConj ((starRingEnd ℂ (-Complex.I)) • v) = _
      simp
    | change (starRingEnd ℂ (-Complex.I)) • v = Complex.I • v
      simp
  have h₀ : readReal ((0,toConj v) : CT n m) = v := by
    rw [readFormula]
    exact zero_add v
  have h₁ : readReal ((-Complex.I) • ((0,toConj v) : CT n m)) = Complex.I • v := by
    rw [readFormula]
    change (-Complex.I) • (0 : TVec n m) + ofConj ((-Complex.I) • toConj v) = _
    rw [smul_zero, hi, zero_add] <;> rfl
  have ev : Complex.I • v = ((0 : BVec n),Complex.I • w) :=
    Prod.ext (smul_zero _) rfl
  have he : A (Complex.I • v) = Complex.I • A v :=
    (congrArg A ev).trans (hA.fiber_i w)
  change transport A (0,toConj v) = (0,toConj (A v))
  dsimp only [transport]
  rw [h₀, h₁, he, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero, sub_neg_eq_add, halfAdd]

section Bracket

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F]

private def frontCom (A Y : TVec n m → CT n m) (c : CT n m → F)
    (p : TVec n m) : F :=
  act (A p).1 (ofConj (A p).2) (fun t => c (Y t)) p -
    act (Y p).1 (ofConj (Y p).2) (fun t => c (A t)) p

private def backCom (A Y : TVec n m → CT n m) (c : CT n m → F)
    (p : TVec n m) : F :=
  act (ofConj (A p).2) (A p).1 (fun t => c (Y t)) p -
    act (ofConj (Y p).2) (Y p).1 (fun t => c (A t)) p

end Bracket

/-- Commutator on s, z, conjugate s and conjugate z. Reading a conjugate
coordinate with ofConj conjugates the acting vector as well. -/
def bracket (A Y : TVec n m → CT n m) (p : TVec n m) : CT n m :=
  ((frontCom A Y (fun z => z.1.1) p,frontCom A Y (fun z => z.1.2) p),
    toConj (backCom A Y baseBar p,backCom A Y (fun z => (ofConj z.2).2) p))

def FieldRegular (A : TVec n m → CT n m) (p : TVec n m) : Prop :=
  ContDiffAt ℝ ∞ (fun t => (A t).1.1) p ∧
  ContDiffAt ℝ ∞ (fun t => (A t).1.2) p ∧
  ContDiffAt ℝ ∞ (fun t => baseBar (A t)) p ∧
  ContDiffAt ℝ ∞ (fun t => (ofConj (A t).2).2) p

section Geometry

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f)

def refPatch (i : X) : Patch n m f := ⟨G.t i,G.s i,G.adapted i⟩

lemma refFits (i j : X) : Patch.Fits (refPatch G i) (refPatch G j) := by
  intro y hi hj
  exact ⟨G.transition_smooth i j y hi hj,G.blocks i j y hi hj⟩

/-- A coordinate system compatible with the given atlas near x. -/
def AdaptedAt (i x : X) (c : Patch n m f) : Prop :=
  x ∈ (G.t i).source ∧ x ∈ c.t.source ∧
  Patch.Fits (refPatch G i) c ∧ Patch.Fits c (refPatch G i)

lemma atlasAdapted (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) : AdaptedAt G i x (refPatch G j) :=
  ⟨hi,hj,refFits G i j,refFits G j i⟩

def matrix (H : X → Lift n m) (i y : X) : RealFrame n m := G.framed i y (H y)

/-- Image of an actual centered tangent submodule in a fixed chart. -/
def InChart (i y : X) (D : Submodule ℂ (CT n m)) (z : CT n m) : Prop :=
  ∃ u : CT n m, u ∈ D ∧ transport (G.J y i y) u = z

/-- The lifting condition on germs of arbitrary smooth sections of the
vertical antiholomorphic tangent and of the operator's inverse image. -/
def BracketAt (d : X → QOp n m) (i x : X) : Prop :=
  ∀ A Y : TVec n m → CT n m,
    FieldRegular A (G.t i x) → FieldRegular Y (G.t i x) →
    (∀ᶠ t in 𝓝 (G.t i x), InChart G i ((G.t i).symm t) (Vbar n m) (A t)) →
    (∀ᶠ t in 𝓝 (G.t i x),
      InChart G i ((G.t i).symm t) (Ebar (d ((G.t i).symm t))) (Y t)) →
    InChart G i x (Ebar (d x)) (bracket A Y (G.t i x))

def Lifting (d : X → QOp n m) : Prop :=
  ∀ i x, x ∈ (G.t i).source → BracketAt G d i x

def LocalMixed (H : X → Lift n m) (i x : X) (c : Patch n m f)
    (E : CoordBasis n) (W : CoordBasis m) : Prop :=
  Patch.Equation c (Patch.reexpress (refPatch G i) c (matrix G H i)) x E W

/-- Mixed relative holomorphy tests all adapted coordinate systems and
all base and fiber frames. -/
def MixedRelativelyHolomorphic (H : X → Lift n m) : Prop :=
  ∀ (i x : X) (c : Patch n m f), AdaptedAt G i x c →
    ∀ E W, LocalMixed G H i x c E W

private lemma representsAt (d : X → QOp n m) (H : X → Lift n m)
    (h : G.Inducing d H) (y : X) : Represents (d y) (H y) :=
  fun b => (h.2 y b).2.2

private lemma liftSpec (d : X → QOp n m) (H : X → Lift n m)
    (hH : G.Inducing d H) (y : X) (b : BVec n) :
    H y (toConj b) ∈ Ebar (d y) ∧
    (H y (toConj b)).1.1 = 0 ∧ baseBar (H y (toConj b)) = b := by
  have h := hH.2 y (toConj b)
  exact ⟨h.1, (projSpec (H y (toConj b)) b).mp h.2.1⟩

private lemma frameFirst (d : X → QOp n m) (H : X → Lift n m)
    (hH : G.Inducing d H) (i y : X) (hi : y ∈ (G.t i).source) (b : BVec n) :
    (matrix G H i y b).1 = b := by
  have e (w : BVec n) : (realLift (H y) w).1 = w := by
    have h := liftSpec G d H hH y w
    change (readReal (H y (toConj w))).1 = w
    rw [readFormula]
    change (H y (toConj w)).1.1 + baseBar (H y (toConj w)) = w
    rw [h.2.1, h.2.2, zero_add]
  change (G.framed i y (H y) b).1 = b
  rw [G.framed_overlap y i y (G.center y) hi (H y) b,
    G.framed_self, (G.blocks y i y (G.center y) hi).first, e]
  exact Patch.baseLeft (refPatch G i) (refPatch G y)
    (refFits G i y) (refFits G y i) y hi (G.center y) b

/-- The vertical distribution is preserved by the actual coordinate
Jacobian, in both directions. -/
lemma verticalInChart (i y : X) (hi : y ∈ (G.t i).source) (z : CT n m) :
    InChart G i y (Vbar n m) z ↔ z ∈ Vbar n m := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,rfl⟩ := pureVertical hu
    rw [transportVertical _ (G.blocks y i y (G.center y) hi) w]
    exact (verticalSpec _).mpr
      ⟨rfl,(G.vertical_change y i y (G.center y) hi 1 w).1⟩
  · intro hz
    obtain ⟨w,rfl⟩ := pureVertical hz
    let v := G.J i y y (0,w)
    have hv : ((0 : BVec n),v.2) = v :=
      Prod.ext (G.vertical_change i y y hi (G.center y) 1 w).1.symm rfl
    refine ⟨(0,toConj ((0 : BVec n),v.2)),
      (verticalSpec _).mpr ⟨rfl,rfl⟩,?_⟩
    rw [transportVertical _ (G.blocks y i y (G.center y) hi) v.2, hv]
    have he : G.J y i y v = ((0 : BVec n),w) := by
      dsimp only [v]
      rw [G.J_chain i y i y hi (G.center y) hi, G.J_self i y hi]
    rw [he]

private def lifted (H : X → Lift n m) (i y : X) (b : BVec n) : CT n m :=
  (antiPart (matrix G H i y) b,toConj (holPart (matrix G H i y) b))

private lemma liftedTransport (H : X → Lift n m) (i y : X)
    (hi : y ∈ (G.t i).source) (b : BVec n) :
    lifted G H i y b = transport (G.J y i y)
      (H y (toConj (basePart (G.J i y y) b))) :=
  reframe_components (G.J y i y) (G.J i y y)
    (G.blocks i y y hi (G.center y)) (H y) b

private lemma liftedSpec (d : X → QOp n m) (H : X → Lift n m)
    (hH : G.Inducing d H) (i y : X) (hi : y ∈ (G.t i).source) (b : BVec n) :
    (lifted G H i y b).1 = (0,G.coeff d i y b) ∧
    baseBar (lifted G H i y b) = b := by
  have h := frameFirst G d H hH i y hi
  constructor
  · apply Prod.ext
    · change (2 : ℝ)⁻¹ • ((matrix G H i y b).1 +
        Complex.I • (matrix G H i y (Complex.I • b)).1) = (0 : BVec n)
      rw [h, h, smul_smul, Complex.I_mul_I, neg_one_smul,
        add_neg_cancel, smul_zero]
    · exact G.representative_coeff d i y hi (H y) (representsAt G d H hH y) b
  · change (holPart (matrix G H i y) b).1 = b
    rw [holPart_apply]
    change (2 : ℝ)⁻¹ • ((matrix G H i y b).1 -
      Complex.I • (matrix G H i y (Complex.I • b)).1) = b
    rw [h, h, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, halfAdd]

/-- Identify the complete inverse-image distribution with the horizontal
graph plus the free conjugate vertical block. Exactness of the restricted
differential is supplied by the smooth gluing theorem. -/
lemma planeInChart (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i y : X) (hi : y ∈ (G.t i).source) (z : CT n m) :
    InChart G i y (Ebar (d y)) z ↔ z.1 = (0,G.coeff d i y (baseBar z)) := by
  have hk := ((NzLean.ComplexGeometry.smoothGluingOfInducingLifts.{u,v,0}
    f G d hd).1 y).2.2.2.1
  constructor
  · rintro ⟨v,hv,rfl⟩
    let b := basePart (G.J y i y) (baseBar v)
    let u := H y (toConj (baseBar v))
    have hu := liftSpec G d H hH y (baseBar v)
    have h₀ : baseBar (v - u) = 0 := by
      change baseBar v - baseBar u = 0
      exact sub_eq_zero.mpr hu.2.2.symm
    have hker : v - u ∈ Vbar n m := by
      rw [← hk]
      let w : Ebar (d y) := ⟨v - u, (Ebar (d y)).sub_mem hv hu.1⟩
      refine ⟨w, ?_, rfl⟩
      change restricted (d y) w = 0
      exact congrArg (fun q : BVec n => toConj q) h₀
    have eb : basePart (G.J i y y) b = baseBar v :=
      Patch.baseLeft (refPatch G y) (refPatch G i)
        (refFits G y i) (refFits G i y) y (G.center y) hi (baseBar v)
    have em : transport (G.J y i y) u = lifted G H i y b := by
      rw [liftedTransport G H i y hi b, eb]
    have hdiff : transport (G.J y i y) v - lifted G H i y b ∈ Vbar n m := by
      apply (verticalInChart G i y hi _).mp
      exact ⟨v-u,hker,by rw [transportSub, em]⟩
    obtain ⟨h₁,h₂⟩ := (verticalSub _ _).mp hdiff
    have hs := liftedSpec G d H hH i y hi b
    rw [h₁, h₂, hs.2, hs.1]
  · intro hz
    let b := baseBar z
    have hs := liftedSpec G d H hH i y hi b
    have hdiff : z - lifted G H i y b ∈ Vbar n m :=
      (verticalSub _ _).mpr ⟨hz.trans hs.1.symm,hs.2.symm⟩
    obtain ⟨v,hv,he⟩ := (verticalInChart G i y hi _).mpr hdiff
    have hv' : v ∈ Ebar (d y) := by
      rw [← hk] at hv
      obtain ⟨w,_,hw⟩ := hv
      rw [← hw]
      exact w.property
    let u := H y (toConj (basePart (G.J i y y) b))
    have hu : u ∈ Ebar (d y) :=
      (liftSpec G d H hH y (basePart (G.J i y y) b)).1
    have htr : transport (G.J y i y) u = lifted G H i y b :=
      (liftedTransport G H i y hi b).symm
    exact ⟨v+u,(Ebar (d y)).add_mem hv' hu,by
      rw [transportAdd, he, htr, sub_add_cancel]⟩

/-- The smooth quotient coefficient in the fixed reference chart. -/
def opAt (d : X → QOp n m) (i : X) (t : TVec n m) (b : BVec n) : BVec m :=
  G.coeff d i ((G.t i).symm t) b

private lemma opSmooth (d : X → QOp n m) (hd : G.SmoothD d)
    (i x : X) (hi : x ∈ (G.t i).source) (b : BVec n) :
    ContDiffAt ℝ ∞ (fun t => opAt G d i t b) (G.t i x) := by
  have e : ContDiffAt ℝ ∞ (fun t : TVec n m => (t,b)) (G.t i x) :=
    contDiffAt_id.prodMk contDiffAt_const
  have he := (hd i x hi b).comp (G.t i x) e
  exact he

/-- For arbitrary section germs the holomorphic vertical block of the
bracket is the vertical Dolbeault derivative plus the graph applied to
the bracket's conjugate base block. -/
private lemma bracketValue (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (hi : x ∈ (G.t i).source)
    (A Y : TVec n m → CT n m) (hY : FieldRegular Y (G.t i x))
    (ha : ∀ᶠ t in 𝓝 (G.t i x), A t ∈ Vbar n m)
    (hy : ∀ᶠ t in 𝓝 (G.t i x), (Y t).1 = (0,opAt G d i t (baseBar (Y t)))) :
    ((bracket A Y (G.t i x)).1 =
        (0,opAt G d i (G.t i x) (baseBar (bracket A Y (G.t i x)))) ↔
      dbar (fun t => opAt G d i t (baseBar (Y (G.t i x)))) (G.t i x)
        (0,(ofConj (A (G.t i x)).2).2) = 0) := by
  let p := G.t i x
  let g := opAt G d i
  let v (t : TVec n m) := baseBar (Y t)
  let w : TVec n m := (0,(ofConj (A p).2).2)
  let L := antiMatrix (matrix G H i x)
  have hL (b : BVec n) : g p b = L b := by
    change G.coeff d i ((G.t i).symm (G.t i x)) b = _
    rw [(G.t i).left_inv hi]
    exact (G.representative_coeff d i x hi (H x)
      (representsAt G d H hH x) b).symm
  have hg : DifferentiableAt ℝ (fun q : TVec n m × BVec n => g q.1 q.2)
      (p,v p) := (hd i x hi (v p)).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v p := hY.2.2.1.differentiableAt (by simp)
  have chain := antiRule g v p hg hv L hL (antiMatrixI (matrix G H i x))
  have hA := (verticalSpec (A p)).mp ha.self_of_nhds
  have hB : ofConj (A p).2 = w := Prod.ext hA.2 rfl
  have a₀ : (fun t => (A t).1.1) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    ha.mono fun t h => congrArg Prod.fst ((verticalSpec (A t)).mp h).1
  have a₁ : (fun t => (A t).1.2) =ᶠ[𝓝 p] fun _ => (0 : BVec m) :=
    ha.mono fun t h => congrArg Prod.snd ((verticalSpec (A t)).mp h).1
  have a₂ : (fun t => baseBar (A t)) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    ha.mono fun t h => ((verticalSpec (A t)).mp h).2
  have y₀ : (fun t => (Y t).1.1) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    hy.mono fun _ h => congrArg Prod.fst h
  have y₁ : (fun t => (Y t).1.2) =ᶠ[𝓝 p] fun t => g t (v t) :=
    hy.mono fun _ h => by
      have hs := congrArg Prod.snd h
      exact hs
  have e₀ : (bracket A Y p).1.1 = 0 := by
    change act (A p).1 (ofConj (A p).2) (fun t => (Y t).1.1) p -
      act (Y p).1 (ofConj (Y p).2) (fun t => (A t).1.1) p = _
    rw [zeroAct _ _ y₀, zeroAct _ _ a₀, sub_zero]
  have e₁ : (bracket A Y p).1.2 = dbar (fun t => g t (v t)) p w := by
    change act (A p).1 (ofConj (A p).2) (fun t => (Y t).1.2) p -
      act (Y p).1 (ofConj (Y p).2) (fun t => (A t).1.2) p = _
    rw [zeroAct _ _ a₁, sub_zero, hA.1, hB]
    unfold act
    rw [map_zero, barOrigin, sub_zero, zero_add, barCongr y₁ chain.1 w]
  have e₂ : baseBar (bracket A Y p) = fderiv ℝ v p w - dbar v p w := by
    change act (ofConj (A p).2) (A p).1 v p -
      act (ofConj (Y p).2) (Y p).1 (fun t => baseBar (A t)) p = _
    rw [zeroAct _ _ a₂, sub_zero, hA.1, hB]
    unfold act
    rw [barOrigin, add_zero]
  have e : (bracket A Y p).1.2 =
      dbar (fun t => g t (v p)) p w + g p (baseBar (bracket A Y p)) := by
    rw [e₁, chain.2 w, e₂]
  change (bracket A Y p).1 = (0,g p (baseBar (bracket A Y p))) ↔
    dbar (fun t => g t (v p)) p w = 0
  constructor
  · intro h
    have h' := congrArg Prod.snd h
    change (bracket A Y p).1.2 = g p (baseBar (bracket A Y p)) at h'
    rw [e] at h'
    exact add_right_cancel (h'.trans (zero_add _).symm)
  · intro h
    apply Prod.ext
    · exact e₀
    · change (bracket A Y p).1.2 = g p (baseBar (bracket A Y p))
      rw [e, h, zero_add]

/-- Constant vertical and base coordinate fields prove necessity. The
varying-section calculation proves sufficiency. -/
private lemma bracketTest (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (hi : x ∈ (G.t i).source) :
    BracketAt G d i x ↔ ∀ (b : BVec n) (w : BVec m),
      dbar (fun t => opAt G d i t b) (G.t i x) (0,w) = 0 := by
  let p := G.t i x
  have ev : ∀ᶠ t in 𝓝 p, (G.t i).symm t ∈ (G.t i).source := by
    filter_upwards [(G.t i).open_target.mem_nhds ((G.t i).map_source hi)] with t ht
    exact (G.t i).map_target ht
  have out (z : CT n m) : InChart G i x (Ebar (d x)) z ↔
      z.1 = (0,opAt G d i p (baseBar z)) := by
    change InChart G i x (Ebar (d x)) z ↔
      z.1 = (0,G.coeff d i ((G.t i).symm (G.t i x)) (baseBar z))
    rw [(G.t i).left_inv hi]
    exact planeInChart G d hd H hH i x hi z
  constructor
  · intro h b w
    let A : TVec n m → CT n m := fun _ => (0,toConj ((0 : BVec n),w))
    let Y : TVec n m → CT n m := fun t => ((0,opAt G d i t b),toConj (b,(0 : BVec m)))
    have hA : FieldRegular A p :=
      ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩
    have hY : FieldRegular Y p :=
      ⟨contDiffAt_const,opSmooth G d hd i x hi b,contDiffAt_const,contDiffAt_const⟩
    have ha : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m :=
      Filter.Eventually.of_forall fun _ => (verticalSpec _).mpr ⟨rfl,rfl⟩
    have hy : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,opAt G d i t (baseBar (Y t))) :=
      Filter.Eventually.of_forall fun _ => rfl
    have r := h A Y hA hY
      ((ev.and ha).mono fun t ht => (verticalInChart G i _ ht.1 (A t)).mpr ht.2)
      ((ev.and hy).mono fun t ht =>
        (planeInChart G d hd H hH i _ ht.1 (Y t)).mpr ht.2)
    exact (bracketValue G d hd H hH i x hi A Y hY ha hy).mp ((out _).mp r)
  · intro h A Y _ hY ha hy
    have hv : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m :=
      (ev.and ha).mono fun t ht => (verticalInChart G i _ ht.1 (A t)).mp ht.2
    have he : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,opAt G d i t (baseBar (Y t))) :=
      (ev.and hy).mono fun t ht =>
        (planeInChart G d hd H hH i _ ht.1 (Y t)).mp ht.2
    exact (out _).mpr ((bracketValue G d hd H hH i x hi A Y hY hv he).mpr (h _ _))

/-- The inducing connection has the operator's coefficient germ. This
uses equality of representatives in the fixed frame on a neighborhood. -/
private lemma columnD (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (hi : x ∈ (G.t i).source) (b : BVec n) :
    DifferentiableAt ℝ (Patch.column (refPatch G i) (matrix G H i) x b) (G.t i x).2 ∧
    ∀ w, dbar (Patch.column (refPatch G i) (matrix G H i) x b) (G.t i x).2 w =
      dbar (fun t => opAt G d i t b) (G.t i x) (0,w) := by
  let p := G.t i x
  let g (t : TVec n m) := opAt G d i t b
  have hg : DifferentiableAt ℝ g p :=
    (opSmooth G d hd i x hi b).differentiableAt (by simp)
  have hs := hg.comp p.2 (sliceD p.1 p.2).differentiableAt
  have he : Patch.column (refPatch G i) (matrix G H i) x b =ᶠ[𝓝 p.2]
      fun z => g (p.1,z) := by
    have hu : ∀ᶠ t in 𝓝 p, t ∈ (G.t i).target :=
      (G.t i).open_target.mem_nhds ((G.t i).map_source hi)
    have ht : Tendsto (fun z : BVec m => (p.1,z)) (𝓝 p.2) (𝓝 p) :=
      (sliceD p.1 p.2).continuousAt.tendsto
    refine (ht.eventually hu).mono ?_
    intro z hz
    exact G.representative_coeff d i _ ((G.t i).map_target hz) _
      (representsAt G d H hH _) b
  refine ⟨(hs.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt,fun w => ?_⟩
  exact (barCongr he hs w).trans
    (dbar_verticalSlice (f := g) (b := p.1) (z := p.2) hg w)

private lemma referenceCriterion (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (hi : x ∈ (G.t i).source) :
    Patch.Vanishes (refPatch G i) (matrix G H i) x ↔ BracketAt G d i x := by
  rw [bracketTest G d hd H hH i x hi]
  constructor
  · intro h b w
    exact ((columnD G d hd H hH i x hi b).2 w).symm.trans (h b w)
  · intro h b w
    exact ((columnD G d hd H hH i x hi b).2 w).trans (h b w)

/-- Reexpressing the lift from chart i to chart j really gives the
same lift's coefficients in j on the fiber germ. -/
lemma columnsInAtlas (H : X → Lift n m) (i j x : X)
    (hi : x ∈ (G.t i).source) (hj : x ∈ (G.t j).source) (u : BVec n) :
    Patch.column (refPatch G j)
      (Patch.reexpress (refPatch G i) (refPatch G j) (matrix G H i)) x u
      =ᶠ[𝓝 (G.t j x).2] Patch.column (refPatch G j) (matrix G H j) x u := by
  filter_upwards [Patch.fiberNear (refPatch G j) (refPatch G i) x hj hi] with z hz
  let y := (G.t j).symm ((G.t j x).1,z)
  have hy : y ∈ (G.t j).source := (G.t j).map_target hz.1
  have hy' : y ∈ (G.t i).source := hz.2
  have h : Patch.reexpress (refPatch G i) (refPatch G j) (matrix G H i) y =
      matrix G H j y := by
    apply LinearMap.ext
    intro b
    exact (G.framed_overlap i j y hy' hy (H y) b).symm
  change (antiPart (Patch.reexpress (refPatch G i) (refPatch G j)
    (matrix G H i) y) u).2 = (antiPart (matrix G H j y) u).2
  rw [h]

/-- The bracket criterion in any actual compatible coordinate system. -/
lemma coordinateTest (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (c : Patch n m f) (hc : AdaptedAt G i x c)
    (E : CoordBasis n) (W : CoordBasis m) :
    LocalMixed G H i x c E W ↔ BracketAt G d i x := by
  have h := Patch.equationIff (refPatch G i) c hc.2.2.1 hc.2.2.2
    x hc.1 hc.2.1 (matrix G H i)
    (fun y hy => frameFirst G d H hH i y hy)
    (fun u => (columnD G d hd H hH i x hc.1 u).1) E W
  exact h.trans (referenceCriterion G d hd H hH i x hc.1)

lemma bracketOverlap (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i j x : X) (hi : x ∈ (G.t i).source) (hj : x ∈ (G.t j).source) :
    BracketAt G d i x ↔ BracketAt G d j x := by
  have h := Patch.changeIff (refPatch G i) (refPatch G j)
    (refFits G i j) (refFits G j i) x hi hj (matrix G H i)
    (fun y hy => frameFirst G d H hH i y hy)
    (fun u => (columnD G d hd H hH i x hi u).1)
  have h' : Patch.Vanishes (refPatch G j)
      (Patch.reexpress (refPatch G i) (refPatch G j) (matrix G H i)) x ↔
      Patch.Vanishes (refPatch G j) (matrix G H j) x := by
    have eq (u : BVec n) (w : BVec m) :=
      barCongr (columnsInAtlas G H i j x hi hj u)
        (columnD G d hd H hH j x hj u).1 w
    constructor
    · intro hz u w
      exact (eq u w).symm.trans (hz u w)
    · intro hz u w
      exact (eq u w).trans (hz u w)
  exact (referenceCriterion G d hd H hH i x hi).symm.trans
    (h.symm.trans (h'.trans (referenceCriterion G d hd H hH j x hj)))

/-- Pointwise independence of the inducing lift, reference chart,
adapted coordinates and choices of bases. -/
lemma independent (d : X → QOp n m) (hd : G.SmoothD d)
    (H K : X → Lift n m) (hH : G.Inducing d H) (hK : G.Inducing d K)
    (i j x : X) (c c' : Patch n m f)
    (hc : AdaptedAt G i x c) (hc' : AdaptedAt G j x c')
    (E E' : CoordBasis n) (W W' : CoordBasis m) :
    LocalMixed G H i x c E W ↔ LocalMixed G K j x c' E' W' :=
  (coordinateTest G d hd H hH i x c hc E W).trans
    ((bracketOverlap G d hd H hH i j x hc.1 hc'.1).trans
      (coordinateTest G d hd K hK j x c' hc' E' W').symm)

private def axes (k : ℕ) : CoordBasis k := Pi.basisFun ℂ (Fin k)

/-- The equivalence for each individual inducing connection is local. -/
lemma forInducing (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H) :
    Lifting G d ↔ MixedRelativelyHolomorphic G H := by
  constructor
  · intro h i x c hc E W
    exact (coordinateTest G d hd H hH i x c hc E W).mpr (h i x hc.1)
  · intro h i x hi
    have hc := atlasAdapted G i i x hi hi
    exact (coordinateTest G d hd H hH i x (refPatch G i) hc (axes n) (axes m)).mp
      (h i x (refPatch G i) hc (axes n) (axes m))

/-- Li–Sheng, Lemma 2.9. The global existence argument uses the smooth
partition-of-unity construction for the actual quotient splitting.
The last two clauses record the pointwise bracket calculation and
independence under changes of both lift and adapted coordinates. -/
theorem lemma29 [T2Space X] [SecondCountableTopology X]
    (d : X → QOp n m) (hd : G.SmoothD d) :
    (Lifting G d ↔ ∀ H, G.Inducing d H → MixedRelativelyHolomorphic G H) ∧
    (Lifting G d ↔ ∃ H, G.Inducing d H ∧ MixedRelativelyHolomorphic G H) ∧
    (∀ H, G.Inducing d H →
      (Lifting G d ↔ MixedRelativelyHolomorphic G H)) ∧
    (∀ H, G.Inducing d H → ∀ (i x : X) (c : Patch n m f),
      AdaptedAt G i x c → ∀ (E : CoordBasis n) (W : CoordBasis m),
        (BracketAt G d i x ↔ LocalMixed G H i x c E W)) ∧
    (∀ H K, G.Inducing d H → G.Inducing d K →
      ∀ (i j x : X) (c c' : Patch n m f),
        AdaptedAt G i x c → AdaptedAt G j x c' →
        ∀ (E E' : CoordBasis n) (W W' : CoordBasis m),
          LocalMixed G H i x c E W ↔ LocalMixed G K j x c' E' W') := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (TVec n m) X
  obtain ⟨H₀,h₀⟩ :=
    (NzLean.ComplexGeometry.smoothGluingOfInducingLifts.{u,v,0} f G d hd).2.2
      (inferInstance : T2Space X) (inferInstance : SigmaCompactSpace X)
  have test (H : X → Lift n m) (hH : G.Inducing d H) :
      Lifting G d ↔ MixedRelativelyHolomorphic G H :=
    forInducing G d hd H hH
  refine ⟨⟨fun h H hH => (test H hH).mp h,
    fun h => (test H₀ h₀).mpr (h H₀ h₀)⟩,
    ⟨fun h => ⟨H₀,h₀,(test H₀ h₀).mp h⟩,?_⟩,test,?_,?_⟩
  · rintro ⟨H,hH,hm⟩
    exact (test H hH).mpr hm
  · intro H hH i x c hc E W
    exact (coordinateTest G d hd H hH i x c hc E W).symm
  · intro H K hH hK i j x c c' hc hc' E E' W W'
    exact independent G d hd H K hH hK i j x c c' hc hc' E E' W W'

end Geometry

end NzLean.ComplexGeometry.CoordinateLifting29

end