import ComplexFiberBundle.Geometry.PeriodMaps.PeriodDifferential
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open scoped BigOperators ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.PeriodCoordinates

namespace NzLean.VariationNonabelianHodgeStructure.GaussManin615

/-
Source arXiv:2602.13838v3, §6, Proposition 6.15 (prop:GM_lift),
equation GM_10. The parent result is Proposition 6.15.

The independent upper triangular entries are the coordinates on Siegel
space. Fin k reindexes the paper's indices starting at zero. A pair of
real vectors records the real and imaginary parts of a complex vector.
The moving-period derivative comes from PeriodDifferential. The quotient
projection and canonical Dolbeault operator from DolbeaultOperator identify
the difference of the two operators in the holomorphic cotangent chart.

The construction of the moduli spaces and the nonabelian Hodge
comparison for arbitrary curve families in Theorems 1.16 and 6.32
remains a separate problem.
-/

abbrev IJ (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}
abbrev VecR (k : ℕ) := Fin k → ℝ
abbrev VecC (k : ℕ) := Fin k → ℂ
abbrev PairR (k : ℕ) := VecR k × VecR k
abbrev PointR (k : ℕ) := Coordinates (VecR k)
abbrev EndR (k : ℕ) := VecR k →L[ℝ] VecR k
abbrev BaseC (k : ℕ) := IJ k → ℂ
abbrev FibreC (k : ℕ) := VecC k × VecC k
abbrev TangentC (k : ℕ) := BaseC k × FibreC k

variable {k : ℕ}

def kronecker (i j : Fin k) : ℝ := if i = j then 1 else 0

def entry (e : IJ k) (m n : Fin k) : ℝ :=
  (kronecker e.1.1 m * kronecker e.1.2 n +
    kronecker e.1.2 m * kronecker e.1.1 n) /
    (1 + kronecker e.1.1 e.1.2)

/-- The real matrix Vᵢⱼ acting on columns. Its complexification acts
on the real and imaginary parts separately. -/
def vij (e : IJ k) : EndR k :=
  ({ toFun := fun x m => ∑ n, entry e m n * x n
     map_add' := by
       intro x y
       funext m
       simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intro c x
       funext m
       simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro n _
       ring } : VecR k →ₗ[ℝ] VecR k).toContinuousLinearMap

theorem entry_symmetric (e : IJ k) (m n : Fin k) :
    entry e m n = entry e n m := by
  unfold entry
  ring

/-- Assemble a real matrix from the corresponding parts of the
independent entries of the symmetric period matrix. -/
def matrixPart (k : ℕ) (g : ℂ →L[ℝ] ℝ) : BaseC k →L[ℝ] EndR k where
  toFun b := ∑ e, g (b e) • vij e
  map_add' := by
    intro b c
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r b
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum]
  cont := by
    change Continuous (fun b : BaseC k => ∑ e : IJ k, g (b e) • vij e)
    fun_prop

abbrev px (k : ℕ) := matrixPart k Complex.reCLM
abbrev py (k : ℕ) := matrixPart k Complex.imCLM

def axis (e : IJ k) : BaseC k := fun j => if j = e then 1 else 0

private theorem part_axis (e : IJ k) (g : ℂ →L[ℝ] ℝ) (c : ℂ) :
    matrixPart k g (c • axis e) = g c • vij e := by
  change (∑ j : IJ k, g ((c • axis e) j) • vij j) = _
  rw [Finset.sum_eq_single e]
  · simp [axis]
  · intro j _ h
    simp [axis, h]
  · simp

private theorem axis_parts (e : IJ k) :
    px k (axis e) = vij e ∧ py k (axis e) = 0 ∧
    px k (Complex.I • axis e) = 0 ∧ py k (Complex.I • axis e) = vij e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [one_smul, (show Complex.reCLM 1 = 1 from rfl)] using
      part_axis e Complex.reCLM 1
  · simpa only [one_smul, zero_smul, (show Complex.imCLM 1 = 0 from rfl)] using
      part_axis e Complex.imCLM 1
  · simpa only [zero_smul, (show Complex.reCLM Complex.I = 0 from rfl)] using
      part_axis e Complex.reCLM Complex.I
  · simpa only [one_smul, (show Complex.imCLM Complex.I = 1 from rfl)] using
      part_axis e Complex.imCLM Complex.I

/-- Positive definiteness of the imaginary part in symmetric coordinates. -/
def Siegel (b : BaseC k) : Prop :=
  ∀ x : VecR k, x ≠ 0 → 0 < ∑ m, x m * py k b x m

private theorem unit_py (b : BaseC k) (hb : Siegel b) : IsUnit (py k b) := by
  have hinj : Function.Injective (py k b) := by
    intro x y hxy
    by_contra hn
    have hp := hb (x - y) (sub_ne_zero.mpr hn)
    rw [map_sub, hxy, sub_self] at hp
    simp at hp
  let f := (py k b).toLinearMap
  have hiff : Function.Injective f ↔ Function.Surjective f :=
    LinearMap.injective_iff_surjective
  have hf : Function.Bijective f := ⟨hinj, hiff.mp hinj⟩
  let e := LinearEquiv.ofBijective f hf
  refine ⟨⟨py k b, e.symm.toLinearMap.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply x
  · apply ContinuousLinearMap.ext
    intro x
    exact e.symm_apply_apply x

/-- Inverse period coordinates at fixed logarithmic periods (ξ,η). -/
def qpAt (b : BaseC k) (z : PointR k) : PointR k :=
  horizontalCoordinates (px k b) (py k b) z

/-- Every cotangent coordinate pair occurs in the fixed-period chart. -/
theorem qpAt_surjective (b : BaseC k) (hb : Siegel b) :
    Function.Surjective (qpAt b) := by
  obtain ⟨y, hy⟩ := unit_py b hb
  have hi : Ring.inverse (↑y : EndR k) = (↑(y⁻¹) : EndR k) := by simp
  have hl (v : VecR k) : (↑(y⁻¹) : EndR k) ((↑y : EndR k) v) = v :=
    congrArg (fun A : EndR k => A v) y.inv_val
  have hr (v : VecR k) : (↑(y : (EndR k)ˣ) : EndR k) ((↑(y⁻¹) : EndR k) v) = v :=
    congrArg (fun A : EndR k => A v) y.val_inv
  intro a
  let s := (↑(y⁻¹) : EndR k) a.1.2
  refine ⟨((s, -a.2.1), (a.1.1 - px k b s,
    px k b a.2.1 - py k b a.2.2)), ?_⟩
  simp only [qpAt, horizontalCoordinates, s, ← hy, hi, map_neg,
    neg_neg, sub_add_cancel, sub_sub_cancel, hl, hr]

/-- Real-linear identification of a real pair with its complex column. -/
def packC (k : ℕ) : PairR k →L[ℝ] VecC k :=
  ({ toFun := fun p j => component (LinearMap.proj j : VecR k →ₗ[ℝ] ℝ) p
     map_add' := by
       intro p q
       funext j
       apply Complex.ext <;> simp [component]
     map_smul' := by
       intro c p
       funext j
       apply Complex.ext <;> simp [component] } :
    PairR k →ₗ[ℝ] VecC k).toContinuousLinearMap

def velocity (b : BaseC k) (z : PointR k) (u : BaseC k) : PointR k :=
  deriv (fun t : ℝ => qpAt (b + t • u) z) 0

def holPair (r s : PairR k) : VecC k :=
  fun j => holVariation (packC k r j) (packC k s j)

def antiPair (r s : PairR k) : VecC k :=
  fun j => star (holVariation (star (packC k r j)) (star (packC k s j)))

/-- Both blocks come from real horizontal velocities. The second block
stores the conjugates of the coefficients of the barred vectors, as
required by the conjugate tangent module. -/
def column (b : BaseC k) (z : PointR k) (e : IJ k) : FibreC k × FibreC k :=
  let r := velocity b z (axis e)
  let s := velocity b z (Complex.I • axis e)
  ((holPair r.1 s.1, holPair r.2 s.2),
    (antiPair r.1 s.1, antiPair r.2 s.2))

/-- Vᵢⱼ Πᵧ⁻¹ qᵧ. -/
def qTerm (b : BaseC k) (q : PairR k) (e : IJ k) : VecC k :=
  fun j => (vij e (Ring.inverse (py k b) q.2) j : ℂ)

/-- (i/2) Πᵧ⁻¹ Vᵢⱼ p. -/
def pTerm (b : BaseC k) (p : PairR k) (e : IJ k) : VecC k :=
  (Complex.I / 2) • packC k
    (Ring.inverse (py k b) (vij e p.1), Ring.inverse (py k b) (vij e p.2))

/-- Differentiate the inverse period coordinates at fixed ξ and η.
The four coefficients are obtained from the real derivatives in the
coordinate direction and its imaginary multiple. -/
private theorem column_eq (b : BaseC k) (hb : Siegel b) (z : PointR k) (e : IJ k) :
    column b z e =
      ((qTerm b (qpAt b z).1 e, pTerm b (qpAt b z).2 e),
        (0, fun j => star (-(pTerm b (qpAt b z).2 e j)))) := by
  obtain ⟨y, hy⟩ := unit_py b hb
  obtain ⟨hx, hy0, hx0, hyI⟩ := axis_parts e
  have hi : Ring.inverse (↑y : EndR k) = (↑(y⁻¹) : EndR k) := by simp
  have hr : velocity b z (axis e) =
      deriv (fun t : ℝ => horizontalCoordinates (px k b + t • vij e)
        ((↑y : EndR k) + t • (0 : EndR k)) z) 0 := by
    simp only [velocity, qpAt, map_add, map_smul, hx, hy0, hy]
  have hs : velocity b z (Complex.I • axis e) =
      deriv (fun t : ℝ => horizontalCoordinates (px k b + t • (0 : EndR k))
        ((↑y : EndR k) + t • vij e) z) 0 := by
    simp only [velocity, qpAt, map_add, map_smul, hx0, hyI, hy]
  have hq : Ring.inverse (py k b) (qpAt b z).1.2 = z.1.1 := by
    change Ring.inverse (py k b) (py k b z.1.1) = _
    rw [← hy, hi]
    exact congrArg (fun A : EndR k => A z.1.1) y.inv_val
  have h (j : Fin k) := gaussManin_coefficients (px k b) (vij e) y z
    (LinearMap.proj j : VecR k →ₗ[ℝ] ℝ)
  dsimp only [column]
  rw [hr, hs]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext j
    unfold qTerm
    rw [hq]
    exact (h j).1
  · funext j
    unfold pTerm qpAt
    rw [← hy, hi]
    exact (h j).2.2.1
  · funext j
    have hz := congrArg (star : ℂ → ℂ) (h j).2.1
    rw [star_zero] at hz
    exact hz
  · funext j
    unfold pTerm qpAt
    rw [← hy, hi]
    exact congrArg (star : ℂ → ℂ) (h j).2.2.2

private theorem conjugate_last (b : BaseC k) (p : PairR k) (e : IJ k) :
    (fun j => star (-(pTerm b p e j))) = pTerm b (p.1, -p.2) e := by
  funext j
  let A := Ring.inverse (py k b)
  change star (-(Complex.I / 2 *
    (⟨A (vij e p.1) j, A (vij e p.2) j⟩ : ℂ))) =
      Complex.I / 2 * (⟨A (vij e p.1) j, A (vij e (-p.2)) j⟩ : ℂ)
  apply Complex.ext <;>
    simp [Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

/-- Complex-linear extension of a list of vertical coordinate columns. -/
def expandColumns (a : IJ k → FibreC k) : BaseC k →ₗ[ℂ] FibreC k where
  toFun u := ∑ e, u e • a e
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]

private theorem expand_axis (a : IJ k → FibreC k) (e : IJ k) :
    expandColumns a (axis e) = a e := by
  change (∑ j : IJ k, axis e j • a j) = _
  rw [Finset.sum_eq_single e]
  · simp [axis]
  · intro j _ h
    simp [axis, h]
  · simp

/-- The components of D of the conjugate period matrix on the
conjugate base tangent space. -/
def dbarPeriod (k : ℕ) : Conj (BaseC k) →ₗ[ℂ] BaseC k where
  toFun v e := star (ofConj v e)
  map_add' v w := by
    funext e
    exact star_add (ofConj v e) (ofConj w e)
  map_smul' c v := by
    funext e
    change star (star c * ofConj v e) = c * star (ofConj v e)
    rw [star_mul, star_star, mul_comm]

private theorem dbar_axis (e : IJ k) :
    dbarPeriod k (toConj (axis e)) = axis e := by
  funext j
  change star (axis e j) = axis e j
  by_cases h : j = e <;> simp [axis, h]

def holBlock (b : BaseC k) (z : PointR k) : BaseC k →ₗ[ℂ] TangentC k :=
  (LinearMap.id : BaseC k →ₗ[ℂ] BaseC k).prod
    (expandColumns (fun e => (column b z e).1))

def antiBlock (b : BaseC k) (z : PointR k) : Conj (BaseC k) →ₗ[ℂ] TangentC k :=
  (LinearMap.inr ℂ (BaseC k) (FibreC k)).comp
    ((expandColumns (fun e => (column b z e).2)).comp (dbarPeriod k))

def reflectBlock (A : Conj (BaseC k) →ₗ[ℂ] TangentC k) :
    BaseC k →ₗ[ℂ] Conj (TangentC k) where
  toFun u := toConj (A (toConj u))
  map_add' u v := by
    change toConj (A (toConj u + toConj v)) =
      toConj (A (toConj u) + A (toConj v))
    rw [map_add]
  map_smul' c u := by
    have hc : toConj (c • u) = star c • toConj u := by
      change toConj (c • u) = toConj (star (star c) • u)
      rw [star_star]
    change toConj (A (toConj (c • u))) = toConj (star c • A (toConj u))
    rw [hc, map_smul]

/-- The complexified horizontal lift on the holomorphic base tangent. -/
def lift10 (b : BaseC k) (z : PointR k) :
    BaseC k →ₗ[ℂ] SplitComplexification (TangentC k) :=
  (holBlock b z).prod (reflectBlock (antiBlock b z))

/-- Its conjugate on the antiholomorphic base tangent. -/
def lift01 (b : BaseC k) (z : PointR k) :
    Conj (BaseC k) →ₗ[ℂ] SplitComplexification (TangentC k) :=
  (antiBlock b z).prod (conjMap (holBlock b z))

def baseProj (k : ℕ) : TangentC k →ₗ[ℂ] BaseC k :=
  LinearMap.fst ℂ (BaseC k) (FibreC k)

/-- The induced operator is the image of the antiholomorphic lift
modulo the conjugate vertical tangent space. -/
def dbarB0 (b : BaseC k) (z : PointR k) : DolbeaultOperator (baseProj k) :=
  ⟨(quotientProjection (baseProj k)).comp (lift01 b z),
    ⟨fun _ => rfl, fun _ => rfl⟩⟩

def vertical (k : ℕ) : FibreC k →ₗ[ℂ] QuotientModel (TangentC k) (BaseC k) :=
  (LinearMap.inl ℂ (TangentC k) (Conj (BaseC k))).comp
    (LinearMap.inr ℂ (BaseC k) (FibreC k))

/-- The vertical tensor (i/2) Πᵧ⁻¹ D(conjugate Π) conjugate p,
with zero q component. -/
def dbarTensor (b : BaseC k) (p : PairR k) :
    Conj (BaseC k) →ₗ[ℂ] FibreC k :=
  (expandColumns (fun e => ((0 : VecC k), pTerm b (p.1, -p.2) e))).comp
    (dbarPeriod k)

private theorem tensor_axis (b : BaseC k) (p : PairR k) (e : IJ k) :
    dbarTensor b p (toConj (axis e)) = (0, pTerm b (p.1, -p.2) e) := by
  change expandColumns (fun j => ((0 : VecC k), pTerm b (p.1, -p.2) j))
    (dbarPeriod k (toConj (axis e))) = _
  rw [dbar_axis, expand_axis]

private theorem difference (b : BaseC k) (hb : Siegel b) (z : PointR k) :
    (dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val =
      (vertical k).comp (dbarTensor b (qpAt b z).2) := by
  have ha : (fun e : IJ k => (column b z e).2) =
      (fun e => ((0 : VecC k),
        pTerm b ((qpAt b z).2.1, -(qpAt b z).2.2) e)) := by
    funext e
    rw [column_eq b hb z e]
    exact Prod.ext rfl (conjugate_last b (qpAt b z).2 e)
  apply LinearMap.ext
  intro v
  change (((0 : BaseC k),
      expandColumns (fun e => (column b z e).2) (dbarPeriod k v)), v) -
      ((0 : TangentC k), v) =
    (((0 : BaseC k), dbarTensor b (qpAt b z).2 v), (0 : Conj (BaseC k)))
  rw [ha]
  exact Prod.ext (sub_zero _) (sub_self _)

/-- Smoothness in the finite frame of conjugate base coordinates.
Inversion is smooth on the open locus of invertible real endomorphisms.
The p column varies smoothly in both base and fibre. -/
private theorem smooth_entry (b : BaseC k) (hb : Siegel b) (x : PointR k) (e : IJ k) :
    ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      dbarTensor t.1 t.2.2 (toConj (axis e))) (b, x) := by
  simp only [tensor_axis]
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (py k b) := by
    obtain ⟨y, hy⟩ := unit_py b hb
    rw [← hy]
    first
    | apply contDiffAt_ringInverse
    | exact (analyticAt_inverse (𝕜 := ℝ) y).contDiffAt
  have hY : ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k => py k t.1) (b, x) := by
    fun_prop
  have hA : ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      Ring.inverse (py k t.1)) (b, x) := by
    change ContDiffAt ℝ ∞ ((Ring.inverse : EndR k → EndR k) ∘
      (fun t : BaseC k × PointR k => py k t.1)) (b, x)
    refine ContDiffAt.comp (b, x) ?_ ?_
    · exact hInv
    · exact hY
  have hr : ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      vij e t.2.2.1) (b, x) := by fun_prop
  have hi : ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      vij e (-t.2.2.2)) (b, x) := by fun_prop
  let L : PairR k →L[ℝ] VecC k := (Complex.I / 2) • packC k
  have hp : ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      pTerm t.1 (t.2.2.1, -t.2.2.2) e) (b, x) :=
    L.contDiff.contDiffAt.comp (b, x)
      ((hA.clm_apply hr).prodMk (hA.clm_apply hi))
  exact contDiffAt_const.prodMk hp

/-- Proposition 6.15. The first equality gives the complete (1,0)
lift, including the zero barred q component and the negative barred p
component. The next equality identifies the induced operator using the
conjugate lift. The operator difference is given as a linear map on the
whole conjugate tangent space and on every coordinate vector.

The final clauses express smoothness of the vertical tensor in its
finite coordinate frame, invariance under changes of q with fixed p
(in particular lattice changes of sheet), and coverage of all local
cotangent coordinates by the horizontal charts. -/
theorem proposition615 (b : BaseC k) (hb : Siegel b) :
    (∀ z : PointR k,
      let a := qpAt b z
      (∀ e : IJ k, lift10 b z (axis e) =
        ((axis e, qTerm b a.1 e, pTerm b a.2 e),
          toConj ((0 : BaseC k), (0 : VecC k),
            fun j => star (-(pTerm b a.2 e j))))) ∧
      (∀ u : BaseC k, (dbarB0 b z).val (toConj u) =
        quotientProjection (baseProj k)
          (ofConj (lift10 b z u).2, toConj (lift10 b z u).1)) ∧
      (dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val =
        (vertical k).comp (dbarTensor b a.2) ∧
      (∀ e : IJ k,
        ((dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val)
          (toConj (axis e)) =
          (((0 : BaseC k), (0 : VecC k), pTerm b (a.2.1, -a.2.2) e),
            (0 : Conj (BaseC k))))) ∧
    (∀ x : PointR k, ∀ e : IJ k, ContDiffAt ℝ ∞
      (fun t : BaseC k × PointR k =>
        dbarTensor t.1 t.2.2 (toConj (axis e))) (b, x)) ∧
    (∀ z z' : PointR k, (qpAt b z).2 = (qpAt b z').2 →
      (dbarB0 b z).val = (dbarB0 b z').val) ∧
    Function.Surjective (qpAt b) := by
  refine ⟨?_, smooth_entry b hb, ?_, qpAt_surjective b hb⟩
  · intro z
    refine ⟨?_, fun _ => rfl, difference b hb z, ?_⟩
    · intro e
      change ((axis e, expandColumns (fun j => (column b z j).1) (axis e)),
        toConj ((0 : BaseC k), expandColumns (fun j => (column b z j).2)
          (dbarPeriod k (toConj (axis e))))) = _
      rw [dbar_axis, expand_axis, expand_axis, column_eq b hb z e]
    · intro e
      rw [difference b hb z]
      exact congrArg (vertical k) (tensor_axis b (qpAt b z).2 e)
  · intro z z' hp
    have hd : (dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val =
        (dbarB0 b z').val - (canonicalDolbeault (baseProj k)).val := by
      rw [difference b hb z, difference b hb z', hp]
    simpa only [sub_add_cancel] using
      congrArg (fun F => F + (canonicalDolbeault (baseProj k)).val) hd

end NzLean.VariationNonabelianHodgeStructure.GaussManin615
end