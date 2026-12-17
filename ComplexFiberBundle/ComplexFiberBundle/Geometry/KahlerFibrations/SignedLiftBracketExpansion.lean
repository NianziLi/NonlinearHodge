import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

noncomputable section

open VectorField
open scoped Manifold ContDiff Topology BigOperators

namespace NzLean.RelativelyKahlerFibrations.SignedHorizontal

/- Li–Sheng, arXiv:2602.13838v3, §4, Fiberwise Kähler metrics,
   proof of Proposition 4.14, line 1610.

   We compute in the local product trivialization. The two base slots
   give the complex coefficients of the real x and y coordinate fields.
   The vertical slot belongs to the holomorphic tangent space of Y.
   The signs +1 and -1 give the lifts for dbar and partial respectively.
   This is the simultaneous bracket calculation in the proof. -/

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev BaseVec (m : ℕ) := Coord m × Coord m

variable {m n : ℕ}

/-- The directions with entries 1 and I are the real x and y axes. -/
def axis (i : Fin m) (c : ℂ) : Coord m :=
  fun k => if k = i then c else 0

def direction (i : Fin m) (a : ℂ) : BaseVec m :=
  (axis i ((2 : ℂ)⁻¹), axis i ((2 : ℂ)⁻¹ * a))

/-- Complex-linear extension of differentiation in the real base axes. -/
def baseAction {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F]
    (b : BaseVec m) (f : Coord m → F) (s : Coord m) : F :=
  ∑ k : Fin m, (b.1 k • fderiv ℝ f s (axis k 1) +
    b.2 k • fderiv ℝ f s (axis k Complex.I))

/-- Directional differentiation in a product chart for coefficients
    depending holomorphically on the fiber variable. -/
def coordAction {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F]
    (b : BaseVec m) (u : Coord n) (f : Coord m → Coord n → F)
    (s : Coord m) (z : Coord n) : F :=
  baseAction b (fun t => f t z) s + fderiv ℂ (f s) z u

private lemma coordAction_const {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F]
    (b : BaseVec m) (u : Coord n) (c : F) (s : Coord m) (z : Coord n) :
    coordAction b u (fun _ _ => c) s z = 0 := by
  have h₁ : HasFDerivAt (fun _ : Coord m => c)
      (0 : Coord m →L[ℝ] F) s := by
    apply hasFDerivAt_const
  have h₂ : HasFDerivAt (fun _ : Coord n => c)
      (0 : Coord n →L[ℂ] F) z := by
    apply hasFDerivAt_const
  simp [coordAction, baseAction, h₁.fderiv, h₂.fderiv]

private lemma direction_action (i : Fin m) (a : ℂ)
    (f : Coord m → Coord n) (s : Coord m) :
    baseAction (direction i a) f s =
      (2 : ℂ)⁻¹ • fderiv ℝ f s (axis i 1) +
      ((2 : ℂ)⁻¹ * a) • fderiv ℝ f s (axis i Complex.I) := by
  unfold baseAction
  rw [Finset.sum_eq_single i]
  · simp [direction, axis]
  · intro k _ hk
    simp [direction, axis, hk]
  · simp

private lemma derivative_sum_linear {𝕜 D F : Type}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : D → F} {s : D} (hf : DifferentiableAt 𝕜 f s)
    (hg : DifferentiableAt 𝕜 g s) (L : F →L[𝕜] F) (d : D) :
    fderiv 𝕜 (fun t => f t + L (g t)) s d =
      fderiv 𝕜 f s d + L (fderiv 𝕜 g s d) := by
  have h := hf.hasFDerivAt.add (L.hasFDerivAt.comp s hg.hasFDerivAt)
  exact congrArg (fun M : D →L[𝕜] F => M d) h.fderiv

private lemma real_derivative_mix {f g : Coord m → Coord n} {s : Coord m}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (a : ℂ) (d : Coord m) :
    fderiv ℝ (fun t => f t + a • g t) s d =
      fderiv ℝ f s d + a • fderiv ℝ g s d := by
  exact derivative_sum_linear hf hg (a • ContinuousLinearMap.id ℝ (Coord n)) d

private lemma complex_derivative_mix {f g : Coord n → Coord n} {z : Coord n}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (a : ℂ) (d : Coord n) :
    fderiv ℂ (fun t => f t + a • g t) z d =
      fderiv ℂ f z d + a • fderiv ℂ g z d := by
  exact derivative_sum_linear hf hg (a • ContinuousLinearMap.id ℂ (Coord n)) d

private lemma twice {a : ℂ} (ha : a * a = -1) (u : Coord n) :
    a • (a • u) = -u := by
  rw [← mul_smul, ha, neg_one_smul]

/-- Expansion of Dᵢ acting on the coefficient f + a g. -/
private lemma base_compute {f g : Coord m → Coord n} {s : Coord m}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (i : Fin m) {a : ℂ} (ha : a * a = -1) :
    baseAction (direction i a) (fun t => f t + a • g t) s =
      (2 : ℂ)⁻¹ • (fderiv ℝ f s (axis i 1) -
        fderiv ℝ g s (axis i Complex.I)) +
      a • ((2 : ℂ)⁻¹ • (fderiv ℝ f s (axis i Complex.I) +
        fderiv ℝ g s (axis i 1))) := by
  rw [direction_action, real_derivative_mix hf hg a (axis i 1),
    real_derivative_mix hf hg a (axis i Complex.I)]
  rw [mul_smul, smul_comm a ((2 : ℂ)⁻¹)]
  simp only [smul_add, smul_sub, twice ha, smul_neg]
  abel

/-- Expansion of the fiber differential in a signed vertical direction. -/
private lemma fiber_compute {f g : Coord n → Coord n} {z : Coord n}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    {a : ℂ} (ha : a * a = -1) (u v : Coord n) :
    fderiv ℂ (fun t => f t + a • g t) z (u + a • v) =
      fderiv ℂ f z u - fderiv ℂ g z v +
        a • (fderiv ℂ f z v + fderiv ℂ g z u) := by
  rw [complex_derivative_mix hf hg a (u + a • v)]
  simp only [map_add, map_smul, smul_add, twice ha]
  abel

abbrev FiberField (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] :=
  (p : Y) → TangentSpace 𝓘(ℂ, Coord n) p

abbrev Family (m n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] :=
  Coord m → FiberField n Y

abbrev ProductField (m n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] :=
  Coord m → (p : Y) → BaseVec m × TangentSpace 𝓘(ℂ, Coord n) p

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

def center (p : Y) : Coord n :=
  extChartAt 𝓘(ℂ, Coord n) p p

/-- The chart representative used in Mathlib's manifold Lie bracket. -/
def coeff (p : Y) (A : FiberField n Y) : Coord n → Coord n :=
  mpullbackWithin 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
    (extChartAt 𝓘(ℂ, Coord n) p).symm A (Set.range 𝓘(ℂ, Coord n))

def back (p : Y) : Coord n →L[ℂ] TangentSpace 𝓘(ℂ, Coord n) p :=
  (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
    (extChartAt 𝓘(ℂ, Coord n) p) p).inverse

/-- Joint real smoothness and fiberwise complex differentiability are
    tested at each chart center. Ambient representatives in the base
    are constrained only over the open parameter domain U. -/
def SmoothHolomorphic (U : Set (Coord m)) (A : Family m n Y) : Prop :=
  ∀ s ∈ U, ∀ p : Y,
    ContDiffWithinAt ℝ ∞
      (fun q : Coord m × Coord n => coeff p (A q.1) q.2)
      (Set.prod U (Set.univ : Set (Coord n))) (s, center (n := n) p) ∧
    DifferentiableAt ℂ (coeff p (A s)) (center (n := n) p)

private lemma parameter_diff {U : Set (Coord m)} {A : Family m n Y}
    (hU : IsOpen U) (hA : SmoothHolomorphic U A)
    {s : Coord m} (hs : s ∈ U) (p : Y) :
    DifferentiableAt ℝ (fun t => coeff p (A t) (center (n := n) p)) s := by
  let z := center (n := n) p
  have hD : Set.prod U (Set.univ : Set (Coord n)) ∈ 𝓝 (s, z) :=
    (hU.prod (isOpen_univ : IsOpen (Set.univ : Set (Coord n)))).mem_nhds
      ⟨hs, Set.mem_univ _⟩
  have hd := ((hA s hs p).1.contDiffAt hD).differentiableAt (by simp)
  have hid : HasFDerivAt (fun t : Coord m => t)
      (ContinuousLinearMap.id ℝ (Coord m)) s :=
    (ContinuousLinearMap.id ℝ (Coord m)).hasFDerivAt
  have hz : HasFDerivAt (fun _ : Coord m => z)
      (0 : Coord m →L[ℝ] Coord n) s := by
    apply hasFDerivAt_const
  exact (hd.hasFDerivAt.comp s (hid.prodMk hz)).differentiableAt

/-- Identification with the actual holomorphic tangent Lie bracket on Y. -/
private lemma fiber_formula (A B : FiberField n Y) (p : Y) :
    mlieBracket 𝓘(ℂ, Coord n) A B p =
      back (n := n) p
        (fderiv ℂ (coeff p B) (center (n := n) p)
            (coeff p A (center (n := n) p)) -
         fderiv ℂ (coeff p A) (center (n := n) p)
            (coeff p B (center (n := n) p))) := by
  have hset : ((extChartAt 𝓘(ℂ, Coord n) p).symm ⁻¹' (Set.univ : Set Y) ∩
      Set.range 𝓘(ℂ, Coord n)) = Set.univ := by
    apply Set.ext
    intro z
    exact ⟨fun _ => Set.mem_univ z,
      fun _ => ⟨Set.mem_univ _, ⟨z, rfl⟩⟩⟩
  unfold mlieBracket
  rw [mlieBracketWithin_apply, hset] <;>
    simp only [lieBracketWithin, fderivWithin_univ] <;> rfl

def baseCoeff (X : ProductField m n Y) (p : Y)
    (s : Coord m) (z : Coord n) : BaseVec m :=
  (X s ((extChartAt 𝓘(ℂ, Coord n) p).symm z)).1

def fiberCoeff (X : ProductField m n Y) (p : Y)
    (s : Coord m) : Coord n → Coord n :=
  coeff (n := n) p (fun y => (X s y).2)

/-- Coordinate Lie bracket on the product for fields with holomorphic
    fiber dependence and vertical part of type (1,0). Each component is
    obtained by antisymmetrizing directional differentiation of the two
    fields' coefficients. -/
def productBracket (X Z : ProductField m n Y) : ProductField m n Y :=
  fun s p =>
    let z := center (n := n) p
    let b := baseCoeff X p s z
    let d := baseCoeff Z p s z
    let u := fiberCoeff X p s z
    let v := fiberCoeff Z p s z
    (coordAction b u (baseCoeff Z p) s z -
       coordAction d v (baseCoeff X p) s z,
     back (n := n) p (coordAction b u (fiberCoeff Z p) s z -
       coordAction d v (fiberCoeff X p) s z))

def withBase (i : Fin m) (a : ℂ) (A : Family m n Y) : ProductField m n Y :=
  fun s p => (direction i a, A s p)

def alongBase (i : Fin m) (a : ℂ) (A : Family m n Y) : Family m n Y :=
  fun s p => back (n := n) p
    (baseAction (direction i a)
      (fun t => coeff p (A t) (center (n := n) p)) s)

/-- The coordinate directions commute. Differentiating their fixed
    coefficients gives zero in both horizontal slots. -/
private lemma withBase_bracket (i j : Fin m) (a : ℂ)
    (A B : Family m n Y) (s : Coord m) (p : Y) :
    productBracket (withBase i a A) (withBase j a B) s p =
      ((0 : BaseVec m), alongBase i a B s p - alongBase j a A s p +
        mlieBracket 𝓘(ℂ, Coord n) (A s) (B s) p) := by
  let z := center (n := n) p
  apply Prod.ext
  · change coordAction (direction i a) (coeff p (A s) z)
        (fun _ _ => direction j a) s z -
      coordAction (direction j a) (coeff p (B s) z)
        (fun _ _ => direction i a) s z = (0 : BaseVec m)
    rw [coordAction_const, coordAction_const, sub_self]
  · change back (n := n) p
        (coordAction (direction i a) (coeff p (A s) z)
            (fun t => coeff p (B t)) s z -
         coordAction (direction j a) (coeff p (B s) z)
            (fun t => coeff p (A t)) s z) =
      alongBase i a B s p - alongBase j a A s p +
        mlieBracket 𝓘(ℂ, Coord n) (A s) (B s) p
    rw [fiber_formula]
    simp only [coordAction, alongBase, z, map_add, map_sub]
    abel

def combine (a : ℂ) (A B : Family m n Y) : Family m n Y :=
  fun s p => A s p + a • B s p

private lemma coeff_combine (a : ℂ) (A B : Family m n Y)
    (s : Coord m) (p : Y) :
    coeff p (combine a A B s) =
      fun z => coeff p (A s) z + a • coeff p (B s) z := by
  funext z
  let e := extChartAt 𝓘(ℂ, Coord n) p
  let L := (mfderivWithin 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
    e.symm (Set.range 𝓘(ℂ, Coord n)) z).inverse
  change L (A s (e.symm z) + a • B s (e.symm z)) =
    L (A s (e.symm z)) + a • L (B s (e.symm z))
  rw [map_add, map_smul]

/-- Real parameter differentiation with the fiber point and its chart fixed. -/
def parameterPartial (d : Coord m) (A : Family m n Y) : Family m n Y :=
  fun s p => back (n := n) p
    (fderiv ℝ (fun t => coeff p (A t) (center (n := n) p)) s d)

private lemma along_combine {U : Set (Coord m)} {A B : Family m n Y}
    (hU : IsOpen U) (hA : SmoothHolomorphic U A) (hB : SmoothHolomorphic U B)
    {s : Coord m} (hs : s ∈ U) (p : Y) (i : Fin m)
    {a : ℂ} (ha : a * a = -1) :
    alongBase i a (combine a A B) s p =
      (2 : ℂ)⁻¹ • (parameterPartial (axis i 1) A s p -
        parameterPartial (axis i Complex.I) B s p) +
      a • ((2 : ℂ)⁻¹ • (parameterPartial (axis i Complex.I) A s p +
        parameterPartial (axis i 1) B s p)) := by
  simp only [alongBase, coeff_combine]
  rw [base_compute (parameter_diff hU hA hs p) (parameter_diff hU hB hs p) i ha]
  simp only [parameterPartial, map_add, map_sub, map_smul]

/-- Complex bilinearity of the fiber bracket, evaluated on the two
    signed combinations. Holomorphicity supplies the complex derivatives. -/
private lemma fiber_combine {U : Set (Coord m)} {A B C D : Family m n Y}
    (hA : SmoothHolomorphic U A) (hB : SmoothHolomorphic U B)
    (hC : SmoothHolomorphic U C) (hD : SmoothHolomorphic U D)
    {s : Coord m} (hs : s ∈ U) (p : Y) {a : ℂ} (ha : a * a = -1) :
    mlieBracket 𝓘(ℂ, Coord n) (combine a A B s) (combine a C D s) p =
      mlieBracket 𝓘(ℂ, Coord n) (A s) (C s) p -
      mlieBracket 𝓘(ℂ, Coord n) (B s) (D s) p +
      a • (mlieBracket 𝓘(ℂ, Coord n) (B s) (C s) p +
        mlieBracket 𝓘(ℂ, Coord n) (A s) (D s) p) := by
  simp only [fiber_formula, coeff_combine]
  rw [fiber_compute (hC s hs p).2 (hD s hs p).2 ha,
    fiber_compute (hA s hs p).2 (hB s hs p).2 ha]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
  abel

/-- The real-parameter derivative term Rᵢⱼ of the paper. -/
def R (v w : Fin m → Family m n Y) (i j : Fin m) : Family m n Y :=
  fun s p => (2 : ℂ)⁻¹ •
    (parameterPartial (axis i 1) (v j) s p -
     parameterPartial (axis i Complex.I) (w j) s p -
     parameterPartial (axis j 1) (v i) s p +
     parameterPartial (axis j Complex.I) (w i) s p)

/-- The mixed real-parameter derivative term Tᵢⱼ of the paper. -/
def T (v w : Fin m → Family m n Y) (i j : Fin m) : Family m n Y :=
  fun s p => (2 : ℂ)⁻¹ •
    (parameterPartial (axis i Complex.I) (v j) s p +
     parameterPartial (axis i 1) (w j) s p -
     parameterPartial (axis j Complex.I) (v i) s p -
     parameterPartial (axis j 1) (w i) s p)

private lemma alternating_base {U : Set (Coord m)}
    {v w : Fin m → Family m n Y} (hU : IsOpen U)
    (hv : ∀ k, SmoothHolomorphic U (v k))
    (hw : ∀ k, SmoothHolomorphic U (w k))
    {s : Coord m} (hs : s ∈ U) (p : Y) (i j : Fin m)
    {a : ℂ} (ha : a * a = -1) :
    alongBase i a (combine a (v j) (w j)) s p -
      alongBase j a (combine a (v i) (w i)) s p =
      R v w i j s p + a • T v w i j s p := by
  rw [along_combine hU (hv j) (hw j) hs p i ha,
    along_combine hU (hv i) (hw i) hs p j ha]
  simp only [R, T, smul_add, smul_sub]
  abel

/-- Hᵢ with the coefficient a = ε I in both the base and fiber slots. -/
def signedLift (v w : Fin m → Family m n Y) (ε : ℂ)
    (i : Fin m) : ProductField m n Y :=
  withBase i (ε * Complex.I) (combine (ε * Complex.I) (v i) (w i))

/-- The simultaneous expansion of the two signed horizontal brackets
    in the proof of Proposition 4.14. The zero first component records
    verticality. All four fiber brackets are manifold Lie brackets. -/
theorem bracketExpansion [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {U : Set (Coord m)} (hU : IsOpen U)
    (v w : Fin m → Family m n Y)
    (hv : ∀ k, SmoothHolomorphic U (v k))
    (hw : ∀ k, SmoothHolomorphic U (w k))
    (i j : Fin m) (ε : ℂ) (hε : ε = -1 ∨ ε = 1)
    (s : Coord m) (hs : s ∈ U) (p : Y) :
    productBracket (signedLift v w ε i) (signedLift v w ε j) s p =
      ((0 : BaseVec m),
       R v w i j s p +
       mlieBracket 𝓘(ℂ, Coord n) (v i s) (v j s) p -
       mlieBracket 𝓘(ℂ, Coord n) (w i s) (w j s) p +
       (ε * Complex.I) • (T v w i j s p +
         mlieBracket 𝓘(ℂ, Coord n) (w i s) (v j s) p +
         mlieBracket 𝓘(ℂ, Coord n) (v i s) (w j s) p)) := by
  have ha : (ε * Complex.I) * (ε * Complex.I) = -1 := by
    rcases hε with rfl | rfl <;> simp [Complex.I_mul_I]
  unfold signedLift
  rw [withBase_bracket, alternating_base hU hv hw hs p i j ha,
    fiber_combine (hv i) (hw i) (hv j) (hw j) hs p ha]
  apply Prod.ext
  · rfl
  · simp only [smul_add]
    abel

end NzLean.RelativelyKahlerFibrations.SignedHorizontal

end