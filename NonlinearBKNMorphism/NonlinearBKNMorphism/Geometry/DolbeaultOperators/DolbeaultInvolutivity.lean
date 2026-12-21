import NonlinearBKNMorphism.Geometry.DolbeaultOperators.GlobalDolbeaultOperator
import Mathlib.Analysis.Calculus.VectorField

/-! # Bracket integrability in real charts (Proposition 2.5) -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.ComplexConnections

open VectorField

/-- A pair of real tangent vectors represents r + i s in the complexified
tangent. In the conjugate slot the coefficient i has the opposite sign. -/
def complexifiedValue {F : Type*} [AddCommGroup F] [Module ℂ F] (r s : F) :
    SplitComplexification F := (r + Complex.I • s, toConj (r - Complex.I • s))

theorem complexifiedValue_neg {F : Type*} [AddCommGroup F] [Module ℂ F] (r s : F) :
    complexifiedValue r (-s) = conjugateVector (complexifiedValue r s) := by
  apply Prod.ext
  · change r + Complex.I • (-s) = r - Complex.I • s
    rw [smul_neg, sub_eq_add_neg]
  · change r - Complex.I • (-s) = r + Complex.I • s
    rw [smul_neg, sub_neg_eq_add]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Complex bilinear extension of the actual real Lie bracket of vector fields. -/
def bracketPair (a b c d : T → T) (x : T) : T × T :=
  (lieBracket ℝ a c x - lieBracket ℝ b d x,
    lieBracket ℝ a d x + lieBracket ℝ b c x)

theorem bracketPair_conjugate (a b c d : T → T) (x : T)
    (hb : DifferentiableAt ℝ b x) (hd : DifferentiableAt ℝ d x) :
    bracketPair a (-b) c (-d) x = ((bracketPair a b c d x).1,-(bracketPair a b c d x).2) := by
  have negLeft (f g : T → T) (hf : DifferentiableAt ℝ f x) :
      lieBracket ℝ (-f) g x = -lieBracket ℝ f g x := by
    simpa only [neg_one_smul] using
      (lieBracket_const_smul_left (c := (-1 : ℝ)) (W := g) hf)
  have negRight (f g : T → T) (hg : DifferentiableAt ℝ g x) :
      lieBracket ℝ f (-g) x = -lieBracket ℝ f g x := by
    simpa only [neg_one_smul] using
      (lieBracket_const_smul_right (c := (-1 : ℝ)) (V := f) hg)
  unfold bracketPair
  rw [negLeft b (-d) hb, negRight b d hd, neg_neg, negRight a d hd, negLeft b c hb, neg_add_rev]
  exact Prod.ext rfl (add_comm _ _)

variable {X : Type*}
    {E B : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    {df : (x : X) → E x →ₗ[ℂ] B x}

/-- Bracket closure on an open real chart domain, using the actual real
vector-field bracket of coordinate fields. The two real vectors are sent
to the geometric fiber by the inverse real chart derivative. -/
def ChartInvolutive (O : Set T) (point : T → X)
    (τ : (x : T) → T →+ E (point x)) (D : (x : X) → Submodule ℂ (SplitComplexification (E x))) :
    Prop :=
  ∀ (N : Set T), IsOpen N → N ⊆ O → ∀ a b c d : T → T,
    DifferentiableOn ℝ a N → DifferentiableOn ℝ b N →
    DifferentiableOn ℝ c N → DifferentiableOn ℝ d N →
    (∀ x ∈ N, complexifiedValue (τ x (a x)) (τ x (b x)) ∈ D (point x)) →
    (∀ x ∈ N, complexifiedValue (τ x (c x)) (τ x (d x)) ∈ D (point x)) →
    ∀ x ∈ N, complexifiedValue (τ x (bracketPair a b c d x).1)
      (τ x (bracketPair a b c d x).2) ∈ D (point x)

theorem chartInvolutive_conjugate (O : Set T) (point : T → X)
    (τ : (x : T) → T →+ E (point x)) (D : (x : X) → Submodule ℂ (SplitComplexification (E x)))
    (h : ChartInvolutive O point τ D) : ChartInvolutive O point τ (fun x => conjugateSpace (D x)) := by
  intro N hN hO a b c d ha hb hc hd hab hcd x hx
  have flip (a b : T → T) (h' : ∀ x ∈ N,
      complexifiedValue (τ x (a x)) (τ x (b x)) ∈ conjugateSpace (D (point x))) :
      ∀ x ∈ N, complexifiedValue (τ x (a x)) (τ x ((-b) x)) ∈ D (point x) := by
    intro y hy
    rw [Pi.neg_apply, map_neg, complexifiedValue_neg]
    exact h' y hy
  have hh := h N hN hO a (-b) c (-d) ha hb.neg hc hd.neg (flip a b hab) (flip c d hcd) x hx
  rw [bracketPair_conjugate a b c d x (hb.differentiableAt (hN.mem_nhds hx))
    (hd.differentiableAt (hN.mem_nhds hx)), map_neg, complexifiedValue_neg] at hh
  exact hh

/-- The inverse image of the quotient splitting is closed under Lie
brackets exactly when the resulting (1,0) tangent distribution is. -/
theorem integrable_iff_operator (O : Set T) (point : T → X)
    (τ : (x : T) → T →+ E (point x)) (onto : ∀ x, Function.Surjective (df x))
    (d : (x : X) → DolbeaultOperator (df x)) :
    ChartInvolutive O point τ (fun x =>
      conjugateSpace (((compatibleSpaceEquiv (df x) (onto x)) (d x)).anti)) ↔
    ChartInvolutive O point τ (fun x =>
      (LinearMap.range (d x).val).comap (quotientProjection (df x))) := by
  let D := fun x => ((d x).inducedSpace (df x) (onto x)).space
  constructor
  · intro h
    exact chartInvolutive_conjugate O point τ (fun x => conjugateSpace (D x)) h
  · exact chartInvolutive_conjugate O point τ D

end NonlinearHodge.PaperGeometry.ComplexConnections
