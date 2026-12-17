import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultInvolutivity
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.Lemma215 (actC bracketC quad omegaC projected_bracket parts)

namespace NzLean.ComplexGeometry.Corollary210

/-
Source arXiv:2602.13838v3, Section 2, Connections, Corollary 2.10,
cor:dbarint_via_conn_curv, following the involutivity criterion.

The quotient splitting and the compatible almost complex structure are
PaperGeometry's DolbeaultOperator and compatibleSpaceEquiv. Real pairs
encode complexified vector fields. The curvature is first calculated in
adapted coordinates, then descended to an alternating complex-bilinear
map on the actual conjugate base tangent with values in ker df. The
formula for arbitrary local base fields is proved below.

The parent result here is Corollary 2.10. The construction of the moduli
spaces for arbitrary curve families and the nonabelian Hodge comparison
needed for Theorems 1.16 and 6.32 remain separate problems.
-/

section RealBrackets

variable {T Z : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def pairPush (A : T →L[ℝ] Z) (P : T × T) : Z × Z :=
  (A P.1, A P.2)

/-- Naturality of the real bracket for related fields. The two second
 derivatives of the coordinate map cancel by symmetry. -/
private theorem real_push {g : T → Z} {p : T}
    {P Q : T → T} {R S : Z → Z}
    (hg : ContDiffAt ℝ ∞ g p)
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p)
    (hR : DifferentiableAt ℝ R (g p)) (hS : DifferentiableAt ℝ S (g p))
    (eP : ∀ᶠ z in 𝓝 p, R (g z) = fderiv ℝ g z (P z))
    (eQ : ∀ᶠ z in 𝓝 p, S (g z) = fderiv ℝ g z (Q z)) :
    fderiv ℝ S (g p) (R (g p)) - fderiv ℝ R (g p) (S (g p)) =
      fderiv ℝ g p (fderiv ℝ Q p (P p) - fderiv ℝ P p (Q p)) := by
  have h₀ := hg.differentiableAt (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ g) p := hg.fderiv_right (by simp)
  have hd := h₁.differentiableAt (by simp)
  have chain {U : T → T} {W : Z → Z}
      (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W (g p))
      (e : ∀ᶠ z in 𝓝 p, W (g z) = fderiv ℝ g z (U z)) (a : T) :
      fderiv ℝ W (g p) (fderiv ℝ g p a) =
        fderiv ℝ (fderiv ℝ g) p a (U p) + fderiv ℝ g p (fderiv ℝ U p a) := by
    have et : (W ∘ g) =ᶠ[𝓝 p] (fun z => fderiv ℝ g z (U z)) := e
    calc
      _ = fderiv ℝ (W ∘ g) p a := by
        rw [fderiv_comp p hW h₀, ContinuousLinearMap.comp_apply]
      _ = _ := by
        rw [et.fderiv_eq, (hd.hasFDerivAt.clm_apply hU.hasFDerivAt).fderiv] <;>
          first | rfl | exact add_comm _ _
  have ep : R (g p) = fderiv ℝ g p (P p) := eP.self_of_nhds
  have eq : S (g p) = fderiv ℝ g p (Q p) := eQ.self_of_nhds
  have hs : fderiv ℝ (fderiv ℝ g) p (P p) (Q p) =
      fderiv ℝ (fderiv ℝ g) p (Q p) (P p) :=
    hg.isSymmSndFDerivAt (by simp) (P p) (Q p)
  rw [ep, eq, chain hQ hS eQ (P p), chain hP hR eP (Q p), hs, map_sub]
  abel

private theorem bracket_map {g : T → Z} {p : T}
    {P Q : T → T × T} {R S : Z → Z × Z}
    (hg : ContDiffAt ℝ ∞ g p)
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p)
    (hR : DifferentiableAt ℝ R (g p)) (hS : DifferentiableAt ℝ S (g p))
    (eP : ∀ᶠ z in 𝓝 p, R (g z) = pairPush (fderiv ℝ g z) (P z))
    (eQ : ∀ᶠ z in 𝓝 p, S (g z) = pairPush (fderiv ℝ g z) (Q z)) :
    bracketC R S (g p) = pairPush (fderiv ℝ g p) (bracketC P Q p) := by
  have a : ∀ᶠ z in 𝓝 p, (R (g z)).1 = fderiv ℝ g z (P z).1 :=
    eP.mono fun _ h => congrArg Prod.fst h
  have b : ∀ᶠ z in 𝓝 p, (R (g z)).2 = fderiv ℝ g z (P z).2 :=
    eP.mono fun _ h => congrArg Prod.snd h
  have c : ∀ᶠ z in 𝓝 p, (S (g z)).1 = fderiv ℝ g z (Q z).1 :=
    eQ.mono fun _ h => congrArg Prod.fst h
  have d : ∀ᶠ z in 𝓝 p, (S (g z)).2 = fderiv ℝ g z (Q z).2 :=
    eQ.mono fun _ h => congrArg Prod.snd h
  have h₁ := real_push hg hP.fst hQ.fst hR.fst hS.fst a c
  have h₂ := real_push hg hP.fst hQ.snd hR.fst hS.snd a d
  have h₃ := real_push hg hP.snd hQ.fst hR.snd hS.fst b c
  have h₄ := real_push hg hP.snd hQ.snd hR.snd hS.snd b d
  apply Prod.ext <;>
    simp only [bracketC, pairPush, VectorField.lieBracket, Function.comp_def,
      h₁, h₂, h₃, h₄, map_add, map_sub]

private def transported (g k : T → T) (P : T → T × T) (z : T) : T × T :=
  pairPush (fderiv ℝ g (k z)) (P (k z))

private theorem transported_diff {g k : T → T} {p q : T} {P : T → T × T}
    (hg : ContDiffAt ℝ ∞ g p) (hk : ContDiffAt ℝ ∞ k q) (e : k q = p)
    (hP : DifferentiableAt ℝ P p) :
    DifferentiableAt ℝ (transported g k P) q := by
  subst p
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) (k q) := hg.fderiv_right (by simp)
  have h₀ := hk.differentiableAt (by simp)
  have h₁ := (hd.differentiableAt (by simp)).comp q h₀
  have h₂ := hP.comp q h₀
  exact (h₁.clm_apply h₂.fst).prodMk (h₁.clm_apply h₂.snd)

end RealBrackets

section Tensor

variable {T W : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

private def turn (P : T × T) : T × T := (-P.2, P.1)

private theorem cast_action (r : ℝ) (w : W) : (r : ℂ) • w = r • w := by
  have e : r • (1 : ℂ) = (r : ℂ) := by
    rw [Algebra.smul_def, mul_one] <;> rfl
  rw [← e, smul_assoc, one_smul]

private theorem eval_add_arg (A : T →L[ℝ] W) (P Q : T × T) :
    actC A (P + Q) = actC A P + actC A Q := by
  change A (P.1 + Q.1) + Complex.I • A (P.2 + Q.2) = _
  rw [map_add, map_add, smul_add]
  unfold actC
  abel

private theorem eval_add_map (A B : T →L[ℝ] W) (P : T × T) :
    actC (A + B) P = actC A P + actC B P := by
  change (A P.1 + B P.1) + Complex.I • (A P.2 + B P.2) = _
  rw [smul_add]
  unfold actC
  abel

private theorem eval_real_arg (A : T →L[ℝ] W) (r : ℝ) (P : T × T) :
    actC A (r • P) = (r : ℂ) • actC A P := by
  change A (r • P.1) + Complex.I • A (r • P.2) =
    (r : ℂ) • (A P.1 + Complex.I • A P.2)
  rw [map_smul, map_smul, ← cast_action r (A P.1), ← cast_action r (A P.2),
    smul_comm Complex.I (r : ℂ), smul_add]

private theorem eval_real_map (A : T →L[ℝ] W) (r : ℝ) (P : T × T) :
    actC (r • A) P = (r : ℂ) • actC A P := by
  change r • A P.1 + Complex.I • (r • A P.2) =
    (r : ℂ) • (A P.1 + Complex.I • A P.2)
  rw [← cast_action r (A P.1), ← cast_action r (A P.2),
    smul_comm Complex.I (r : ℂ), smul_add]

private theorem eval_neg_map (A : T →L[ℝ] W) (P : T × T) :
    actC (-A) P = -actC A P := by
  change -(A P.1) + Complex.I • (-(A P.2)) = -(A P.1 + Complex.I • A P.2)
  rw [smul_neg]
  abel

private theorem eval_turn (A : T →L[ℝ] W) (P : T × T) :
    actC A (turn P) = Complex.I • actC A P := by
  change A (-P.2) + Complex.I • A P.1 =
    Complex.I • (A P.1 + Complex.I • A P.2)
  rw [map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

private theorem omega_left (A : T → T →L[ℝ] W) (p : T) (P Q R : T × T) :
    omegaC A p (P + Q) R = omegaC A p P R + omegaC A p Q R := by
  have h₁ : quad A p (P + Q) R = quad A p P R + quad A p Q R := by
    change actC (fderiv ℝ A p (P.1 + Q.1)) R +
      Complex.I • actC (fderiv ℝ A p (P.2 + Q.2)) R = _
    rw [map_add, map_add, eval_add_map, eval_add_map, smul_add]
    unfold quad
    abel
  have h₂ : quad A p R (P + Q) = quad A p R P + quad A p R Q := by
    unfold quad
    rw [eval_add_arg, eval_add_arg, smul_add]
    abel
  unfold omegaC
  rw [h₁, h₂]
  abel

private theorem omega_real (A : T → T →L[ℝ] W) (p : T) (r : ℝ) (P Q : T × T) :
    omegaC A p (r • P) Q = (r : ℂ) • omegaC A p P Q := by
  have h₁ : quad A p (r • P) Q = (r : ℂ) • quad A p P Q := by
    change actC (fderiv ℝ A p (r • P.1)) Q +
      Complex.I • actC (fderiv ℝ A p (r • P.2)) Q = _
    rw [map_smul, map_smul, eval_real_map, eval_real_map,
      smul_comm Complex.I (r : ℂ), ← smul_add] <;> rfl
  have h₂ : quad A p Q (r • P) = (r : ℂ) • quad A p Q P := by
    unfold quad
    rw [eval_real_arg, eval_real_arg, smul_comm Complex.I (r : ℂ), smul_add]
  unfold omegaC
  rw [h₁, h₂, smul_sub]

private theorem omega_turn (A : T → T →L[ℝ] W) (p : T) (P Q : T × T) :
    omegaC A p (turn P) Q = Complex.I • omegaC A p P Q := by
  have h₁ : quad A p (turn P) Q = Complex.I • quad A p P Q := by
    change actC (fderiv ℝ A p (-P.2)) Q +
      Complex.I • actC (fderiv ℝ A p P.1) Q =
      Complex.I • (actC (fderiv ℝ A p P.1) Q +
        Complex.I • actC (fderiv ℝ A p P.2) Q)
    rw [map_neg, eval_neg_map, smul_add, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul, add_comm]
  have h₂ : quad A p Q (turn P) = Complex.I • quad A p Q P := by
    unfold quad
    rw [eval_turn, eval_turn, smul_add]
  unfold omegaC
  rw [h₁, h₂, smul_sub]

private theorem omega_complex (A : T → T →L[ℝ] W) (p : T) (c : ℂ) (P Q : T × T) :
    omegaC A p (c.re • P + c.im • turn P) Q = c • omegaC A p P Q := by
  rw [omega_left, omega_real, omega_real, omega_turn, smul_smul,
    ← add_smul, Complex.re_add_im]

private theorem omega_flip (A : T → T →L[ℝ] W) (p : T) (P Q : T × T) :
    omegaC A p P Q = -omegaC A p Q P := by
  unfold omegaC
  abel

private theorem omega_right (A : T → T →L[ℝ] W) (p : T) (P Q R : T × T) :
    omegaC A p P (Q + R) = omegaC A p P Q + omegaC A p P R := by
  rw [omega_flip A p P (Q + R), omega_left A p Q R P,
    omega_flip A p Q P, omega_flip A p R P]
  abel

private theorem omega_translate (A : T → T →L[ℝ] W) (p : T)
    (P Q H K : T × T)
    (h₁ : omegaC A p (P - H) K = 0)
    (h₂ : omegaC A p (Q - K) H = 0)
    (h₀ : omegaC A p (P - H) (Q - K) = 0) :
    omegaC A p P Q = omegaC A p H K := by
  calc
    omegaC A p P Q = omegaC A p ((P - H) + H) ((Q - K) + K) := by
      rw [sub_add_cancel, sub_add_cancel]
    _ = omegaC A p H K := by
      rw [omega_left A p (P - H) H ((Q - K) + K),
        omega_right A p (P - H) (Q - K) K,
        omega_right A p H (Q - K) K, h₀, h₁,
        omega_flip A p H (Q - K), h₂]
      simp

private theorem fixed_diff (N : Set T) (P : T × T) :
    DifferentiableOn ℝ (fun _ => P) N := by
  intro p _
  exact (hasFDerivAt_const (𝕜 := ℝ) P p).differentiableAt.differentiableWithinAt

private theorem fixed_bracket (P Q : T × T) (p : T) :
    bracketC (fun _ => P) (fun _ => Q) p = 0 := by
  apply Prod.ext <;>
    simp [bracketC, VectorField.lieBracket,
      (hasFDerivAt_const (𝕜 := ℝ) P.1 p).fderiv,
      (hasFDerivAt_const (𝕜 := ℝ) P.2 p).fderiv,
      (hasFDerivAt_const (𝕜 := ℝ) Q.1 p).fderiv,
      (hasFDerivAt_const (𝕜 := ℝ) Q.2 p).fderiv]

private theorem fixed_projection (A : T →L[ℝ] W)
    {P Q : T → T × T} {p : T}
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p)
    (u : (fun z => actC A (P z)) =ᶠ[𝓝 p] (fun _ => (0 : W)))
    (v : (fun z => actC A (Q z)) =ᶠ[𝓝 p] (fun _ => (0 : W))) :
    actC A (bracketC P Q p) = 0 := by
  have ha := hasFDerivAt_const (𝕜 := ℝ) A p
  refine (projected_bracket (A := fun _ => A) ha.differentiableAt hP hQ u v).trans ?_
  simp [omegaC, quad, actC, ha.fderiv]

end Tensor

section Fibers

variable {R S : Type*} [AddCommGroup R] [Module ℂ R]
  [AddCommGroup S] [Module ℂ S] {ρ : R →ₗ[ℂ] S}

/-- The imported quotient retains the first summand and projects the
conjugate summand to the conjugate base tangent. -/
theorem quotient_coordinates (w : SplitComplexification R) :
    quotientProjection ρ w = (w.1, conjMap ρ w.2) := rfl

theorem quotient_kernel (w : SplitComplexification R) :
    quotientProjection ρ w = 0 ↔ w.1 = 0 ∧ conjMap ρ w.2 = 0 := by
  constructor
  · intro hw
    exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  · rintro ⟨a, b⟩
    exact Prod.ext a b

theorem quotient_surjective (h : Function.Surjective ρ) :
    Function.Surjective (quotientProjection ρ) := by
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ := h (ofConj b)
  refine ⟨(a, toConj u), ?_⟩
  apply Prod.ext
  · rfl
  · exact hu

/-- Every complex-linear splitting into the quotient with the prescribed
base components is an imported DolbeaultOperator. -/
theorem operator_iff (q : Conj S →ₗ[ℂ] (R × Conj S)) :
    (∃ d : DolbeaultOperator ρ, d.val = q) ↔
      (∀ b, ρ (q b).1 = 0) ∧ (∀ b, (q b).2 = b) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact d.property
  · intro h
    exact ⟨⟨q, h⟩, rfl⟩

private theorem value_pair (a b : R) :
    complexifiedValue a b = (a + Complex.I • b, toConj (a - Complex.I • b)) := by
  apply Prod.ext
  · rfl
  · first
    | rfl
    | change a + starRingEnd ℂ Complex.I • b = a - Complex.I • b
      rw [show starRingEnd ℂ Complex.I = -Complex.I by simp,
        neg_smul, sub_eq_add_neg]

private theorem value_turn (a b : R) :
    complexifiedValue (-b) a = Complex.I • complexifiedValue a b := by
  rw [value_pair, value_pair]
  apply Prod.ext
  · change -b + Complex.I • a = Complex.I • (a + Complex.I • b)
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
  · change -b - Complex.I • a = starRingEnd ℂ Complex.I • (a - Complex.I • b)
    rw [show starRingEnd ℂ Complex.I = -Complex.I by simp,
      neg_smul, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel

private theorem pair_equal (P Q : R × R)
    (h : complexifiedValue P.1 P.2 = complexifiedValue Q.1 Q.2) : P = Q := by
  rw [value_pair, value_pair] at h
  have h₁ : P.1 + Complex.I • P.2 = Q.1 + Complex.I • Q.2 := congrArg Prod.fst h
  have h₂ : P.1 - Complex.I • P.2 = Q.1 - Complex.I • Q.2 :=
    congrArg (fun z : SplitComplexification R => ofConj z.2) h
  have cancel (c : ℂ) (hc : c ≠ 0) {x y : R} (e : c • x = c • y) : x = y := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
      congrArg (fun z : R => c⁻¹ • z) e
  have e : P.1 = Q.1 := by
    apply cancel (2 : ℂ) (by norm_num)
    rw [two_smul, two_smul]
    calc
      P.1 + P.1 = (P.1 + Complex.I • P.2) + (P.1 - Complex.I • P.2) := by abel
      _ = (Q.1 + Complex.I • Q.2) + (Q.1 - Complex.I • Q.2) := by rw [h₁, h₂]
      _ = Q.1 + Q.1 := by abel
  refine Prod.ext e ?_
  rw [e] at h₁
  exact cancel Complex.I (by simp) (add_left_cancel h₁)

private theorem projection_injective (e : R ≃ₗ[ℂ] S) :
    Function.Injective (projection e.toLinearMap) := by
  intro a b h
  have h₁ : e a.1 = e b.1 := congrArg Prod.fst h
  have h₂ : e (ofConj a.2) = e (ofConj b.2) := congrArg Prod.snd h
  exact Prod.ext (e.injective h₁) (e.injective h₂)

abbrev antiSpace (d : DolbeaultOperator ρ) : Submodule ℂ (SplitComplexification R) :=
  (LinearMap.range d.val).comap (quotientProjection ρ)

def defect (d : DolbeaultOperator ρ) (w : SplitComplexification R) : R :=
  w.1 - (d.val (conjMap ρ w.2)).1

private theorem anti_iff (d : DolbeaultOperator ρ) (w : SplitComplexification R) :
    w ∈ antiSpace d ↔ defect d w = 0 := by
  change quotientProjection ρ w ∈ LinearMap.range d.val ↔ _
  constructor
  · rintro ⟨b, hb⟩
    have h₁ : (d.val b).1 = w.1 := congrArg Prod.fst hb
    have h₂ : (d.val b).2 = conjMap ρ w.2 := congrArg Prod.snd hb
    rw [d.property.2 b] at h₂
    unfold defect
    rw [← h₂, h₁, sub_self]
  · intro h
    unfold defect at h
    exact ⟨conjMap ρ w.2, Prod.ext (sub_eq_zero.mp h).symm (d.property.2 _)⟩

private theorem anti_of_kernel (d : DolbeaultOperator ρ)
    {w : SplitComplexification R} (hw : quotientProjection ρ w = 0) :
    w ∈ antiSpace d := by
  change quotientProjection ρ w ∈ LinearMap.range d.val
  exact ⟨0, (map_zero d.val).trans hw.symm⟩

private theorem anti_base (d : DolbeaultOperator ρ)
    {w : SplitComplexification R} (hw : w ∈ antiSpace d) : ρ w.1 = 0 := by
  change quotientProjection ρ w ∈ LinearMap.range d.val at hw
  obtain ⟨b, hb⟩ := hw
  have h : (d.val b).1 = w.1 := congrArg Prod.fst hb
  rw [← h]
  exact d.property.1 b

private def bundleForm {U : Type*} [AddCommGroup U] [Module ℂ U]
    (b : U → U → R) (hv : ∀ u v, ρ (b u v) = 0)
    (ha : ∀ u v w, b (u + v) w = b u w + b v w)
    (hs : ∀ (c : ℂ) u v, b (c • u) v = c • b u v)
    (hk : ∀ u v, b u v = -b v u) :
    U →ₗ[ℂ] U →ₗ[ℂ] ↥(LinearMap.ker ρ) where
  toFun u :=
    { toFun := fun v => ⟨b u v, hv u v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change b u (v + w) = b u v + b u w
        rw [hk u (v + w), ha v w u, hk v u, hk w u]
        abel
      map_smul' := by
        intro c v
        apply Subtype.ext
        change b u (c • v) = c • b u v
        rw [hk u (c • v), hs c v u, hk v u, smul_neg, neg_neg] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact ha u v w
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact hs c u v

end Fibers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Adapted charts of the bundle and tangent frames. The reference
complex model E is used to write the split complexification. The real
inverse chart derivatives are required to respect the complex fiber
directions. The changes of tangent frames are the derivatives of the
actual changes of coordinates. -/
structure AdaptedAtlas (f : X → Y) (E : X → Type*) (S : Y → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)]
    (ι B V : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] where
  df : (x : X) → E x →ₗ[ℂ] S (f x)
  chart : ι → OpenPartialHomeomorph X (B × V)
  baseChart : ι → OpenPartialHomeomorph Y B
  cover : ∀ x : X, ∃ i, x ∈ (chart i).source
  over : ∀ (i : ι) (p : B × V), p ∈ (chart i).target →
    p.1 ∈ (baseChart i).target ∧ f ((chart i).symm p) = (baseChart i).symm p.1
  τ : (i : ι) → (p : B × V) → (B × V) →+ E ((chart i).symm p)
  τ_bijective : ∀ i p, p ∈ (chart i).target → Function.Bijective (τ i p)
  τ_real : ∀ i p, p ∈ (chart i).target → ∀ (r : ℝ) (a : B × V),
    τ i p (r • a) = (r : ℂ) • τ i p a
  totalChange : ∀ (i j : ι) (p q : B × V),
    p ∈ (chart i).target → q ∈ (chart j).target →
    (chart i).symm p = (chart j).symm q →
    ContDiffAt ℝ ∞ (fun z => chart j ((chart i).symm z)) p ∧
    ∀ a, HEq (τ i p a)
      (τ j q (fderiv ℝ (fun z => chart j ((chart i).symm z)) p a))
  base : (i : ι) → (p : B × V) → B ≃ₗ[ℂ] S (f ((chart i).symm p))
  baseChange : ∀ (i j : ι) (p q : B × V),
    p ∈ (chart i).target → q ∈ (chart j).target →
    f ((chart i).symm p) = f ((chart j).symm q) →
    DifferentiableAt ℂ (fun z => baseChart j ((baseChart i).symm z)) p.1 ∧
    ∀ b, HEq (base i p b)
      (base j q (fderiv ℂ (fun z => baseChart j ((baseChart i).symm z)) p.1 b))
  frame : (i : ι) → (p : B × V) → (B × V) ≃ₗ[ℂ] E ((chart i).symm p)
  smoothFrame : ∀ i (a : B × V), ContDiffOn ℝ ∞
    (fun p => (frame i p).symm (τ i p a)) (chart i).target
  vec : (i : ι) → (p : B × V) → ((B × V) × (B × V)) →+
    SplitComplexification (E ((chart i).symm p))
  complexifies : ∀ i p, p ∈ (chart i).target → ∀ P,
    vec i p P = complexifiedValue (τ i p P.1) (τ i p P.2)
  coordinateDF : ∀ i p, p ∈ (chart i).target → ∀ a,
    df ((chart i).symm p) (τ i p a) = base i p a.1
  vertical : ∀ i p, p ∈ (chart i).target → ∀ P,
    quotientProjection (df ((chart i).symm p)) (vec i p P) = 0 ↔
      quotientProjection (LinearMap.fst ℂ B V) (complexifiedValue P.1 P.2) = 0

variable {f : X → Y} {E : X → Type*} {S : Y → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)]
  {ι B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

abbrev AdaptedAtlas.U (G : AdaptedAtlas f E S ι B V) (i : ι) : Set (B × V) :=
  (G.chart i).target

abbrev AdaptedAtlas.pt (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V) : X :=
  (G.chart i).symm p

abbrev AdaptedAtlas.front (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V) :
    Conj B →ₗ[ℂ] Conj (S (f (G.pt i p))) :=
  conjMap (G.base i p).toLinearMap

abbrev AdaptedAtlas.back (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V) :
    Conj (S (f (G.pt i p))) →ₗ[ℂ] Conj B :=
  conjMap (G.base i p).symm.toLinearMap

theorem AdaptedAtlas.front_back (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V)
    (u : Conj (S (f (G.pt i p)))) : G.front i p (G.back i p u) = u :=
  (G.base i p).apply_symm_apply (ofConj u)

theorem AdaptedAtlas.back_front (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V)
    (u : Conj B) : G.back i p (G.front i p u) = u :=
  (G.base i p).symm_apply_apply (ofConj u)

theorem AdaptedAtlas.coords (G : AdaptedAtlas f E S ι B V) (x : X) :
    ∃ (i : ι) (p : B × V), p ∈ G.U i ∧ G.pt i p = x := by
  obtain ⟨i, hi⟩ := G.cover x
  exact ⟨i, G.chart i x, (G.chart i).map_source hi, (G.chart i).left_inv hi⟩

theorem AdaptedAtlas.onto (G : AdaptedAtlas f E S ι B V) (x : X) :
    Function.Surjective (G.df x) := by
  obtain ⟨i, p, hp, rfl⟩ := G.coords x
  intro b
  obtain ⟨a, ha⟩ := (G.base i p).surjective b
  exact ⟨G.τ i p (a, 0), (G.coordinateDF i p hp (a, 0)).trans ha⟩

private theorem vec_injective (A : AdaptedAtlas f E S ι B V) (i : ι)
    {p : B × V} (hp : p ∈ A.U i) : Function.Injective (A.vec i p) := by
  intro P Q h
  rw [A.complexifies i p hp P, A.complexifies i p hp Q] at h
  have e := pair_equal (A.τ i p P.1, A.τ i p P.2) (A.τ i p Q.1, A.τ i p Q.2) h
  exact Prod.ext ((A.τ_bijective i p hp).1 (congrArg Prod.fst e))
    ((A.τ_bijective i p hp).1 (congrArg Prod.snd e))

/-- Complexification of the real coordinate identity for df. -/
private theorem project_all (A : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V)
    (hp : p ∈ A.U i) (P : (B × V) × (B × V)) :
    projection (A.df (A.pt i p)) (A.vec i p P) =
      projection (A.base i p).toLinearMap (complexifiedValue P.1.1 P.2.1) := by
  rw [A.complexifies i p hp P, value_pair, value_pair]
  apply Prod.ext
  · change A.df (A.pt i p) (A.τ i p P.1 + Complex.I • A.τ i p P.2) =
      A.base i p (P.1.1 + Complex.I • P.2.1)
    rw [map_add, map_smul, A.coordinateDF i p hp P.1,
      A.coordinateDF i p hp P.2, map_add, map_smul]
  · change A.df (A.pt i p) (A.τ i p P.1 - Complex.I • A.τ i p P.2) =
      A.base i p (P.1.1 - Complex.I • P.2.1)
    rw [map_sub, map_smul, A.coordinateDF i p hp P.1,
      A.coordinateDF i p hp P.2, map_sub, map_smul]

theorem AdaptedAtlas.projects (A : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V)
    (hp : p ∈ A.U i) (P : (B × V) × (B × V)) :
    A.df (A.pt i p) (A.vec i p P).1 =
      A.base i p (actC (ContinuousLinearMap.fst ℝ B V) P) := by
  have e := congrArg Prod.fst (project_all A i p hp P)
  rw [value_pair] at e
  exact e

/-- Smoothness of the quotient splitting is expressed in real tangent
coordinates by its projection form. -/
structure SmoothDbar (G : AdaptedAtlas f E S ι B V) where
  op : (x : X) → DolbeaultOperator (G.df x)
  form : ι → (B × V) → (B × V) →L[ℝ] (B × V)
  smooth : ∀ i, ContDiffOn ℝ ∞ (form i) (G.U i)
  represents : ∀ i p, p ∈ G.U i → ∀ P,
    G.frame i p (actC (form i p) P) = defect (op (G.pt i p)) (G.vec i p P)

/-- A smooth complex-linear horizontal map on the conjugate base tangent.
Its real-coordinate matrix acts on the underlying real vector space of
Conj B. The splitting equations will follow from the inducing equation. -/
structure Lift01 (G : AdaptedAtlas f E S ι B V) where
  lift : (x : X) → Conj (S (f x)) →ₗ[ℂ] SplitComplexification (E x)
  coeff : ι → (B × V) → B →L[ℝ] ((B × V) × (B × V))
  smooth : ∀ i, ContDiffOn ℝ ∞ (coeff i) (G.U i)
  inFrame : ∀ i p, p ∈ G.U i → ∀ u : Conj B,
    G.vec i p (coeff i p (ofConj u)) = lift (G.pt i p) (G.front i p u)

abbrev IsVertical (G : AdaptedAtlas f E S ι B V) (i : ι) (p : B × V)
    (P : (B × V) × (B × V)) : Prop :=
  quotientProjection (G.df (G.pt i p)) (G.vec i p P) = 0

variable {G : AdaptedAtlas f E S ι B V}

def Lift01.H (L : Lift01 G) (i : ι) (u : Conj B) (p : B × V) :
    (B × V) × (B × V) := L.coeff i p (ofConj u)

theorem Lift01.represents (L : Lift01 G) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u : Conj B) :
    G.vec i p (L.H i u p) = L.lift (G.pt i p) (G.front i p u) :=
  L.inFrame i p hp u

def Induces (L : Lift01 G) (D : SmoothDbar G) : Prop :=
  ∀ x u, quotientProjection (G.df x) (L.lift x u) = (D.op x).val u

abbrev IsAnti (D : SmoothDbar G) (i : ι) (p : B × V)
    (P : (B × V) × (B × V)) : Prop :=
  G.vec i p P ∈ antiSpace (D.op (G.pt i p))

/-- Involutivity of the compatible almost complex structure. -/
def Integrable (D : SmoothDbar G) : Prop :=
  ∀ i, ChartInvolutive (G.U i) (G.pt i) (G.τ i) (fun x =>
    conjugateSpace (((compatibleSpaceEquiv (G.df x) (G.onto x)) (D.op x)).anti))

/-- The mixed relatively holomorphic bracket condition, tested on local
sections of the conjugate vertical and horizontal distributions. -/
def Mixed (D : SmoothDbar G) (L : Lift01 G) : Prop :=
  ∀ (i : ι) (N : Set (B × V)), IsOpen N → N ⊆ G.U i →
    ∀ P Q : (B × V) → (B × V) × (B × V),
    DifferentiableOn ℝ P N → DifferentiableOn ℝ Q N →
    (∀ p ∈ N, IsVertical G i p (P p)) →
    (∀ p ∈ N, G.vec i p (Q p) ∈ LinearMap.range (L.lift (G.pt i p))) →
    ∀ p ∈ N, IsAnti D i p (bracketC P Q p)

def removeLift (L : Lift01 G) (x : X) (w : SplitComplexification (E x)) :
    SplitComplexification (E x) :=
  w - L.lift x (conjMap (G.df x) w.2)

/-- Vertical bracket in a coordinate frame. The comparison with the
bracket of arbitrary base fields is proved in curvature_on_fields. -/
def curvature (L : Lift01 G) (i : ι) (p : B × V) (u v : Conj B) :
    SplitComplexification (E (G.pt i p)) :=
  removeLift L (G.pt i p) (G.vec i p (bracketC (L.H i u) (L.H i v) p))

def F02 (L : Lift01 G) (i : ι) (p : B × V) (u v : Conj B) : E (G.pt i p) :=
  (curvature L i p u v).1

private def Vanishes (L : Lift01 G) : Prop :=
  ∀ (i : ι) (p : B × V), p ∈ G.U i → ∀ u v : Conj B, F02 L i p u v = 0

private def BracketClosed (D : SmoothDbar G) : Prop :=
  ∀ (i : ι) (N : Set (B × V)), IsOpen N → N ⊆ G.U i →
    ∀ P Q : (B × V) → (B × V) × (B × V),
    DifferentiableOn ℝ P N → DifferentiableOn ℝ Q N →
    (∀ p ∈ N, IsAnti D i p (P p)) →
    (∀ p ∈ N, IsAnti D i p (Q p)) →
    ∀ p ∈ N, IsAnti D i p (bracketC P Q p)

private theorem anti_chart (D : SmoothDbar G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) (P : (B × V) × (B × V)) :
    IsAnti D i p P ↔ complexifiedValue (G.τ i p P.1) (G.τ i p P.2) ∈
      antiSpace (D.op (G.pt i p)) := by
  unfold IsAnti
  rw [G.complexifies i p hp P]

private theorem bracket_iff (D : SmoothDbar G) : Integrable D ↔ BracketClosed D := by
  have step (i : ι) := integrable_iff_operator (df := G.df)
    (G.U i) (G.pt i) (G.τ i) G.onto D.op
  constructor
  · intro h i N ho hs P Q hP hQ a b p hp
    apply (anti_chart D i (hs hp) (bracketC P Q p)).mpr
    exact (step i).mp (h i) N ho hs
      (fun z => (P z).1) (fun z => (P z).2)
      (fun z => (Q z).1) (fun z => (Q z).2)
      hP.fst hP.snd hQ.fst hQ.snd
      (fun z hz => (anti_chart D i (hs hz) (P z)).mp (a z hz))
      (fun z hz => (anti_chart D i (hs hz) (Q z)).mp (b z hz)) p hp
  · intro h i
    apply (step i).mpr
    intro N ho hs a b c d ha hb hc hd hab hcd p hp
    let P := fun z => (a z, b z)
    let Q := fun z => (c z, d z)
    have t := h i N ho hs P Q (ha.prodMk hb) (hc.prodMk hd)
      (fun z hz => (anti_chart D i (hs hz) (P z)).mpr (hab z hz))
      (fun z hz => (anti_chart D i (hs hz) (Q z)).mpr (hcd z hz)) p hp
    exact (anti_chart D i (hs hp) (bracketC P Q p)).mp t

private theorem act_zero (D : SmoothDbar G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) (P : (B × V) × (B × V)) :
    actC (D.form i p) P = 0 ↔ IsAnti D i p P := by
  unfold IsAnti
  rw [anti_iff, ← D.represents i p hp P]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply (G.frame i p).injective
    rw [map_zero]
    exact h

/-- Lemma215.projected_bracket differentiates the two vanishing
projections by the product rule. The expanded equality records the sign
of the exterior derivative and the order of its two arguments. -/
private theorem tensor_at (D : SmoothDbar G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) {P Q : (B × V) → (B × V) × (B × V)}
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p)
    (a : ∀ᶠ z in 𝓝 p, IsAnti D i z (P z))
    (b : ∀ᶠ z in 𝓝 p, IsAnti D i z (Q z)) :
    actC (D.form i p) (bracketC P Q p) = omegaC (D.form i) p (P p) (Q p) := by
  have hu : ∀ᶠ z in 𝓝 p, z ∈ G.U i := (G.chart i).open_target.mem_nhds hp
  have hd : DifferentiableAt ℝ (D.form i) p :=
    ((D.smooth i).differentiableOn (by simp)).differentiableAt
      ((G.chart i).open_target.mem_nhds hp)
  have vanish {R : (B × V) → (B × V) × (B × V)}
      (hr : ∀ᶠ z in 𝓝 p, IsAnti D i z (R z)) :
      (fun z => actC (D.form i z) (R z)) =ᶠ[𝓝 p] (fun _ => (0 : B × V)) :=
    (hu.and hr).mono fun z hz => (act_zero D i hz.1 (R z)).mpr hz.2
  have sign : actC (D.form i p) (bracketC P Q p) =
      (actC (fderiv ℝ (D.form i) p (Q p).1) (P p) +
        Complex.I • actC (fderiv ℝ (D.form i) p (Q p).2) (P p)) -
      (actC (fderiv ℝ (D.form i) p (P p).1) (Q p) +
        Complex.I • actC (fderiv ℝ (D.form i) p (P p).2) (Q p)) :=
    projected_bracket hd hP hQ (vanish a) (vanish b)
  exact sign

private theorem tensor_identity (D : SmoothDbar G) (i : ι)
    {N : Set (B × V)} (ho : IsOpen N) (hs : N ⊆ G.U i)
    {P Q : (B × V) → (B × V) × (B × V)}
    (hP : DifferentiableOn ℝ P N) (hQ : DifferentiableOn ℝ Q N)
    (a : ∀ z ∈ N, IsAnti D i z (P z))
    (b : ∀ z ∈ N, IsAnti D i z (Q z)) {p : B × V} (hp : p ∈ N) :
    actC (D.form i p) (bracketC P Q p) = omegaC (D.form i) p (P p) (Q p) := by
  have hm := ho.mem_nhds hp
  exact tensor_at D i (hs hp) (hP.differentiableAt hm) (hQ.differentiableAt hm)
    (Filter.eventually_of_mem hm a) (Filter.eventually_of_mem hm b)

private theorem vertical_fixed (A : AdaptedAtlas f E S ι B V) (i : ι)
    {p : B × V} (hp : p ∈ A.U i) {P : (B × V) × (B × V)}
    (hv : IsVertical A i p P) : ∀ z ∈ A.U i, IsVertical A i z P := by
  intro z hz
  exact (A.vertical i z hz P).mpr ((A.vertical i p hp P).mp hv)

private theorem vertical_anti (D : SmoothDbar G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) {P : (B × V) × (B × V)} (hv : IsVertical G i p P) :
    ∀ z ∈ G.U i, IsAnti D i z P := by
  intro z hz
  exact anti_of_kernel (D.op (G.pt i z)) (vertical_fixed G i hp hv z hz)

private theorem vertical_vertical (D : SmoothDbar G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) {P Q : (B × V) × (B × V)}
    (hP : IsVertical G i p P) (hQ : IsVertical G i p Q) :
    omegaC (D.form i) p P Q = 0 := by
  have t := tensor_identity D i (G.chart i).open_target Set.Subset.rfl
    (fixed_diff (G.U i) P) (fixed_diff (G.U i) Q)
    (vertical_anti D i hp hP) (vertical_anti D i hp hQ) hp
  rw [fixed_bracket] at t
  exact t.symm.trans (by simp [actC])

private theorem coeff_diff (L : Lift01 G) (i : ι) {p : B × V} (hp : p ∈ G.U i) :
    DifferentiableAt ℝ (L.coeff i) p :=
  ((L.smooth i).differentiableOn (by simp)).differentiableAt
    ((G.chart i).open_target.mem_nhds hp)

private theorem Hdiff (L : Lift01 G) (i : ι) (u : Conj B) :
    DifferentiableOn ℝ (L.H i u) (G.U i) := by
  intro p hp
  exact ((coeff_diff L i hp).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (ofConj u) p).differentiableAt).differentiableWithinAt

private theorem Hrange (L : Lift01 G) (i : ι) (u : Conj B) :
    ∀ p ∈ G.U i, G.vec i p (L.H i u p) ∈ LinearMap.range (L.lift (G.pt i p)) := by
  intro p hp
  exact ⟨G.front i p u, (L.represents i p hp u).symm⟩

private theorem H_add (L : Lift01 G) (i : ι) (p : B × V) (u v : Conj B) :
    L.H i (u + v) p = L.H i u p + L.H i v p :=
  (L.coeff i p).map_add (ofConj u) (ofConj v)

private theorem H_turn (L : Lift01 G) (i : ι) {p : B × V} (hp : p ∈ G.U i)
    (u : Conj B) : L.H i (Complex.I • u) p = turn (L.H i u p) := by
  apply vec_injective G i hp
  have tv (P : (B × V) × (B × V)) : G.vec i p (turn P) = Complex.I • G.vec i p P := by
    rw [G.complexifies i p hp (turn P), G.complexifies i p hp P]
    change complexifiedValue (G.τ i p (-P.2)) (G.τ i p P.1) = _
    rw [map_neg, value_turn]
  rw [tv, L.represents i p hp, L.represents i p hp, map_smul, map_smul]

private theorem H_complex (L : Lift01 G) (i : ι) {p : B × V} (hp : p ∈ G.U i)
    (c : ℂ) (u : Conj B) :
    L.H i (c • u) p = c.re • L.H i u p + c.im • turn (L.H i u p) := by
  have hr (r : ℝ) (v : Conj B) : L.H i ((r : ℂ) • v) p = r • L.H i v p := by
    change L.coeff i p (ofConj ((r : ℂ) • v)) = r • L.coeff i p (ofConj v)
    rw [ofConj_smul, show starRingEnd ℂ (r : ℂ) = (r : ℂ) by simp,
      cast_action, map_smul]
  have hc : c • u = (c.re : ℂ) • u + (c.im : ℂ) • (Complex.I • u) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [hc, H_add, hr, hr, H_turn L i hp u]

section Calculation

variable {D : SmoothDbar G} {L M : Lift01 G}

theorem lift_splits (h : Induces L D) (x : X) (u : Conj (S (f x))) :
    G.df x (L.lift x u).1 = 0 ∧ conjMap (G.df x) (L.lift x u).2 = u := by
  have h₁ : (L.lift x u).1 = ((D.op x).val u).1 := congrArg Prod.fst (h x u)
  have h₂ : conjMap (G.df x) (L.lift x u).2 = ((D.op x).val u).2 :=
    congrArg Prod.snd (h x u)
  constructor
  · rw [h₁]
    exact (D.op x).property.1 u
  · exact h₂.trans ((D.op x).property.2 u)

private theorem anti_of_range (h : Induces L D) (x : X)
    {w : SplitComplexification (E x)} (hw : w ∈ LinearMap.range (L.lift x)) :
    w ∈ antiSpace (D.op x) := by
  rcases hw with ⟨u, rfl⟩
  change quotientProjection (G.df x) (L.lift x u) ∈ LinearMap.range (D.op x).val
  exact ⟨u, (h x u).symm⟩

private theorem Hanti (h : Induces L D) (i : ι) (u : Conj B) :
    ∀ p ∈ G.U i, IsAnti D i p (L.H i u p) := by
  intro p hp
  exact anti_of_range h (G.pt i p) (Hrange L i u p hp)

private theorem Hquot (h : Induces L D) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) (u : Conj B) :
    quotientProjection (G.df (G.pt i p)) (G.vec i p (L.H i u p)) =
      (D.op (G.pt i p)).val (G.front i p u) := by
  rw [L.represents i p hp u]
  exact h _ _

private theorem remove_first (h : Induces L D) (x : X)
    (w : SplitComplexification (E x)) :
    (removeLift L x w).1 = defect (D.op x) w := by
  let b := conjMap (G.df x) w.2
  have e : (L.lift x b).1 = ((D.op x).val b).1 := congrArg Prod.fst (h x b)
  exact congrArg (fun v : E x => w.1 - v) e

private theorem remove_vertical (h : Induces L D) (x : X)
    (w : SplitComplexification (E x)) (hw : G.df x w.1 = 0) :
    G.df x (removeLift L x w).1 = 0 ∧
      conjMap (G.df x) (removeLift L x w).2 = 0 := by
  let b := conjMap (G.df x) w.2
  have hs := lift_splits h x b
  constructor
  · change G.df x (w.1 - (L.lift x b).1) = 0
    rw [map_sub, hw, hs.1, sub_zero]
  · change conjMap (G.df x) (w.2 - (L.lift x b).2) = 0
    rw [map_sub, hs.2]
    exact sub_self b

theorem curvature_vertical (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : Conj B) :
    G.df (G.pt i p) (curvature L i p u v).1 = 0 ∧
      conjMap (G.df (G.pt i p)) (curvature L i p u v).2 = 0 := by
  have hn := (G.chart i).open_target.mem_nhds hp
  have k (a : Conj B) :
      (fun z => actC (ContinuousLinearMap.fst ℝ B V) (L.H i a z)) =ᶠ[𝓝 p]
        (fun _ => (0 : B)) := by
    refine Filter.eventually_of_mem hn ?_
    intro z hz
    change actC (ContinuousLinearMap.fst ℝ B V) (L.H i a z) = 0
    apply (G.base i z).injective
    rw [map_zero, ← G.projects i z hz]
    exact anti_base (D.op (G.pt i z)) (Hanti h i a z hz)
  have hz := fixed_projection (ContinuousLinearMap.fst ℝ B V)
    ((Hdiff L i u).differentiableAt hn) ((Hdiff L i v).differentiableAt hn)
    (k u) (k v)
  unfold curvature
  apply remove_vertical h (G.pt i p) (G.vec i p (bracketC (L.H i u) (L.H i v) p))
  rw [G.projects i p hp, hz, map_zero]

theorem F02_tensor (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : Conj B) :
    F02 L i p u v = G.frame i p
      (omegaC (D.form i) p (L.H i u p) (L.H i v p)) := by
  unfold F02 curvature
  rw [remove_first h, ← D.represents i p hp,
    tensor_identity D i (G.chart i).open_target Set.Subset.rfl
      (Hdiff L i u) (Hdiff L i v) (Hanti h i u) (Hanti h i v) hp]

private theorem vertical_horizontal (h : Induces L D) (hm : Mixed D L)
    (i : ι) {p : B × V} (hp : p ∈ G.U i)
    {P : (B × V) × (B × V)} (hv : IsVertical G i p P) (u : Conj B) :
    omegaC (D.form i) p P (L.H i u p) = 0 := by
  have t := tensor_identity D i (G.chart i).open_target Set.Subset.rfl
    (fixed_diff (G.U i) P) (Hdiff L i u)
    (vertical_anti D i hp hv) (Hanti h i u) hp
  have b := hm i (G.U i) (G.chart i).open_target Set.Subset.rfl
    (fun _ => P) (L.H i u) (fixed_diff (G.U i) P) (Hdiff L i u)
    (vertical_fixed G i hp hv) (Hrange L i u) p hp
  exact t.symm.trans ((act_zero D i hp _).mpr b)

private theorem decompose (h : Induces L D) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) (P : (B × V) × (B × V)) (hP : IsAnti D i p P) :
    ∃ u : Conj B, IsVertical G i p (P - L.H i u p) := by
  change quotientProjection (G.df (G.pt i p)) (G.vec i p P) ∈
    LinearMap.range (D.op (G.pt i p)).val at hP
  obtain ⟨b, hb⟩ := hP
  refine ⟨G.back i p b, ?_⟩
  unfold IsVertical
  rw [map_sub, map_sub, Hquot h i hp, G.front_back, hb, sub_self]

private theorem reduce_pair (h : Induces L D) (hm : Mixed D L)
    (i : ι) {p : B × V} (hp : p ∈ G.U i)
    (P Q : (B × V) × (B × V)) (u v : Conj B)
    (hP : IsVertical G i p (P - L.H i u p))
    (hQ : IsVertical G i p (Q - L.H i v p)) :
    omegaC (D.form i) p P Q = omegaC (D.form i) p (L.H i u p) (L.H i v p) := by
  exact omega_translate (D.form i) p P Q (L.H i u p) (L.H i v p)
    (vertical_horizontal h hm i hp hP v)
    (vertical_horizontal h hm i hp hQ u)
    (vertical_vertical D i hp hP hQ)

/-- The difference of lifts is conjugate vertical. The three extra
terms in the alternating derivative vanish by the two bracket conditions. -/
theorem F02_independent (h : Induces L D) (hm : Mixed D L) (hM : Induces M D)
    (i : ι) (p : B × V) (hp : p ∈ G.U i) (u v : Conj B) :
    F02 L i p u v = F02 M i p u v := by
  have diff (a : Conj B) : IsVertical G i p (M.H i a p - L.H i a p) := by
    unfold IsVertical
    rw [map_sub, map_sub, Hquot hM i hp a, Hquot h i hp a, sub_self]
  rw [F02_tensor h i p hp u v, F02_tensor hM i p hp u v]
  exact congrArg (fun a => G.frame i p a)
    (reduce_pair h hm i hp (M.H i u p) (M.H i v p) u v (diff u) (diff v)).symm

private theorem F02_add (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v w : Conj B) :
    F02 L i p (u + v) w = F02 L i p u w + F02 L i p v w := by
  rw [F02_tensor h i p hp (u + v) w, F02_tensor h i p hp u w,
    F02_tensor h i p hp v w, H_add, omega_left, map_add]

private theorem F02_smul (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (c : ℂ) (u v : Conj B) :
    F02 L i p (c • u) v = c • F02 L i p u v := by
  rw [F02_tensor h i p hp (c • u) v, F02_tensor h i p hp u v,
    H_complex L i hp c u, omega_complex, map_smul]

private theorem F02_flip (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : Conj B) :
    F02 L i p u v = -F02 L i p v u := by
  rw [F02_tensor h i p hp u v, F02_tensor h i p hp v u,
    omega_flip (D.form i) p (L.H i u p) (L.H i v p), map_neg]

end Calculation

section ChartChanges

abbrev AdaptedAtlas.changeTo (A : AdaptedAtlas f E S ι B V) (i j : ι)
    (p : B × V) : B × V := A.chart j (A.pt i p)

private theorem change_eq (A : AdaptedAtlas f E S ι B V) (i j : ι)
    {p q : B × V} (hq : q ∈ A.U j) (e : A.pt i p = A.pt j q) :
    A.changeTo i j p = q := by
  change A.chart j (A.pt i p) = q
  rw [e]
  exact (A.chart j).right_inv hq

private theorem near_change (A : AdaptedAtlas f E S ι B V) (i j : ι)
    {p q : B × V} (hp : p ∈ A.U i) (hq : q ∈ A.U j)
    (e : A.pt i p = A.pt j q) :
    ∀ᶠ z in 𝓝 p, z ∈ A.U i ∧ A.changeTo i j z ∈ A.U j ∧
      A.pt i z = A.pt j (A.changeTo i j z) ∧
      A.changeTo j i (A.changeTo i j z) = z := by
  have hsrc : A.pt i p ∈ (A.chart j).source := by
    rw [e]
    exact (A.chart j).symm.map_source hq
  have hc : Tendsto (A.pt i) (𝓝 p) (𝓝 (A.pt i p)) :=
    (A.chart i).symm.continuousAt hp
  have h₁ : ∀ᶠ z in 𝓝 p, z ∈ A.U i := (A.chart i).open_target.mem_nhds hp
  have h₂ : ∀ᶠ z in 𝓝 p, A.pt i z ∈ (A.chart j).source :=
    hc ((A.chart j).open_source.mem_nhds hsrc)
  refine (h₁.and h₂).mono ?_
  intro z hz
  have ep : A.pt j (A.changeTo i j z) = A.pt i z := (A.chart j).left_inv hz.2
  refine ⟨hz.1, (A.chart j).map_source hz.2, ep.symm, ?_⟩
  change A.chart i (A.pt j (A.changeTo i j z)) = z
  rw [ep]
  exact (A.chart i).right_inv hz.1

private theorem value_heq {x y : X} (e : x = y)
    {a b : E x} {c d : E y} (ha : HEq a c) (hb : HEq b d) :
    HEq (complexifiedValue a b) (complexifiedValue c d) := by
  subst y
  rw [eq_of_heq ha, eq_of_heq hb] <;> rfl

private theorem switch_vec (A : AdaptedAtlas f E S ι B V) (i j : ι)
    {p q : B × V} (hp : p ∈ A.U i) (hq : q ∈ A.U j)
    (e : A.pt i p = A.pt j q) (P : (B × V) × (B × V)) :
    HEq (A.vec i p P)
      (A.vec j q (pairPush (fderiv ℝ (A.changeTo i j) p) P)) := by
  rw [A.complexifies i p hp, A.complexifies j q hq]
  have t := (A.totalChange i j p q hp hq e).2
  exact value_heq (E := E) e (t P.1) (t P.2)

private theorem move_lift (L : Lift01 G) {x y : X} (e : x = y)
    {a : Conj (S (f x))} {b : Conj (S (f y))} (he : HEq a b) :
    HEq (L.lift x a) (L.lift y b) := by
  subst y
  exact heq_of_eq (congrArg (fun z => L.lift x z) (eq_of_heq he))

private theorem move_anti (D : SmoothDbar G) {x y : X} (e : x = y)
    {a : SplitComplexification (E x)} {b : SplitComplexification (E y)}
    (he : HEq a b) (ha : a ∈ antiSpace (D.op x)) : b ∈ antiSpace (D.op y) := by
  subst y
  rw [← eq_of_heq he]
  exact ha

private theorem move_defect (D : SmoothDbar G) {x y : X} (e : x = y)
    {a : SplitComplexification (E x)} {b : SplitComplexification (E y)}
    (he : HEq a b) : HEq (defect (D.op x) a) (defect (D.op y) b) := by
  subst y
  exact heq_of_eq (congrArg (defect (D.op x)) (eq_of_heq he))

private theorem switch_H (L : Lift01 G) (i j : ι)
    {p q : B × V} (hp : p ∈ G.U i) (hq : q ∈ G.U j)
    (e : G.pt i p = G.pt j q) (u a : Conj B)
    (hu : HEq (G.front i p u) (G.front j q a)) :
    pairPush (fderiv ℝ (G.changeTo i j) p) (L.H i u p) = L.H j a q := by
  have s := switch_vec G i j hp hq e (L.H i u p)
  have t : HEq (G.vec i p (L.H i u p)) (G.vec j q (L.H j a q)) := by
    rw [L.represents i p hp u, L.represents j q hq a]
    exact move_lift L e hu
  exact vec_injective G j hq (eq_of_heq (HEq.trans (HEq.symm s) t))

/-- Agreement on overlaps follows from the chain rule for Lie brackets.
Pushing the two horizontal fields into the second chart gives local
sections of the same anti-distribution. Tensoriality permits replacing
these sections by the second chart's frame fields at the point. -/
theorem F02_overlap {D : SmoothDbar G} {L : Lift01 G} (h : Induces L D)
    (i j : ι) {p q : B × V} (hp : p ∈ G.U i) (hq : q ∈ G.U j)
    (e : G.pt i p = G.pt j q) (u v a b : Conj B)
    (hu : HEq (G.front i p u) (G.front j q a))
    (hv : HEq (G.front i p v) (G.front j q b)) :
    HEq (F02 L i p u v) (F02 L j q a b) := by
  let φ := G.changeTo i j
  let ψ := G.changeTo j i
  let R := fun w : Conj B => transported φ ψ (L.H i w)
  have ep : φ p = q := change_eq G i j hq e
  have eq : ψ q = p := change_eq G j i hp e.symm
  have hφ : ContDiffAt ℝ ∞ φ p := (G.totalChange i j p q hp hq e).1
  have hψ : ContDiffAt ℝ ∞ ψ q := (G.totalChange j i q p hq hp e.symm).1
  have dh (w : Conj B) : DifferentiableAt ℝ (L.H i w) p :=
    (Hdiff L i w).differentiableAt ((G.chart i).open_target.mem_nhds hp)
  have dr (w : Conj B) : DifferentiableAt ℝ (R w) q :=
    transported_diff hφ hψ eq (dh w)
  have dr' (w : Conj B) : DifferentiableAt ℝ (R w) (φ p) := by
    rw [ep]
    exact dr w
  have rel (w : Conj B) : ∀ᶠ z in 𝓝 p,
      R w (φ z) = pairPush (fderiv ℝ φ z) (L.H i w z) := by
    have he : ∀ᶠ z in 𝓝 p, ψ (φ z) = z :=
      (near_change G i j hp hq e).mono fun _ hz => hz.2.2.2
    refine he.mono ?_
    intro z hz
    change pairPush (fderiv ℝ φ (ψ (φ z))) (L.H i w (ψ (φ z))) = _
    rw [hz]
  have ar (w : Conj B) : ∀ᶠ z in 𝓝 q, IsAnti D j z (R w z) := by
    refine (near_change G j i hq hp e.symm).mono ?_
    intro z hz
    exact move_anti D hz.2.2.1.symm
      (switch_vec G i j hz.2.1 hz.1 hz.2.2.1.symm (L.H i w (ψ z)))
      (Hanti h i w (ψ z) hz.2.1)
  have rv (w t : Conj B) (hw : HEq (G.front i p w) (G.front j q t)) :
      R w q = L.H j t q := by
    change pairPush (fderiv ℝ φ (ψ q)) (L.H i w (ψ q)) = _
    rw [eq]
    exact switch_H L i j hp hq e w t hw
  have br := bracket_map hφ (dh u) (dh v) (dr' u) (dr' v) (rel u) (rel v)
  rw [ep] at br
  have t : F02 L j q a b =
      defect (D.op (G.pt j q)) (G.vec j q (bracketC (R u) (R v) q)) := by
    rw [F02_tensor h j q hq a b, ← D.represents j q hq,
      tensor_at D j hq (dr u) (dr v) (ar u) (ar v), rv u a hu, rv v b hv]
  rw [t, br]
  unfold F02 curvature
  rw [remove_first h]
  exact move_defect D e (switch_vec G i j hp hq e (bracketC (L.H i u) (L.H i v) p))

end ChartChanges

/-- The target fiber of the global curvature tensor. -/
abbrev CurvAt (A : AdaptedAtlas f E S ι B V) (x : X) :=
  Conj (S (f x)) →ₗ[ℂ] Conj (S (f x)) →ₗ[ℂ] ↥(LinearMap.ker (A.df x))

section Descent

variable {D : SmoothDbar G} {L M : Lift01 G}

private def chartForm (h : Induces L D) (i : ι) (p : B × V) (hp : p ∈ G.U i) :
    CurvAt G (G.pt i p) := by
  refine bundleForm (ρ := G.df (G.pt i p))
    (fun a b : Conj (S (f (G.pt i p))) => F02 L i p (G.back i p a) (G.back i p b))
    ?_ ?_ ?_ ?_
  · intro a b
    exact (curvature_vertical h i p hp (G.back i p a) (G.back i p b)).1
  · intro a b c
    rw [map_add]
    exact F02_add h i p hp _ _ _
  · intro c a b
    rw [map_smul]
    exact F02_smul h i p hp _ _ _
  · intro a b
    exact F02_flip h i p hp _ _

private theorem tensor_heq (A : AdaptedAtlas f E S ι B V) {x y : X} (e : x = y)
    (F : CurvAt A x) (K : CurvAt A y)
    (t : ∀ (a b : Conj (S (f x))) (c d : Conj (S (f y))),
      HEq a c → HEq b d → HEq (F a b).val (K c d).val) : HEq F K := by
  subst y
  apply heq_of_eq
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  exact eq_of_heq (t a b a b (by rfl) (by rfl))

private theorem chartForm_agree (h : Induces L D) (i j : ι) {p q : B × V}
    (hp : p ∈ G.U i) (hq : q ∈ G.U j) (e : G.pt i p = G.pt j q) :
    HEq (chartForm h i p hp) (chartForm h j q hq) := by
  refine tensor_heq G e _ _ ?_
  intro a b c d ha hb
  change HEq (F02 L i p (G.back i p a) (G.back i p b))
    (F02 L j q (G.back j q c) (G.back j q d))
  refine F02_overlap h i j hp hq e _ _ _ _ ?_ ?_
  · rw [G.front_back, G.front_back]
    exact ha
  · rw [G.front_back, G.front_back]
    exact hb

private theorem existsForm (h : Induces L D) (x : X) :
    ∃ F : CurvAt G x, ∀ (i : ι) (p : B × V) (hp : p ∈ G.U i),
      x = G.pt i p → HEq F (chartForm h i p hp) := by
  obtain ⟨i, p, hp, rfl⟩ := G.coords x
  exact ⟨chartForm h i p hp, fun j q hq e => chartForm_agree h i j hp hq e⟩

/-- The global (1,0)-vertical component of the (0,2)-curvature.
Its value has two complex-linear conjugate base arguments. -/
def vertical02 (h : Induces L D) : (x : X) → CurvAt G x :=
  fun x => Classical.choose (existsForm h x)

private theorem vertical02_chart (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) : vertical02 h (G.pt i p) = chartForm h i p hp :=
  eq_of_heq (Classical.choose_spec (existsForm h (G.pt i p)) i p hp rfl)

theorem vertical02_eval (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : Conj B) :
    (vertical02 h (G.pt i p) (G.front i p u) (G.front i p v)).val = F02 L i p u v := by
  rw [vertical02_chart h i p hp]
  change F02 L i p (G.back i p (G.front i p u)) (G.back i p (G.front i p v)) = _
  rw [G.back_front, G.back_front]

theorem vertical02_alternating (h : Induces L D) (x : X) :
    ∀ a : Conj (S (f x)), vertical02 h x a a = 0 := by
  obtain ⟨i, p, hp, rfl⟩ := G.coords x
  intro a
  rw [vertical02_chart h i p hp]
  apply Subtype.ext
  change F02 L i p (G.back i p a) (G.back i p a) = 0
  rw [F02_tensor h i p hp, omegaC, sub_self, map_zero]

private theorem vertical02_zero (h : Induces L D) :
    vertical02 h = 0 ↔ Vanishes L := by
  constructor
  · intro hz i p hp u v
    rw [← vertical02_eval h i p hp u v, hz] <;> rfl
  · intro hf
    funext x
    obtain ⟨i, p, hp, rfl⟩ := G.coords x
    rw [vertical02_chart h i p hp]
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact hf i p hp (G.back i p a) (G.back i p b)

theorem vertical02_independent (h : Induces L D) (hm : Mixed D L) (hM : Induces M D) :
    vertical02 h = vertical02 hM := by
  funext x
  obtain ⟨i, p, hp, rfl⟩ := G.coords x
  rw [vertical02_chart h i p hp, vertical02_chart hM i p hp]
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  exact F02_independent h hm hM i p hp (G.back i p a) (G.back i p b)

end Descent

section BaseFields

/-- A conjugate base field is specified by its underlying B-valued
function. The imported parts map implements the real-pair convention. -/
def baseField (u : B → B) (s : B) : B × B :=
  parts ((0, toConj (u s)) : SplitComplexification B)

private theorem base_value (a : Conj B) :
    complexifiedValue (parts ((0, a) : SplitComplexification B)).1
      (parts ((0, a) : SplitComplexification B)).2 = (0, a) := by
  have e (w : B) : Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • w)) =
      -((2 : ℂ)⁻¹ • w) := by
    rw [smul_comm Complex.I (2 : ℂ)⁻¹, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg]
  have dbl (w : B) : (2 : ℂ)⁻¹ • w + (2 : ℂ)⁻¹ • w = w := by
    rw [← smul_add, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  rw [value_pair]
  simp only [parts, zero_add, sub_zero, e, add_neg_cancel, sub_neg_eq_add, dbl] <;> rfl

private theorem base_diff {u : B → B} {s : B} (hu : DifferentiableAt ℝ u s) :
    DifferentiableAt ℝ (baseField u) s := by
  have hz := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) s).differentiableAt
  have h₁ := ((hz.add hu).hasFDerivAt.const_smul ((2 : ℂ)⁻¹)).differentiableAt
  have h₂ := ((hu.sub hz).hasFDerivAt.const_smul Complex.I).differentiableAt
  exact h₁.prodMk (h₂.hasFDerivAt.const_smul ((2 : ℂ)⁻¹)).differentiableAt

/-- The conjugate component of the genuine complexified Lie bracket on
base coordinates. -/
def baseBracket (u v : B → B) (s : B) : Conj B :=
  (complexifiedValue (bracketC (baseField u) (baseField v) s).1
    (bracketC (baseField u) (baseField v) s).2).2

private theorem base_bracket_anti {u v : B → B} {s : B}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    complexifiedValue (bracketC (baseField u) (baseField v) s).1
      (bracketC (baseField u) (baseField v) s).2 = (0, baseBracket u v s) := by
  have van (w : B → B) :
      (fun z => actC (ContinuousLinearMap.id ℝ B) (baseField w z)) =ᶠ[𝓝 s]
        (fun _ => (0 : B)) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    have e := congrArg Prod.fst (base_value (toConj (w z)))
    rw [value_pair] at e
    exact e
  have h := fixed_projection (ContinuousLinearMap.id ℝ B)
    (base_diff hu) (base_diff hv) (van u) (van v)
  apply Prod.ext
  · rw [value_pair]
    exact h
  · rfl

def horizontal (L : Lift01 G) (i : ι) (u : B → B) (z : B × V) :
    (B × V) × (B × V) := L.H i (toConj (u z.1)) z

private theorem horizontal_diff (L : Lift01 G) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) {u : B → B} (hu : DifferentiableAt ℝ u p.1) :
    DifferentiableAt ℝ (horizontal L i u) p := by
  have d : DifferentiableAt ℝ (fun z : B × V => z.1) p :=
    (ContinuousLinearMap.fst ℝ B V).hasFDerivAt.differentiableAt
  exact (coeff_diff L i hp).clm_apply (hu.comp p d)

variable {D : SmoothDbar G} {L : Lift01 G}

private theorem project_H (h : Induces L D) (i : ι) {p : B × V}
    (hp : p ∈ G.U i) (u : Conj B) :
    pairPush (ContinuousLinearMap.fst ℝ B V) (L.H i u p) =
      parts ((0, u) : SplitComplexification B) := by
  apply pair_equal
  rw [base_value u]
  apply projection_injective (G.base i p)
  change projection (G.base i p).toLinearMap
    (complexifiedValue (L.H i u p).1.1 (L.H i u p).2.1) = _
  rw [← project_all G i p hp (L.H i u p), L.represents i p hp u]
  have t := lift_splits h (G.pt i p) (G.front i p u)
  apply Prod.ext
  · exact t.1.trans (map_zero (G.base i p)).symm
  · exact t.2

def liftedBracket (L : Lift01 G) (i : ι) (p : B × V) (u v : B → B) :
    SplitComplexification (E (G.pt i p)) :=
  G.vec i p (bracketC (horizontal L i u) (horizontal L i v) p)

/-- For arbitrary differentiable base fields the bracket of the two
horizontal lifts projects to their base bracket. -/
theorem projects_bracket (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : B → B)
    (hu : DifferentiableAt ℝ u p.1) (hv : DifferentiableAt ℝ v p.1) :
    projection (G.df (G.pt i p)) (liftedBracket L i p u v) =
      (0, G.front i p (baseBracket u v p.1)) := by
  let pr : (B × V) →L[ℝ] B := ContinuousLinearMap.fst ℝ B V
  have hpr : ContDiffAt ℝ ∞ pr p := pr.contDiff.contDiffAt
  have er (z : B × V) : fderiv ℝ pr z = pr := pr.hasFDerivAt.fderiv
  have rel (w : B → B) : ∀ᶠ z in 𝓝 p,
      baseField w (pr z) = pairPush (fderiv ℝ pr z) (horizontal L i w z) := by
    refine Filter.eventually_of_mem ((G.chart i).open_target.mem_nhds hp) ?_
    intro z hz
    rw [er z]
    exact (project_H h i hz (toConj (w z.1))).symm
  have t := bracket_map hpr (horizontal_diff L i hp hu) (horizontal_diff L i hp hv)
    (base_diff hu) (base_diff hv) (rel u) (rel v)
  rw [er p] at t
  let R := bracketC (horizontal L i u) (horizontal L i v) p
  have tt : pairPush pr R = bracketC (baseField u) (baseField v) p.1 := t.symm
  unfold liftedBracket
  rw [project_all G i p hp]
  change projection (G.base i p).toLinearMap
    (complexifiedValue (pairPush pr R).1 (pairPush pr R).2) = _
  rw [tt, base_bracket_anti hu hv]
  apply Prod.ext
  · exact map_zero (G.base i p)
  · rfl

/-- The paper's curvature convention, applied to arbitrary local base
fields, is the bracket of their lifts minus the lift of their bracket. -/
def fieldCurvature (L : Lift01 G) (i : ι) (p : B × V) (u v : B → B) :
    SplitComplexification (E (G.pt i p)) :=
  liftedBracket L i p u v - L.lift (G.pt i p) (G.front i p (baseBracket u v p.1))

theorem fieldCurvature_vertical (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : B → B)
    (hu : DifferentiableAt ℝ u p.1) (hv : DifferentiableAt ℝ v p.1) :
    projection (G.df (G.pt i p)) (fieldCurvature L i p u v) = 0 := by
  have t := lift_splits h (G.pt i p) (G.front i p (baseBracket u v p.1))
  unfold fieldCurvature
  rw [map_sub, projects_bracket h i p hp u v hu hv, sub_eq_zero]
  exact Prod.ext t.1.symm t.2.symm

/-- The vertical holomorphic component for arbitrary lifted base fields
is evaluation of the global tensor on their values at the base point.
In particular, derivatives of the arguments make no contribution. -/
theorem curvature_on_fields (h : Induces L D) (i : ι) (p : B × V)
    (hp : p ∈ G.U i) (u v : B → B)
    (hu : DifferentiableAt ℝ u p.1) (hv : DifferentiableAt ℝ v p.1) :
    (fieldCurvature L i p u v).1 =
      (vertical02 h (G.pt i p) (G.front i p (toConj (u p.1)))
        (G.front i p (toConj (v p.1)))).val := by
  have t := congrArg Prod.snd (projects_bracket h i p hp u v hu hv)
  change conjMap (G.df (G.pt i p)) (liftedBracket L i p u v).2 =
    G.front i p (baseBracket u v p.1) at t
  have aa (w : B → B) : ∀ᶠ z in 𝓝 p, IsAnti D i z (horizontal L i w z) :=
    Filter.eventually_of_mem ((G.chart i).open_target.mem_nhds hp) fun z hz =>
      Hanti h i (toConj (w z.1)) z hz
  rw [vertical02_eval h i p hp]
  unfold fieldCurvature
  rw [← t]
  change (removeLift L (G.pt i p) (liftedBracket L i p u v)).1 = _
  rw [remove_first h]
  unfold liftedBracket
  rw [← D.represents i p hp,
    tensor_at D i hp (horizontal_diff L i hp hu) (horizontal_diff L i hp hv)
      (aa u) (aa v), F02_tensor h i p hp] <;> rfl

end BaseFields

/-- Corollary 2.10. For every inducing (0,1)-connection, integrability
is equivalent to mixed relative holomorphicity and vanishing of the
(1,0)-vertical curvature tensor. The second conclusion identifies the
whole global tensor for any two mixed relatively holomorphic lifts. -/
theorem corollary_2_10_global (D : SmoothDbar G) (L : Lift01 G) (h : Induces L D) :
    (Integrable D ↔ Mixed D L ∧ vertical02 h = 0) ∧
    (Mixed D L → ∀ (M : Lift01 G) (hM : Induces M D),
      Mixed D M → vertical02 h = vertical02 hM) := by
  constructor
  · rw [bracket_iff D, vertical02_zero h]
    constructor
    · intro hc
      constructor
      · intro i N ho hs P Q hP hQ hV hH
        exact hc i N ho hs P Q hP hQ
          (fun z hz => anti_of_kernel (D.op (G.pt i z)) (hV z hz))
          (fun z hz => anti_of_range h (G.pt i z) (hH z hz))
      · intro i p hp u v
        have hb := hc i (G.U i) (G.chart i).open_target Set.Subset.rfl
          (L.H i u) (L.H i v) (Hdiff L i u) (Hdiff L i v)
          (Hanti h i u) (Hanti h i v) p hp
        unfold F02 curvature
        rw [remove_first h]
        exact (anti_iff (D.op (G.pt i p)) _).mp hb
    · rintro ⟨hm, hf⟩ i N ho hs P Q hP hQ a b p hp
      obtain ⟨u, hu⟩ := decompose h i (hs hp) (P p) (a p hp)
      obtain ⟨v, hv⟩ := decompose h i (hs hp) (Q p) (b p hp)
      apply (act_zero D i (hs hp) _).mp
      rw [tensor_identity D i ho hs hP hQ a b hp,
        reduce_pair h hm i (hs hp) (P p) (Q p) u v hu hv]
      apply (G.frame i p).injective
      rw [map_zero, ← F02_tensor h i p (hs hp) u v]
      exact hf i p (hs hp) u v
  · intro hm M hM _
    exact vertical02_independent h hm hM

end NzLean.ComplexGeometry.Corollary210

end
