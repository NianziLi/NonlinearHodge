import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonReduction
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section

open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff BigOperators

namespace NzLean.NonlinearHarmonicMetrics
namespace CartanRay

/-
Source: G-harmonic metrics and Higgs bundles, line 1986, in the
centralizing-direction argument for Theorem 5.16.
We use tangent coordinates at the group identity. The compact Lie
algebra is the real span of velocities of subgroup curves at the identity.
-/

section Tangent

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

def velocities (K : Subgroup G) : Set E :=
  {v | ∃ (c : ℝ → K) (D : ℝ →L[ℝ] E), c 0 = 1 ∧
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => (c t).val) (0 : ℝ) D ∧ D 1 = v}

def compactTangent (K : Subgroup G) : Submodule ℝ E :=
  Submodule.span ℝ (velocities E K)

end Tangent

section Conjugation

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The differential of conjugation at the identity. -/
def groupAd (g : G) : E →L[ℂ] E :=
  mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y : G => g * y * g⁻¹) (1 : G)

def differentialAtOne (f : G → E) : E →L[ℂ] E :=
  mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f (1 : G)

lemma groupAd_one [IsManifold 𝓘(ℂ,E) ∞ G] (x : E) :
    groupAd E (1 : G) x = x := by
  have h : (fun y : G => (1 : G) * y * (1 : G)⁻¹) = (id : G → G) := by
    funext y
    simp
  unfold groupAd
  rw [h, mfderiv_id]
  rfl

end Conjugation

def multiplyI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- With the convention `[U,A] = d₁(g ↦ Ad(g)A) U`, antisymmetry
expresses `ad A` as the negative of this differential. -/
def adOperator (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (A : E) : E →ₗ[ℝ] E :=
  -(((differentialAtOne E (fun g : G => groupAd E g A)).restrictScalars ℝ).toLinearMap)

def imaginaryEmbedding (k : Submodule ℝ E) : k →ₗ[ℝ] E :=
  (multiplyI E).toLinearMap.comp k.subtype

/-- The real subspace `i k` of the complex tangent space. -/
def pSpace (k : Submodule ℝ E) : Submodule ℝ E :=
  (imaginaryEmbedding k).range

lemma multiplyI_mem (k : Submodule ℝ E) (A : pSpace k) :
    Complex.I • A.val ∈ k := by
  obtain ⟨b, hb⟩ := A.property
  rw [← hb]
  change Complex.I • (Complex.I • b.val) ∈ k
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  exact k.neg_mem b.property

variable (k : Submodule ℝ E)
  (direct : ∀ b : k, Complex.I • b.val ∈ k → b = 0)
  (spans : Function.Surjective (ChernConnection.sumMap k))

/-- The Cartan projection from the real-form splitting. -/
def projectP : E →ₗ[ℝ] pSpace k :=
  (imaginaryEmbedding k).rangeRestrict.comp
    ((LinearMap.snd ℝ k k).comp
      (SimpsonReduction.decompose k direct spans).toLinearMap)

lemma projectP_sum (a b : k) :
    projectP k direct spans (ChernConnection.sumMap k (a,b)) =
      (imaginaryEmbedding k).rangeRestrict b := by
  have h : SimpsonReduction.decompose k direct spans
      (ChernConnection.sumMap k (a,b)) = (a,b) :=
    (LinearEquiv.ofBijective (ChernConnection.sumMap k)
      ⟨ChernConnection.sumMap_injective k direct, spans⟩).symm_apply_apply _
  change (imaginaryEmbedding k).rangeRestrict
    (SimpsonReduction.decompose k direct spans
      (ChernConnection.sumMap k (a,b))).2 = _
  rw [h]

lemma projectP_real (b : k) : projectP k direct spans b.val = 0 := by
  have h := projectP_sum k direct spans b 0
  change projectP k direct spans (b.val + Complex.I • (0 : E)) =
    (imaginaryEmbedding k).rangeRestrict (0 : k) at h
  rw [smul_zero, add_zero] at h
  rw [h]
  apply Subtype.ext
  change Complex.I • (0 : E) = (0 : E)
  rw [smul_zero]

lemma projectP_imaginary (A : pSpace k) :
    projectP k direct spans A.val = A := by
  obtain ⟨b, hb⟩ := A.property
  have h := projectP_sum k direct spans 0 b
  change projectP k direct spans ((0 : E) + imaginaryEmbedding k b) =
    (imaginaryEmbedding k).rangeRestrict b at h
  rw [zero_add] at h
  rw [← hb]
  exact h.trans (Subtype.ext hb)

end Coordinates

section Isotropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- Conjugating a subgroup curve by an element of the subgroup gives
another subgroup curve. Differentiation proves preservation of k. -/
lemma groupAd_mem (K : Subgroup G) (g : K) (x : E)
    (hx : x ∈ compactTangent E K) :
    groupAd E g.val x ∈ compactTangent E K := by
  let F : G → G := fun y => g.val * y * g.val⁻¹
  let D := (groupAd E g.val).restrictScalars ℝ
  have hs : compactTangent E K ≤ (compactTangent E K).comap D.toLinearMap := by
    unfold compactTangent
    refine Submodule.span_le.mpr ?_
    intro v hv
    change groupAd E g.val v ∈ compactTangent E K
    by_cases hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) F (1 : G)
    · obtain ⟨c, L, h0, hL, rfl⟩ := hv
      have hc : (c 0).val = (1 : G) := congrArg (Subtype.val : K → G) h0
      have hF : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) F (c 0).val D := by
        rw [hc]
        exact ChernConnection.mfderiv_real_of_holomorphic hf
      have hcomp := hF.comp (0 : ℝ) hL
      change groupAd E g.val (L 1) ∈ Submodule.span ℝ (velocities E K)
      apply Submodule.subset_span
      refine ⟨fun t => g * c t * g⁻¹, D.comp L, ?_, ?_, ?_⟩
      · simp [h0]
      · exact hcomp
      · rfl
    · have hz : groupAd E g.val = 0 := by
        change mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) F (1 : G) = 0
        simp [mfderiv, hf]
      rw [hz]
      exact (compactTangent E K).zero_mem
  exact hs hx

/-- The isotropy action on p is the restriction of the group adjoint action. -/
def isotropy (K : Subgroup G) (g : K) (A : pSpace (compactTangent E K)) :
    pSpace (compactTangent E K) :=
  ⟨groupAd E g.val A.val, by
    obtain ⟨a, ha⟩ := A.property
    rw [← ha]
    change groupAd E g.val (Complex.I • a.val) ∈ pSpace (compactTangent E K)
    rw [map_smul]
    exact ⟨⟨groupAd E g.val a.val, groupAd_mem K g a.val a.property⟩, rfl⟩⟩

end Isotropy

section Weights

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sum of all positive real eigenspaces, with no choice of eigenbasis. -/
def positiveSpace (L : E →ₗ[ℝ] E) : Submodule ℝ E :=
  ⨆ r : {r : ℝ // 0 < r},
    LinearMap.ker (L - r.val • (LinearMap.id : E →ₗ[ℝ] E))

lemma positive_annihilated (L : E →ₗ[ℝ] E) (φ : E →ₗ[ℝ] ℝ)
    (h : ∀ x, φ (L x) = 0) (U : E) (hU : U ∈ positiveSpace L) :
    φ U = 0 := by
  have hs : positiveSpace L ≤ LinearMap.ker φ := by
    unfold positiveSpace
    refine iSup_le ?_
    intro r x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change L x - r.val • x = 0 at hx
    have hzero := h x
    rw [sub_eq_zero.mp hx, map_smul, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt r.property)
  exact LinearMap.mem_ker.mp (hs hU)

end Weights

section Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Differentiating the invariant squared norm gives orthogonality to
the infinitesimal orbit direction. -/
lemma norm_curve_orthogonal {u : ℝ → V} {v : V}
    (hu : HasDerivAt u v (0 : ℝ)) (hn : ∀ t, ‖u t‖ = ‖u 0‖) :
    inner ℝ (u 0) v = 0 := by
  have he : (fun t => inner ℝ (u t) (u t)) =
      (fun _ : ℝ => ‖u 0‖ ^ 2) := by
    funext t
    rw [real_inner_self_eq_norm_sq, hn t]
  have hd := hu.inner ℝ hu
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (‖u 0‖ ^ 2))
  linarith only [hz, real_inner_comm (u 0) v]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pairing (q : E →L[ℝ] V) (A : E) : E →ₗ[ℝ] ℝ where
  toFun x := inner ℝ (q A) (q x)
  map_add' x y := by rw [map_add, inner_add_right]
  map_smul' r x := by
    change inner ℝ (q A) (q (r • x)) = r * inner ℝ (q A) (q x)
    rw [map_smul, inner_smul_right]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- Differentiate the two orbit identities along an arbitrary subgroup
curve. The exponential curve in the paper is one such curve. -/
lemma differentiate_velocity (K : Subgroup G) (f : G → E) (q : E →L[ℝ] V)
    (hn : ∀ g : K, ‖q (f g.val)‖ = ‖q (f 1)‖)
    (hi : ∀ g : K, q (Complex.I • f g.val) = 0)
    (v : E) (hv : v ∈ velocities E K) :
    inner ℝ (q (f 1)) (q (differentialAtOne E f v)) = 0 ∧
      q (Complex.I • differentialAtOne E f v) = 0 := by
  by_cases hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f (1 : G)
  · obtain ⟨c, L, h0, hL, rfl⟩ := hv
    have hc : (c 0).val = (1 : G) := congrArg (Subtype.val : K → G) h0
    have hF : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) f (c 0).val
        ((differentialAtOne E f).restrictScalars ℝ) := by
      rw [hc]
      exact ChernConnection.mfderiv_real_of_holomorphic hf
    have hcomp := hF.comp (0 : ℝ) hL
    have hD := hcomp.2.hasFDerivAt (by simp)
    have hpath := hD.hasDerivAt
    change HasDerivAt (fun t => f (c t).val)
      (differentialAtOne E f (L 1)) (0 : ℝ) at hpath
    have hq : HasDerivAt (fun t => q (f (c t).val))
        (q (differentialAtOne E f (L 1))) (0 : ℝ) :=
      q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    have hqi : HasDerivAt (fun t => q (Complex.I • f (c t).val))
        (q (Complex.I • differentialAtOne E f (L 1))) (0 : ℝ) :=
      (q.comp (multiplyI E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    constructor
    · have h := norm_curve_orthogonal hq
        (fun t => (hn (c t)).trans (hn (c 0)).symm)
      simpa only [hc] using h
    · have he : (fun t => q (Complex.I • f (c t).val)) =
          (fun _ : ℝ => (0 : V)) := funext fun t => hi (c t)
      rw [he] at hqi
      exact hqi.unique (hasDerivAt_const (0 : ℝ) (0 : V))
  · have hz : differentialAtOne E f = 0 := by
      simp [differentialAtOne, mfderiv, hf]
      rfl
    simp [hz]

/-- The compact summand gives a tangent to a constant-norm orbit.
Complex linearity and preservation of the compact real form imply
that the bracket from the imaginary summand has zero p projection. -/
lemma bracket_orthogonal [IsManifold 𝓘(ℂ,E) ∞ G] (K : Subgroup G)
    (spans : Function.Surjective (ChernConnection.sumMap (compactTangent E K)))
    (q : E →L[ℝ] V) (A : E)
    (hn : ∀ g : K, ‖q (groupAd E g.val A)‖ = ‖q A‖)
    (hi : ∀ g : K, q (Complex.I • groupAd E g.val A) = 0)
    (X : E) : pairing q A (adOperator G A X) = 0 := by
  let f : G → E := fun g => groupAd E g A
  have h1 : f 1 = A := groupAd_one (G := G) E A
  have normK (g : K) : ‖q (f g.val)‖ = ‖q (f 1)‖ := by
    rw [h1]
    exact hn g
  let D := (differentialAtOne E f).restrictScalars ℝ
  let P := (pairing q A).comp D.toLinearMap
  let B := ((q.comp (multiplyI E)).comp D).toLinearMap
  have hs : compactTangent E K ≤ LinearMap.ker P ⊓ LinearMap.ker B := by
    unfold compactTangent
    refine Submodule.span_le.mpr ?_
    intro v hv
    have h := differentiate_velocity K f q normK hi v hv
    rw [h1] at h
    refine ⟨?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      exact h.1
    · apply LinearMap.mem_ker.mpr
      exact h.2
  obtain ⟨⟨a,b⟩,rfl⟩ := spans X
  have ha : P a.val = 0 := LinearMap.mem_ker.mp (hs a.property).1
  have hb : B b.val = 0 := LinearMap.mem_ker.mp (hs b.property).2
  change inner ℝ (q A) (q (differentialAtOne E f a.val)) = 0 at ha
  change q (Complex.I • differentialAtOne E f b.val) = 0 at hb
  change inner ℝ (q A)
    (q (-(differentialAtOne E f (a.val + Complex.I • b.val)))) = 0
  rw [map_add (differentialAtOne E f), map_smul (differentialAtOne E f),
    map_neg q, map_add q, hb, add_zero, inner_neg_right, ha, neg_zero]

end Metric

end CartanRay

open CartanRay

/-- Positive weight directions are orthogonal to the Cartan ray after
projection to p. The faithful holomorphic action realizes G in Aut₀(Y),
and the stabilizer equation uses the pullback of the fiber form.

The directness and spanning conditions express the compact real form.
An invariant metric on G/K is specified at eK by an Ad(K)-invariant
inner product on p. Here `frame` gives its linear coordinates and
`metric` expresses its isotropy invariance. The proof uses only these
real-form and metric properties of the reductive setting. -/
lemma positiveWeightCartanOrthogonality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [ConnectedSpace G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ,F) ∞ Y] [MulAction G Y] [FaithfulSMul G Y]
    (_holomorphic : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,F)) 𝓘(ℂ,F)
      (fun z : G × Y => z.1 • z.2))
    (omegaY : (y : Y) → TangentSpace 𝓘(ℂ,F) y → TangentSpace 𝓘(ℂ,F) y → ℝ)
    (K : Subgroup G) (_compact : IsCompact (K : Set G))
    (_stabilizer : ∀ g : G, g ∈ K ↔ ∀ (y : Y) (v w : TangentSpace 𝓘(ℂ,F) y),
      omegaY (g • y)
        (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) (fun z : Y => g • z) y v)
        (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) (fun z : Y => g • z) y w) = omegaY y v w)
    (direct : ∀ b : compactTangent E K,
      Complex.I • b.val ∈ compactTangent E K → b = 0)
    (spans : Function.Surjective (ChernConnection.sumMap (compactTangent E K)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (frame : pSpace (compactTangent E K) ≃ₗ[ℝ] V)
    (metric : ∀ (g : K) (Z : pSpace (compactTangent E K)),
      ‖frame (isotropy K g Z)‖ = ‖frame Z‖)
    (A : pSpace (compactTangent E K)) (U : E)
    (hU : U ∈ positiveSpace (adOperator G A.val)) :
    inner ℝ (frame A) (frame (projectP (compactTangent E K) direct spans U)) = 0 := by
  let k := compactTangent E K
  let q : E →L[ℝ] V :=
    (frame.toLinearMap.comp (projectP k direct spans)).toContinuousLinearMap
  have qp (a : pSpace k) : q a.val = frame a := by
    change frame (projectP k direct spans a.val) = frame a
    rw [projectP_imaginary k direct spans a]
  have hn (g : K) : ‖q (groupAd E g.val A.val)‖ = ‖q A.val‖ := by
    change ‖q (isotropy K g A).val‖ = ‖q A.val‖
    rw [qp (isotropy K g A), qp A]
    exact metric g A
  have hi (g : K) : q (Complex.I • groupAd E g.val A.val) = 0 := by
    let b : k := ⟨Complex.I • (isotropy K g A).val,
      multiplyI_mem k (isotropy K g A)⟩
    change frame (projectP k direct spans b.val) = 0
    rw [projectP_real k direct spans b, map_zero]
  have h := positive_annihilated (adOperator G A.val) (pairing q A.val)
    (bracket_orthogonal K spans q A.val hn hi) U hU
  change inner ℝ (q A.val) (q U) = 0 at h
  rw [qp A] at h
  exact h

end NzLean.NonlinearHarmonicMetrics

end
