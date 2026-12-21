import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import NonlinearBKNMorphism.Geometry.ComplexBundles.LocalQuotientSplitting
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothVerticalFactorization
import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalTensorTranslations

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Definition of a dbar-operator and
Lemma 2.4, lem:dbar_affine_space.

We use the smooth complex fiber bundle of Definition 2.1 and its actual
complexified tangent quotient. A partition of unity supplies a global
splitting. The difference of splittings factors through the relative
holomorphic tangent bundle, and finite-dimensional contraction identifies
this difference with a tensor section.
-/

noncomputable section

open TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology
open NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.VerticalContraction
open ComplexFiberBundle.Geometry.ComplexBundles.VerticalFactorization

namespace ComplexFiberBundle.Geometry.DolbeaultOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- Smooth splittings on the antiholomorphic part of the pulled-back
complexified base tangent bundle. -/
abbrev QuotientDbar := {D : MapFamily P // VerticalTranslation.IsDbar P D}

private theorem splitting_iff (D : MapFamily P) :
    VerticalTranslation.IsDbar P D ↔ SmoothMorphism P D ∧
      ∀ (x : X) (a : ↥(antiSpace B)), baseProjection P x (D x a) = a.val := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x a
    obtain ⟨_, hid⟩ := h.2 x
    exact congrArg (fun b : ↥(antiSpace B) => b.val) (LinearMap.congr_fun hid a)
  · intro h
    refine ⟨h.1, ?_⟩
    intro x
    have hm : ∀ a : ↥(antiSpace B),
        ((baseProjection P x).comp (D x)) a ∈ antiSpace B := by
      intro a
      change baseProjection P x (D x a) ∈ antiSpace B
      rw [h.2 x a]
      exact a.property
    refine ⟨hm, ?_⟩
    apply LinearMap.ext
    intro a
    exact Subtype.ext (h.2 x a)

section TangentFrames

open NzLean.DifferentialGeometry.Bundle214
open FrameAlgebra

section DifferentialTests

variable (B V)

/-- The tangent chart in Definition 2.1 uses the real manifold derivative
of the total-space chart centered at x, evaluated at y. -/
theorem chartD_eq_mfderiv (x y : X) :
    chartD B V x y =
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) (chartAt (B × V) x) y).toLinearMap :=
  rfl

/-- The smoothness test underlying the vertical endomorphism and the
real and imaginary components of every adapted tangent frame. -/
theorem smoothTangentAt_iff_mfderiv (a : (y : X) → RealT B V y) (x : X) :
    SmoothTangentAt B V a x ↔
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
        (fun y : X => (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V)
          (chartAt (B × V) x) y (a y) : B × V)) x :=
  Iff.rfl

/-- The ordinary complex-linear extension of the real differential of
an arbitrary complex-valued function, in real pair coordinates. -/
def complexifiedScalarD (x : X) (z : ComplexTangent B V x) (g : X → ℂ) : ℂ :=
  scalarD B V g x (vr z) + Complex.I * scalarD B V g x (vi z)

/-- The imported CVec convention normalizes the action by one half. -/
theorem tangentAction_eq_mfderiv (x : X) (z : ComplexTangent B V x) (g : X → ℂ) :
    tangentAction B V x z g = complexifiedScalarD B V x z g / 2 :=
  rfl

/-- The field action is the pointwise extension of that differential. -/
theorem fieldAction_eq_mfderiv (a : (y : X) → ComplexTangent B V y) (g : X → ℂ) :
    fieldAction B V a g = fun y => complexifiedScalarD B V y (a y) g / 2 :=
  rfl

private theorem tangentAction_double (x : X) (z : ComplexTangent B V x) (g : X → ℂ) :
    tangentAction B V x (z + z) g = complexifiedScalarD B V x z g := by
  change (scalarD B V g x (vr z + vr z) +
      Complex.I * scalarD B V g x (vi z + vi z)) / 2 =
    scalarD B V g x (vr z) + Complex.I * scalarD B V g x (vi z)
  rw [map_add, map_add, mul_add, div_eq_iff (two_ne_zero : (2 : ℂ) ≠ 0), mul_two]
  exact add_add_add_comm _ _ _ _

private theorem smoothTangentDouble_iff (a : (y : X) → RealT B V y) (x : X) :
    SmoothTangentAt B V (fun y => a y + a y) x ↔ SmoothTangentAt B V a x := by
  unfold SmoothTangentAt
  constructor
  · intro h
    have hc : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℝ) ∞
        (fun _ : X => (2 : ℝ)⁻¹) x := contMDiffAt_const
    apply (hc.smul h).congr_of_eventuallyEq
    filter_upwards [] with y
    change chartD B V x y (a y) = (2 : ℝ)⁻¹ • chartD B V x y (a y + a y)
    rw [map_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
  · intro h
    apply (h.add h).congr_of_eventuallyEq
    filter_upwards [] with y
    exact map_add (chartD B V x y) (a y) (a y)

private theorem existsHalfVector {M : Type*} [AddCommGroup M] [Module ℂ M] (v : M) :
    ∃ u : M, v = u + u := by
  refine ⟨(2 : ℂ)⁻¹ • v, ?_⟩
  rw [← two_smul ℂ, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- Involutivity in Definition 2.1 is equivalent to closure under the
usual commutator of complexified derivations on smooth function germs.
Doubling the input fields cancels the normalization at each application.
Halving the output witness recovers the ordinary bracket. Both changes
of variables preserve the distribution and smoothness. -/
theorem bracketClosed_iff_mfderiv
    (A : (x : X) → Submodule ℂ (ComplexTangent B V x)) :
    BracketClosed B V A ↔
      ∀ (a b : (y : X) → A y) (x : X),
        SmoothComplexAt B V (fun y => (a y).val) x →
        SmoothComplexAt B V (fun y => (b y).val) x →
        ∃ t : A x, ∀ g : X → ℂ,
          ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) ∞ g x →
          complexifiedScalarD B V x t.val g =
            complexifiedScalarD B V x (a x).val
              (fun y => complexifiedScalarD B V y (b y).val g) -
            complexifiedScalarD B V x (b x).val
              (fun y => complexifiedScalarD B V y (a y).val g) := by
  have hs (a : (y : X) → A y) (x : X) :
      SmoothComplexAt B V (fun y => ((a + a) y).val) x ↔
        SmoothComplexAt B V (fun y => (a y).val) x :=
    and_congr (smoothTangentDouble_iff B V (fun y => vr (a y).val) x)
      (smoothTangentDouble_iff B V (fun y => vi (a y).val) x)
  have twice (a b : (y : X) → A y) (x : X) (g : X → ℂ) :
      fieldAction B V (fun y => ((a + a) y).val)
        (fieldAction B V (fun y => ((b + b) y).val) g) x =
      complexifiedScalarD B V x (a x).val
        (fun y => complexifiedScalarD B V y (b y).val g) := by
    have hb : fieldAction B V (fun y => ((b + b) y).val) g =
        fun y => complexifiedScalarD B V y (b y).val g := by
      funext y
      exact tangentAction_double B V y (b y).val g
    rw [hb]
    exact tangentAction_double B V x (a x).val
      (fun y => complexifiedScalarD B V y (b y).val g)
  constructor
  · intro h a b x ha hb
    obtain ⟨t, ht⟩ := h (a + a) (b + b) x ((hs a x).mpr ha) ((hs b x).mpr hb)
    obtain ⟨s, rfl⟩ := existsHalfVector t
    refine ⟨s, ?_⟩
    intro g hg
    have he := ht g hg
    rw [twice a b x g, twice b a x g] at he
    exact (tangentAction_double B V x s.val g).symm.trans he
  · intro h a b x ha hb
    obtain ⟨u, rfl⟩ := existsHalfVector a
    obtain ⟨v, rfl⟩ := existsHalfVector b
    obtain ⟨t, ht⟩ := h u v x ((hs u x).mp ha) ((hs v x).mp hb)
    refine ⟨t + t, ?_⟩
    intro g hg
    rw [twice u v x g, twice v u x g]
    exact (tangentAction_double B V x t.val g).trans (ht g hg)

end DifferentialTests

/-- The integrability field of the given complex fiber bundle yields
the ordinary Lie bracket condition on its actual vertical eigenspaces. -/
theorem verticalBracketOnGerms (a b : (y : X) → P.T10 y) (x : X)
    (ha : SmoothComplexAt B V (fun y => (a y).val) x)
    (hb : SmoothComplexAt B V (fun y => (b y).val) x) :
    ∃ t : P.T10 x, ∀ g : X → ℂ,
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) ∞ g x →
      complexifiedScalarD B V x t.val g =
        complexifiedScalarD B V x (a x).val
          (fun y => complexifiedScalarD B V y (b y).val g) -
        complexifiedScalarD B V x (b x).val
          (fun y => complexifiedScalarD B V y (a y).val g) :=
  (bracketClosed_iff_mfderiv B V (fun y => P.T10 y)).mp P.integrable a b x ha hb

/-- The projection on a representative is the complexification of the
actual real manifold derivative. The discarded subspace is the conjugate
of the relative holomorphic tangent. -/
theorem quotientTangentFormulas (x : X) (z : ComplexTangent B V x) :
    baseProjection P x ((barred (P.T10 x)).mkQ z) =
      vec (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x (vr z) : B)
          (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x (vi z) : B) ∧
    conjugateVec z = vec (vr z) (-(vi z)) ∧
    (z ∈ barred (P.T10 x) ↔ conjugateVec z ∈ P.T10 x) ∧
    ∀ k : ↥(P.T10 x), verticalInclusion P x k =
      (barred (P.T10 x)).mkQ k.val := by
  refine ⟨?_, ?_, Iff.rfl, fun _ => rfl⟩
  · exact projection_class P x z
  · apply vec_ext <;> rfl

/-- The positive imaginary eigenspace of the complexified vertical J
and the graph describing its conjugate, in the real pair convention. -/
theorem verticalEigenspaces (x : X) (z : ComplexTangent B V x) :
    (z ∈ P.T10 x ↔ ∃ a b : verticalSpace B V P.f x,
      z = vec a.val b.val ∧
        vec (P.J x a).val (P.J x b).val = Complex.I • z) ∧
    (z ∈ barred (P.T10 x) ↔ ∃ a : verticalSpace B V P.f x,
      z = vec a.val (P.J x a).val) := by
  have graph (t : ComplexTangent B V x) :
      t ∈ P.T10 x ↔ ∃ a : verticalSpace B V P.f x,
        t = vec a.val (-(P.J x a).val) := by
    constructor
    · rintro ⟨a, ha⟩
      first
      | exact ⟨a, ha⟩
      | exact ⟨a, Eq.symm ha⟩
      | refine ⟨a, ?_⟩
        apply vec_ext
        · first | exact ha.1 | exact ha.1.symm
        · first | exact ha.2 | exact ha.2.symm
      | refine ⟨⟨vr t, a⟩, ?_⟩
        apply vec_ext
        · rfl
        · first | exact ha | exact ha.symm
      | obtain ⟨hv, he⟩ := ha
        first | exact ⟨⟨a, hv⟩, he⟩ | exact ⟨⟨a, hv⟩, he.symm⟩
    · rintro ⟨a, rfl⟩
      first
      | exact ⟨a, rfl⟩
      | exact ⟨a, rfl, rfl⟩
      | exact ⟨a.property, rfl⟩
      | exact ⟨a.val, a.property, rfl⟩
  constructor
  · rw [graph z]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, -(P.J x a), rfl, ?_⟩
      rw [(vecCoordinateLaws a.val (-(P.J x a).val)).2.2]
      apply vec_ext
      · exact (neg_neg (P.J x a).val).symm
      · change (P.J x (-(P.J x a))).val = a.val
        rw [map_neg, P.square x a, neg_neg]
    · rintro ⟨a, b, rfl, he⟩
      rw [(vecCoordinateLaws a.val b.val).2.2] at he
      have h : (P.J x a).val = -b.val :=
        congrArg (fun t : ComplexTangent B V x => vr t) he
      refine ⟨a, ?_⟩
      rw [h, neg_neg]
  · change conjugateVec z ∈ P.T10 x ↔ _
    rw [graph (conjugateVec z)]
    constructor
    · rintro ⟨a, ha⟩
      have h := congrArg (fun t : ComplexTangent B V x => conjugateVec t) ha
      simp only [conjugate_twice] at h
      refine ⟨a, h.trans ?_⟩
      apply vec_ext
      · rfl
      · exact neg_neg (P.J x a).val
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩

/-- The adapted charts cover X. Their synthesis maps send the standard
columns to the specified smooth bases and have two-sided coordinate
inverses. In quotient coordinates precisely the barred vertical block
of the ambient tangent coordinates is discarded. -/
theorem adaptedFrameLaws (x : X) :
    (∃ A : Patch P, x ∈ A.dom) ∧
    ∀ A : Patch P, x ∈ A.dom →
      (∀ j : Fin A.n, SmoothBaseAt B V P.f (A.u j) x ∧
        (A.uMap x (unitColumn j)).val = A.u j x) ∧
      (∀ i : Fin A.m, SmoothComplexAt B V (A.k i) x ∧
        (A.kMap x (unitColumn i)).val = A.k i x) ∧
      Function.LeftInverse (decode (A.uMap x)) (A.uMap x) ∧
      Function.RightInverse (decode (A.uMap x)) (A.uMap x) ∧
      Function.LeftInverse (decode (A.kMap x)) (A.kMap x) ∧
      Function.RightInverse (decode (A.kMap x)) (A.kMap x) ∧
      Function.LeftInverse (decode (A.eMap x)) (A.eMap x) ∧
      Function.RightInverse (decode (A.eMap x)) (A.eMap x) ∧
      ∀ z : ComplexTangent B V x,
        decode (A.eMap x) ((barred (P.T10 x)).mkQ z) =
          ((decode (A.totalMap x) z).1.2, (decode (A.totalMap x) z).2) := by
  refine ⟨patches_cover P x, ?_⟩
  intro A hx
  refine ⟨?_, ?_, decode_apply (A.uBij hx), apply_decode (A.uBij hx),
    decode_apply (A.kBij hx), apply_decode (A.kBij hx),
    decode_apply (A.eBij hx), apply_decode (A.eBij hx), ?_⟩
  · intro j
    exact ⟨A.uSmooth x hx j,
      (frameIn_val (A.uFrame x hx) (unitColumn j)).trans
        (columns_unit (fun i => A.u i x) j)⟩
  · intro i
    exact ⟨A.kSmooth x hx i,
      (frameIn_val (A.kFrame x hx) (unitColumn i)).trans
        (columns_unit (fun j => A.k j x) i)⟩
  · intro z
    have h := A.classTotal hx (decode (A.totalMap x) z)
    rw [apply_decode (A.totalBij hx)] at h
    rw [h, decode_apply (A.eBij hx)]

/-- The operator test is equivalent to the splitting equation and the
existence of smooth tangent lifts of all local input columns. -/
theorem isDbar_iff_liftedColumns (D : MapFamily P) :
    VerticalTranslation.IsDbar P D ↔
      (∀ (x : X) (a : ↥(antiSpace B)), baseProjection P x (D x a) = a.val) ∧
      ∀ A : Patch P, ∀ x ∈ A.dom, ∀ v : Column A.n,
        SmoothQuotientAt P (fun y => D y (A.uMap y v)) x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  rw [splitting_iff P D]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨hp, ?_⟩
    intro A x ha v
    exact (A.quotientSmooth_iff ha (fun y => D y (A.uMap y v))).mpr
      (jointAt_iff.mp (h A A x ha ha) v)
  · rintro ⟨hp, h⟩
    refine ⟨?_, hp⟩
    intro A C x ha hc
    apply jointAt_iff.mpr
    intro v
    exact (C.quotientSmooth_iff hc (fun y => D y (A.uMap y v))).mp
      (h A x ha v)

end TangentFrames

private theorem verticalData (x : X) :
    Function.Injective (verticalInclusion P x) ∧
      ∀ k : ↥(P.T10 x), baseProjection P x (verticalInclusion P x k) = 0 := by
  obtain ⟨W, e, hw, he⟩ := P.locallyTrivial (P.f x)
  have hx : x ∈ e.source := by
    rw [he.source_eq]
    exact hw
  obtain ⟨r, L, hL, _, _⟩ := Trivialization.localQuotientSplitting P he
  constructor
  · intro k l h
    have h' := congrArg (fun q : QuotientFiber P x => L x hx q) h
    rw [(hL x hx).2.1 k, (hL x hx).2.1 l] at h'
    exact congrArg Prod.snd h'
  · intro k
    have h := (hL x hx).2.1 k
    rw [(hL x hx).1] at h
    exact congrArg Prod.fst h

/-- Average the product horizontal lifts in the quotient bundle. The
weights vanish on a neighborhood of each point outside their chart.
Local finiteness gives one finite sum valid throughout a neighborhood. -/
theorem quotientDbar_nonempty : Nonempty (QuotientDbar P) := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (B × V) X
  letI : SigmaCompactSpace X := inferInstance
  choose W e hw he using fun x : X => P.locallyTrivial (P.f x)
  let U : X → Set X := fun i => (e i).source
  let d : X → MapFamily P := fun i => Trivialization.productLocalDbar P (e i)
  have hu (i : X) : i ∈ U i := by
    change i ∈ (e i).source
    rw [(he i).source_eq]
    exact hw i
  have hloc (i : X) :
      (∀ A C : Patch P, ∀ x ∈ U i, x ∈ A.dom → x ∈ C.dom →
        JointAt 𝓘(ℝ, B × V) (localMatrix A C (d i)) x) ∧
      ∀ x ∈ U i, ∀ a : ↥(antiSpace B),
        baseProjection P x (d i x a) = a.val := by
    obtain ⟨r, L, hL, _, hs⟩ := Trivialization.localQuotientSplitting P (he i)
    exact ⟨fun A C x hx ha hc => (hs A C x hx ha hc).2.2,
      fun x hx a => ((hL x hx).2.2.2 a).2⟩
  have hcov : (Set.univ : Set X) ⊆ ⋃ i, U i :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, B × V) isClosed_univ U (fun i => (e i).open_source) hcov
  let ρ : X → X → ℝ := fun i y => φ i y
  have hρ (i : X) : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, ℝ) ∞ (ρ i) := by
    first
    | exact (φ i).contMDiff
    | exact φ.contMDiff i
  have hf : LocallyFinite (fun i => Function.support (ρ i)) := φ.locallyFinite
  have hone (x : X) : (∑ᶠ i, ρ i x) = 1 := by
    first
    | exact φ.sum_eq_one (Set.mem_univ x)
    | exact φ.toPartitionOfUnity.sum_eq_one (Set.mem_univ x)
  have hzero (i x : X) (hx : x ∉ U i) : ∀ᶠ y in 𝓝 x, ρ i y = 0 := by
    have hm : x ∈ (closure (Function.support (ρ i)))ᶜ :=
      fun h => hx (hφ i h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hm] with y hy
    by_contra hn
    exact hy (subset_closure (show y ∈ Function.support (ρ i) from hn))
  let D : MapFamily P := fun x =>
    ∑ᶠ i : X, algebraMap ℝ ℂ (ρ i x) • d i x
  have hfinite (x : X) :
      ∃ s : Finset X, (∑ i ∈ s, ρ i x) = 1 ∧
        ∀ᶠ y in 𝓝 x, D y = ∑ i ∈ s, algebraMap ℝ ℂ (ρ i y) • d i y := by
    obtain ⟨t, ht, hfin⟩ := hf x
    let s := hfin.toFinset
    have hz : ∀ y ∈ t, ∀ i ∉ s, ρ i y = 0 := by
      intro y hy i hi
      by_contra hn
      have hm : y ∈ Function.support (ρ i) := hn
      apply hi
      apply hfin.mem_toFinset.mpr
      exact ⟨y, by constructor <;> assumption⟩
    refine ⟨s, ?_, ?_⟩
    · rw [← hone x]
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      by_contra hn
      exact hi (hz x (mem_of_mem_nhds ht) i hn)
    · filter_upwards [ht] with y hy
      unfold D
      apply finsum_eq_sum_of_support_subset
      intro i hi
      by_contra hn
      apply hi
      simp only [hz y hy i hn, map_zero, zero_smul]
  refine ⟨⟨D, (splitting_iff P D).mpr ⟨?_, ?_⟩⟩⟩
  · intro A C x ha hc
    apply jointAt_iff.mpr
    intro v
    obtain ⟨s, _, hs⟩ := hfinite x
    let F : X → X → QuotCoords C.m C.n := fun i y =>
      algebraMap ℝ ℂ (ρ i y) • localMatrix A C (d i) y v
    have hF (i : X) : SmoothValueAt 𝓘(ℝ, B × V) (F i) x := by
      by_cases hi : x ∈ U i
      · have h := jointAt_iff.mp ((hloc i).1 A C x hi ha hc) v
        apply ((hρ i x).smul h).congr_of_eventuallyEq
        filter_upwards [] with y
        exact IsScalarTower.algebraMap_smul ℂ (ρ i y) (localMatrix A C (d i) y v)
      · have h : SmoothValueAt 𝓘(ℝ, B × V)
            (fun _ : X => (0 : QuotCoords C.m C.n)) x := contMDiffAt_const
        apply h.congr_of_eventuallyEq
        filter_upwards [hzero i x hi] with y hy
        simp only [F, hy, map_zero, zero_smul]
    have hsum (t : Finset X) : SmoothValueAt 𝓘(ℝ, B × V)
        (fun y => ∑ i ∈ t, F i y) x := by
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact contMDiffAt_const
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hF i).add ih
    apply (hsum s).congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    change decode (C.eMap y) (D y (A.uMap y v)) =
      ∑ i ∈ s, algebraMap ℝ ℂ (ρ i y) •
        decode (C.eMap y) (d i y (A.uMap y v))
    rw [hy, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply, map_smul]
  · intro x u
    obtain ⟨s, h1, hs⟩ := hfinite x
    rw [hs.self_of_nhds, LinearMap.sum_apply, map_sum]
    calc
      _ = ∑ i ∈ s, algebraMap ℝ ℂ (ρ i x) • u.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [LinearMap.smul_apply, map_smul]
        by_cases hi : x ∈ U i
        · rw [(hloc i).2 x hi u]
        · simp only [(hzero i x hi).self_of_nhds, map_zero, zero_smul]
      _ = u.val := by
        rw [← Finset.sum_smul, ← map_sum, h1, map_one, one_smul]

/-- A column of a tensor in the dual source chart and the induced
vertical subbundle chart of the quotient. -/
def tensorColumn (A C : Patch P) (x : X) (v : Column A.n) :
    TensorAt P x →ₗ[ℂ] QuotCoords C.m C.n where
  toFun t := decode (C.eMap x)
    (verticalInclusion P x (contractTensor t (A.uMap x v)))
  map_add' a b := by
    simp only [map_add]
    exact map_add ((decode (C.eMap x)).comp (verticalInclusion P x))
      (contractTensor a (A.uMap x v)) (contractTensor b (A.uMap x v))
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply]
    exact map_smul ((decode (C.eMap x)).comp (verticalInclusion P x))
      c (contractTensor a (A.uMap x v))

/-- On a pure tensor the column is the covector evaluated on the
source vector times the coordinates of the vertical vector. -/
theorem tensorColumn_tmul (A C : Patch P) (x : X) (v : Column A.n)
    (l : ↥(antiSpace B) →ₗ[ℂ] ℂ) (k : ↥(P.T10 x)) :
    tensorColumn P A C x v (TensorProduct.tmul ℂ l k) =
      l (A.uMap x v) • decode (C.eMap x) (verticalInclusion P x k) := by
  change decode (C.eMap x) (verticalInclusion P x
    (contractTensor (TensorProduct.tmul ℂ l k) (A.uMap x v))) = _
  rw [contractTensor_tmul, map_smul, map_smul]

/-- Smooth sections of the dual of the pulled-back antiholomorphic
tangent tensor the relative holomorphic tangent. Smoothness is tested
on every constant input column in the adapted quotient coordinates.
The target is the vertical kernel subbundle. -/
def tensorSections : Submodule ℂ (TensorField P) where
  carrier := {a | ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
    ∀ v : Column A.n, SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => tensorColumn P A C y v (a y)) x}
  zero_mem' := by
    intro A C x _ _ v
    simp only [Pi.zero_apply, map_zero]
    exact contMDiffAt_const
  add_mem' := by
    intro a b ha hb A C x hx hy v
    simp only [Pi.add_apply, map_add]
    exact (ha A C x hx hy v).add (hb A C x hx hy v)
  smul_mem' := by
    intro c a ha A C x hx hy v
    letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
    let T := QuotCoords C.m C.n
    let L : T →ₗ[ℂ] T := c • LinearMap.id
    have hL : JointAt 𝓘(ℝ, B × V) (fun _ : X => L) x := by
      apply jointAt_iff.mpr
      intro q
      exact contMDiffAt_const
    simp only [Pi.smul_apply, map_smul]
    exact joint_apply hL (ha A C x hx hy v)

private def tensorImage : TensorField P →ₗ[ℂ] MapFamily P where
  toFun t x := (verticalInclusion P x).comp (contractTensor (t x))
  map_add' a b := by
    funext x
    apply LinearMap.ext
    intro u
    change verticalInclusion P x (contractTensor (a x + b x) u) =
      verticalInclusion P x (contractTensor (a x) u) +
        verticalInclusion P x (contractTensor (b x) u)
    rw [map_add]
    exact map_add (verticalInclusion P x)
      (contractTensor (a x) u) (contractTensor (b x) u)
  map_smul' c a := by
    funext x
    apply LinearMap.ext
    intro u
    change verticalInclusion P x (contractTensor (c • a x) u) =
      c • verticalInclusion P x (contractTensor (a x) u)
    rw [map_smul]
    exact map_smul (verticalInclusion P x) c (contractTensor (a x) u)

private theorem mem_tensorSections (a : TensorField P) :
    a ∈ tensorSections P ↔ SmoothMorphism P (tensorImage P a) := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  constructor
  · intro h A C x ha hc
    apply jointAt_iff.mpr
    intro v
    exact h A C x ha hc v
  · intro h A C x ha hc v
    exact jointAt_iff.mp (h A C x ha hc) v

/-- The existing smooth tensor construction in arbitrary local frame
pairs gives these same tensor columns in quotient charts. -/
theorem framedTensor_mem (a : ↥(smoothTensors P)) : a.val ∈ tensorSections P := by
  have h0 := (mem_tensorSections P 0).mp (tensorSections P).zero_mem
  rw [map_zero] at h0
  have h := verticalTensorTranslations P 0 h0 a 0
  have he : VerticalTranslation.translate P a 0 = tensorImage P a.val := by
    funext x
    apply LinearMap.ext
    intro u
    exact (h.1 x u).trans (zero_add _)
  apply (mem_tensorSections P a.val).mpr
  rw [← he]
  exact h.2.1

/-- Contraction for a finite-dimensional source. Expansion in a basis
and its dual constructs the inverse, including for an empty basis. -/
private theorem contraction_bijective {A D : Type u}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ A) :
    Function.Bijective (contractTensor :
      TensorProduct ℂ (A →ₗ[ℂ] ℂ) D →ₗ[ℂ] (A →ₗ[ℂ] D)) := by
  classical
  let r (f : A →ₗ[ℂ] D) := ∑ i, TensorProduct.tmul ℂ (b.coord i) (f (b i))
  have radd (f g : A →ₗ[ℂ] D) : r (f + g) = r f + r g := by
    simp only [r, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
  have expand (l : A →ₗ[ℂ] ℂ) : (∑ i, l (b i) • b.coord i) = l := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ i, b.repr x i • l (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        change l (b i) * b.repr x i = b.repr x i * l (b i)
        exact mul_comm _ _
      _ = l x := by
        simpa only [map_sum, map_smul] using congrArg l (b.sum_repr x)
  have hl : Function.LeftInverse r (contractTensor :
      TensorProduct ℂ (A →ₗ[ℂ] ℂ) D →ₗ[ℂ] (A →ₗ[ℂ] D)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [r, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero,
        Finset.sum_const_zero]
    | tmul l k =>
      let L : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] TensorProduct ℂ (A →ₗ[ℂ] ℂ) D :=
        (TensorProduct.mk ℂ (A →ₗ[ℂ] ℂ) D).flip k
      have he : (∑ i, l (b i) • L (b.coord i)) = L l := by
        simpa only [map_sum, map_smul] using congrArg L (expand l)
      unfold r
      refine Eq.trans ?_ he
      apply Finset.sum_congr rfl
      intro i _
      rw [contractTensor_tmul]
      exact map_smul (TensorProduct.mk ℂ (A →ₗ[ℂ] ℂ) D (b.coord i)) (l (b i)) k
    | add a d ha hd =>
      rw [map_add, radd, ha, hd]
  have hr : Function.RightInverse r (contractTensor :
      TensorProduct ℂ (A →ₗ[ℂ] ℂ) D →ₗ[ℂ] (A →ₗ[ℂ] D)) := by
    intro f
    apply LinearMap.ext
    intro x
    unfold r
    rw [map_sum, LinearMap.sum_apply]
    simp only [contractTensor_tmul]
    change (∑ i, b.repr x i • f (b i)) = f x
    simpa only [map_sum, map_smul] using congrArg f (b.sum_repr x)
  exact ⟨hl.injective, hr.surjective⟩

private theorem fiberContraction (x : X) :
    Function.Bijective (contractTensor : TensorAt P x →ₗ[ℂ] HomAt P x) := by
  obtain ⟨_, _, _, _, _, _, hframes⟩ := smoothLinearVerticalContraction P
  obtain ⟨m, n, p, hx, _⟩ := hframes x
  let b : Module.Basis (Fin n) ℂ (↥(antiSpace B)) :=
    (Pi.basisFun ℂ (Fin n)).map (p.baseIso x hx)
  exact contraction_bijective b

section TensorFrameCoordinates

open NzLean.DifferentialGeometry.Bundle214
open FrameAlgebra

private theorem mapColumnSum {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Column n →ₗ[ℂ] M) (c : Column n) :
    L c = ∑ j : Fin n, c j • L (unitColumn j) := by
  have hc : (∑ j : Fin n, c j • unitColumn j) = c := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [unitColumn]
    · intro j _ hj
      simp [unitColumn, hj.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simpa only [map_sum, map_smul] using congrArg L hc.symm

/-- The covectors dual to the actual antiholomorphic input frame. -/
def inputDual (A : Patch P) (x : X) (j : Fin A.n) :
    ↥(antiSpace B) →ₗ[ℂ] ℂ where
  toFun u := decode (A.uMap x) u j
  map_add' a b := congrFun (map_add (decode (A.uMap x)) a b) j
  map_smul' c a := congrFun (map_smul (decode (A.uMap x)) c a) j

theorem inputDual_apply (A : Patch P) {x : X} (ha : x ∈ A.dom)
    (j : Fin A.n) (v : Column A.n) :
    inputDual P A x j (A.uMap x v) = v j :=
  congrFun (decode_apply (A.uBij ha) v) j

/-- The j-th column consists of the vertical frame coefficients of the
tensor evaluated on the j-th input frame vector. -/
def tensorEntries (A C : Patch P) (x : X) (t : TensorAt P x) :
    Fin A.n → Column C.m :=
  fun j => decode (C.kMap x) (contractTensor t (A.uMap x (unitColumn j)))

/-- Form the tensor in the dual input frame and the vertical frame. -/
def tensorSynthesis (A C : Patch P) (x : X) (r : Fin A.n → Column C.m) :
    TensorAt P x :=
  ∑ j : Fin A.n, TensorProduct.tmul ℂ (inputDual P A x j) (C.kMap x (r j))

theorem tensorSynthesis_eq (A C : Patch P) (x : X) (r : Fin A.n → Column C.m) :
    tensorSynthesis P A C x r =
      ∑ j : Fin A.n, ∑ i : Fin C.m, r j i •
        TensorProduct.tmul ℂ (inputDual P A x j) (C.kMap x (unitColumn i)) := by
  unfold tensorSynthesis
  apply Finset.sum_congr rfl
  intro j _
  let L : Column C.m →ₗ[ℂ] TensorAt P x :=
    (TensorProduct.mk ℂ (↥(antiSpace B) →ₗ[ℂ] ℂ) (↥(P.T10 x))
      (inputDual P A x j)).comp (C.kMap x)
  exact mapColumnSum L (r j)

/-- Reconstruction from all scalar tensor coefficients. -/
theorem tensorSynthesis_entries (A C : Patch P) {x : X}
    (ha : x ∈ A.dom) (hc : x ∈ C.dom) (t : TensorAt P x) :
    tensorSynthesis P A C x (tensorEntries P A C x t) = t := by
  apply (fiberContraction P x).1
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (A.uBij ha).2 u
  have evalSum {M N : Type u} [AddCommGroup M] [Module ℂ M]
      [AddCommGroup N] [Module ℂ N] (l : Fin A.n → (M →ₗ[ℂ] ℂ))
      (k : Fin A.n → N) (w : M) :
      contractTensor (∑ j : Fin A.n, TensorProduct.tmul ℂ (l j) (k j)) w =
        ∑ j : Fin A.n, l j w • k j := by
    simp only [map_sum, LinearMap.sum_apply, contractTensor_tmul]
  have hs := evalSum (inputDual P A x)
    (fun j => C.kMap x (tensorEntries P A C x t j)) (A.uMap x v)
  let F : ↥(antiSpace B) →ₗ[ℂ] ↥(P.T10 x) := contractTensor t
  refine hs.trans ?_
  refine Eq.trans ?_ (mapColumnSum (F.comp (A.uMap x)) v).symm
  apply Finset.sum_congr rfl
  intro j _
  rw [inputDual_apply P A ha]
  exact congrArg (fun k : ↥(P.T10 x) => v j • k)
    (apply_decode (C.kBij hc) (F (A.uMap x (unitColumn j))))

/-- The quotient column of a vertical tensor is its ordinary vertical
coefficient column followed by two zero base blocks. -/
theorem tensorColumn_unit (A C : Patch P) {x : X} (hc : x ∈ C.dom)
    (t : TensorAt P x) (j : Fin A.n) :
    tensorColumn P A C x (unitColumn j) t = (tensorEntries P A C x t j, 0) := by
  let k : ↥(P.T10 x) := contractTensor t (A.uMap x (unitColumn j))
  have h := C.inclusion_formula hc (decode (C.kMap x) k)
  rw [apply_decode (C.kBij hc)] at h
  change decode (C.eMap x) (verticalInclusion P x k) = (decode (C.kMap x) k, 0)
  rw [h, decode_apply (C.eBij hc)]

theorem tensorColumn_synthesis (A C : Patch P) {x : X}
    (ha : x ∈ A.dom) (hc : x ∈ C.dom) (r : Fin A.n → Column C.m)
    (v : Column A.n) :
    tensorColumn P A C x v (tensorSynthesis P A C x r) =
      ∑ j : Fin A.n, v j • ((r j, 0) : QuotCoords C.m C.n) := by
  unfold tensorSynthesis
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensorColumn_tmul, inputDual_apply P A ha, C.inclusion_formula hc,
    decode_apply (C.eBij hc)]

/-- The converse reconstruction law proves uniqueness of the scalar
coefficients, including when a frame has rank zero. -/
theorem tensorEntries_synthesis (A C : Patch P) {x : X}
    (ha : x ∈ A.dom) (hc : x ∈ C.dom) (r : Fin A.n → Column C.m) :
    tensorEntries P A C x (tensorSynthesis P A C x r) = r := by
  funext j
  have h : tensorColumn P A C x (unitColumn j) (tensorSynthesis P A C x r) =
      (r j, 0) := by
    rw [tensorColumn_synthesis P A C ha hc, Finset.sum_eq_single j]
    · simp [unitColumn]
    · intro k _ hk
      simp [unitColumn, hk]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [tensorColumn_unit P A C hc] at h
  exact congrArg Prod.fst h

/-- Both coordinate transformations between the entries above and the
tensor coefficient functionals of an arbitrary imported local frame pair. -/
theorem tensorEntries_changeFrame (A C : Patch P) {x : X}
    (ha : x ∈ A.dom) (hc : x ∈ C.dom) {m n : ℕ}
    (p : LocalFramePair P m n) (hx : x ∈ p.domain) (a : TensorField P) :
    (∀ (i : Fin m) (j : Fin n), p.tensorRead i j x a =
      (p.verticalIso x hx).symm
        (∑ k : Fin A.n, inputDual P A x k (p.baseIso x hx (unitColumn j)) •
          C.kMap x (tensorEntries P A C x (a x) k)) i) ∧
    ∀ k : Fin A.n, tensorEntries P A C x (a x) k =
      decode (C.kMap x) (p.verticalIso x hx
        (∑ j : Fin n, (p.baseIso x hx).symm (A.uMap x (unitColumn k)) j •
          ((fun i : Fin m => p.tensorRead i j x a) : Column m))) := by
  let L : Column n →ₗ[ℂ] Column m :=
    (p.verticalIso x hx).symm.toLinearMap.comp
      ((contractTensor (a x)).comp (p.baseIso x hx).toLinearMap)
  have hrow (i : Fin m) (j : Fin n) : L (unitColumn j) i = p.tensorRead i j x a := by
    have h : p.homRead i x (unitColumn j) (contractField P a) =
        p.tensorRead i j x a := by
      rw [contract_in_frame]
      simp [unitColumn, ite_mul]
    refine Eq.trans ?_ h
    simp only [LocalFramePair.homRead, dif_pos hx] <;> rfl
  constructor
  · intro i j
    have e := congrArg
      (fun t : TensorAt P x => contractTensor t (p.baseIso x hx (unitColumn j)))
      (tensorSynthesis_entries P A C ha hc (a x))
    simp only [tensorSynthesis, map_sum, LinearMap.sum_apply, contractTensor_tmul] at e
    exact (hrow i j).symm.trans
      (congrArg (fun k : ↥(P.T10 x) => (p.verticalIso x hx).symm k i) e.symm)
  · intro k
    let w : Column n := (p.baseIso x hx).symm (A.uMap x (unitColumn k))
    have hsum : L w = ∑ j : Fin n,
        w j • ((fun i : Fin m => p.tensorRead i j x a) : Column m) := by
      refine (mapColumnSum L w).trans ?_
      apply Finset.sum_congr rfl
      intro j _
      have e : L (unitColumn j) = (fun i : Fin m => p.tensorRead i j x a) :=
        funext fun i => hrow i j
      rw [e]
    have hw : p.verticalIso x hx (L w) =
        contractTensor (a x) (A.uMap x (unitColumn k)) := by
      change p.verticalIso x hx ((p.verticalIso x hx).symm
        (contractTensor (a x) (p.baseIso x hx w))) = _
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (contractTensor (a x))
        ((p.baseIso x hx).apply_symm_apply (A.uMap x (unitColumn k)))
    exact congrArg (decode (C.kMap x))
      (hw.symm.trans (congrArg (p.verticalIso x hx) hsum))

/-- The quotient-column regularity test is equivalent in both directions
to scalar smoothness of all coefficients in the covering tensor frames. -/
theorem tensorSections_iff_smoothEntries (a : TensorField P) :
    a ∈ tensorSections P ↔
      ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
        ∀ (j : Fin A.n) (i : Fin C.m), SmoothValueAt 𝓘(ℝ, B × V)
          (fun y => tensorEntries P A C y (a y) j i) x := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  constructor
  · intro h A C x ha hc j i
    have hj : SmoothValueAt 𝓘(ℝ, B × V)
        (fun y => ((tensorEntries P A C y (a y) j, 0) : QuotCoords C.m C.n)) x := by
      apply (h A C x ha hc (unitColumn j)).congr_of_eventuallyEq
      filter_upwards [C.openDom.mem_nhds hc] with y hy
      exact (tensorColumn_unit P A C hy (a y) j).symm
    exact smoothColumn_iff.mp (smoothPair_iff.mp hj).1 i
  · intro h A C x ha hc v
    let F : Fin A.n → X → QuotCoords C.m C.n := fun j y =>
      v j • ((tensorEntries P A C y (a y) j, 0) : QuotCoords C.m C.n)
    have hF (j : Fin A.n) : SmoothValueAt 𝓘(ℝ, B × V) (F j) x := by
      have hcol : SmoothValueAt 𝓘(ℝ, B × V)
          (fun y => tensorEntries P A C y (a y) j) x :=
        smoothColumn_iff.mpr (h A C x ha hc j)
      have hp : SmoothValueAt 𝓘(ℝ, B × V)
          (fun y => ((tensorEntries P A C y (a y) j, 0) : QuotCoords C.m C.n)) x :=
        smoothPair_iff.mpr ⟨hcol, contMDiffAt_const⟩
      let T := QuotCoords C.m C.n
      let L : T →ₗ[ℂ] T := v j • LinearMap.id
      have hL : JointAt 𝓘(ℝ, B × V) (fun _ : X => L) x := by
        apply jointAt_iff.mpr
        intro q
        exact contMDiffAt_const
      exact joint_apply hL hp
    have hsum (s : Finset (Fin A.n)) : SmoothValueAt 𝓘(ℝ, B × V)
        (fun y => ∑ j ∈ s, F j y) x := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact contMDiffAt_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hF j).add ih
    apply (hsum Finset.univ).congr_of_eventuallyEq
    filter_upwards [A.openDom.mem_nhds ha, C.openDom.mem_nhds hc] with y hA hC
    exact (congrArg (tensorColumn P A C y v)
      (tensorSynthesis_entries P A C hA hC (a y)).symm).trans
        (tensorColumn_synthesis P A C hA hC (tensorEntries P A C y (a y)) v)

/-- An independent description by smooth scalar functions multiplying
the ordinary pure tensors of the two local bases. -/
theorem tensorSections_iff_expansion (a : TensorField P) :
    a ∈ tensorSections P ↔
      ∀ A C : Patch P, ∃ r : X → Fin A.n → Column C.m,
        (∀ x ∈ A.dom, x ∈ C.dom → ∀ (j : Fin A.n) (i : Fin C.m),
          SmoothValueAt 𝓘(ℝ, B × V) (fun y => r y j i) x) ∧
        ∀ x ∈ A.dom, x ∈ C.dom →
          a x = ∑ j : Fin A.n, ∑ i : Fin C.m, r x j i •
            TensorProduct.tmul ℂ (inputDual P A x j) (C.kMap x (unitColumn i)) := by
  rw [tensorSections_iff_smoothEntries P a]
  constructor
  · intro h A C
    refine ⟨fun y => tensorEntries P A C y (a y), h A C, ?_⟩
    intro x ha hc
    exact (tensorSynthesis_entries P A C ha hc (a x)).symm.trans
      (tensorSynthesis_eq P A C x (tensorEntries P A C x (a x)))
  · intro h A C x ha hc j i
    obtain ⟨r, hr, ht⟩ := h A C
    apply (hr x ha hc j i).congr_of_eventuallyEq
    filter_upwards [A.openDom.mem_nhds ha, C.openDom.mem_nhds hc] with y hA hC
    have he : a y = tensorSynthesis P A C y (r y) :=
      (ht y hA hC).trans (tensorSynthesis_eq P A C y (r y)).symm
    rw [he, tensorEntries_synthesis P A C hA hC]

end TensorFrameCoordinates

private theorem tensorImage_injective : Function.Injective (tensorImage P) := by
  intro a b h
  funext x
  apply (fiberContraction P x).1
  apply LinearMap.ext
  intro u
  apply (verticalData P x).1
  exact congrArg (fun F : MapFamily P => F x u) h

private theorem verticalFactor (F : MapFamily P) (hF : SmoothMorphism P F)
    (hz : ∀ x : X, (baseProjection P x).comp (F x) = 0) :
    ∃ K : ToVertical P Set.univ, SmoothToVertical P Set.univ K ∧
      ∀ x : X, F x = (verticalInclusion P x).comp (K ⟨x, Set.mem_univ x⟩) := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let H : ToQuotient P Set.univ := fun x => F x.val
  have hH : SmoothToQuotient P Set.univ H := by
    intro A C x _ ha hc
    apply jointAt_iff.mpr
    intro v
    apply (jointAt_iff.mp (hF A C x ha hc) v).congr_of_eventuallyEq
    filter_upwards [] with y
    change decode (C.eMap y) (extendQuotient P Set.univ H y (A.uMap y v)) =
      decode (C.eMap y) (F y (A.uMap y v))
    simp only [extendQuotient, dif_pos (Set.mem_univ y), H]
  obtain ⟨K, hK, _⟩ :=
    (smoothVerticalFactorization P Set.univ isOpen_univ H hH).mp (fun x => hz x.val)
  exact ⟨K, hK.1, fun x => hK.2 ⟨x, Set.mem_univ x⟩⟩

/-- The tensor columns also give a smooth map in the intrinsic vertical
coordinates. This uses the smooth inverse on the vertical kernel. -/
theorem tensorSection_vertical (a : ↥(tensorSections P)) :
    SmoothToVertical P Set.univ (fun x => contractTensor (a.val x.val)) := by
  have hz : ∀ x : X, (baseProjection P x).comp (tensorImage P a.val x) = 0 := by
    intro x
    apply LinearMap.ext
    intro u
    exact (verticalData P x).2 (contractTensor (a.val x) u)
  obtain ⟨K, hK, he⟩ := verticalFactor P (tensorImage P a.val)
    ((mem_tensorSections P a.val).mp a.property) hz
  let K' : ToVertical P Set.univ := fun x => contractTensor (a.val x.val)
  have hk : K' = K := by
    funext x
    apply LinearMap.ext
    intro u
    apply (verticalData P x.val).1
    exact LinearMap.congr_fun (he x.val) u
  exact Eq.mpr (congrArg (SmoothToVertical P Set.univ) hk) hK

private theorem smoothDifference (D E : MapFamily P)
    (hd : SmoothMorphism P D) (he : SmoothMorphism P E) :
    SmoothMorphism P (D - E) := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  intro A C x ha hc
  apply jointAt_iff.mpr
  intro v
  have hp : SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => (localMatrix A C D y v, localMatrix A C E y v)) x :=
    smoothPair_iff.mpr ⟨jointAt_iff.mp (hd A C x ha hc) v,
      jointAt_iff.mp (he A C x ha hc) v⟩
  let T := QuotCoords C.m C.n
  let L : (T × T) →ₗ[ℂ] T := LinearMap.fst ℂ T T - LinearMap.snd ℂ T T
  have hl : JointAt 𝓘(ℝ, B × V) (fun _ : X => L) x := by
    apply jointAt_iff.mpr
    intro q
    exact contMDiffAt_const
  apply (joint_apply hl hp).congr_of_eventuallyEq
  filter_upwards [] with y
  exact map_sub (decode (C.eMap y)) (D y (A.uMap y v)) (E y (A.uMap y v))

/-- Addition of a vertical-valued conjugate covector to a splitting. -/
def tensorTranslate (a : ↥(tensorSections P)) (D : QuotientDbar P) :
    QuotientDbar P := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  refine ⟨D.val + tensorImage P a.val, (splitting_iff P _).mpr ⟨?_, ?_⟩⟩
  · intro A C x ha hc
    apply jointAt_iff.mpr
    intro v
    have hd := jointAt_iff.mp (D.property.1 A C x ha hc) v
    have ht := a.property A C x ha hc v
    apply (hd.add ht).congr_of_eventuallyEq
    filter_upwards [] with y
    exact map_add (decode (C.eMap y)) (D.val y (A.uMap y v))
      (verticalInclusion P y (contractTensor (a.val y) (A.uMap y v)))
  · intro x u
    change baseProjection P x (D.val x u +
      verticalInclusion P x (contractTensor (a.val x) u)) = u.val
    rw [map_add, ((splitting_iff P D.val).mp D.property).2 x u,
      (verticalData P x).2, add_zero]

/-- The unique displacement from D to E is obtained by factoring E − D
and applying inverse contraction on each fiber. -/
theorem uniqueTensorTranslation (D E : QuotientDbar P) :
    ∃! a : ↥(tensorSections P), tensorTranslate P a D = E := by
  classical
  have hs := smoothDifference P E.val D.val E.property.1 D.property.1
  have hz : ∀ x : X, (baseProjection P x).comp ((E.val - D.val) x) = 0 := by
    intro x
    apply LinearMap.ext
    intro u
    change baseProjection P x (E.val x u - D.val x u) = 0
    rw [map_sub, ((splitting_iff P E.val).mp E.property).2 x u,
      ((splitting_iff P D.val).mp D.property).2 x u, sub_self]
  obtain ⟨K, _, hK⟩ := verticalFactor P (E.val - D.val) hs hz
  choose t ht using fun x : X =>
    (fiberContraction P x).2 (K ⟨x, Set.mem_univ x⟩)
  have he : tensorImage P t = E.val - D.val := by
    funext x
    change (verticalInclusion P x).comp (contractTensor (t x)) = (E.val - D.val) x
    rw [ht x]
    exact (hK x).symm
  have hm : t ∈ tensorSections P := by
    apply (mem_tensorSections P t).mpr
    rw [he]
    exact hs
  refine ⟨⟨t, hm⟩, ?_, ?_⟩
  · apply Subtype.ext
    change D.val + tensorImage P t = E.val
    rw [he, add_comm, sub_add_cancel]
  · intro b hb
    apply Subtype.ext
    apply tensorImage_injective P
    change tensorImage P b.val = tensorImage P t
    rw [he, eq_sub_iff_add_eq, add_comm]
    exact congrArg (fun F : QuotientDbar P => F.val) hb

/-- Lemma 2.4. The smooth dbar-operators form a nonempty affine space
over the complex vector space of smooth vertical-valued conjugate
covectors. The torsor action is the geometric addition in the quotient
and agrees with the previously constructed tensor translations. -/
theorem dolbeaultAffineSpace :
    ∃ τ : AddTorsor (↥(tensorSections P)) (QuotientDbar P),
      (∀ (a : ↥(tensorSections P)) (D : QuotientDbar P) (x : X)
          (u : ↥(antiSpace B)),
        (τ.vadd a D).val x u =
          D.val x u + verticalInclusion P x (contractTensor (a.val x) u)) ∧
      (∀ a : TensorField P, a ∈ tensorSections P ↔
        ∀ A C : Patch P, ∀ x ∈ A.dom, x ∈ C.dom →
          ∀ (j : Fin A.n) (i : Fin C.m), SmoothValueAt 𝓘(ℝ, B × V)
            (fun y => tensorEntries P A C y (a y) j i) x) ∧
      (∀ a : ↥(tensorSections P),
        SmoothToVertical P Set.univ (fun x => contractTensor (a.val x.val))) ∧
      ∀ (a : ↥(smoothTensors P)) (D : QuotientDbar P),
        (τ.vadd (⟨a.val, framedTensor_mem P a⟩ : ↥(tensorSections P)) D).val =
          VerticalTranslation.translate P a D.val := by
  classical
  have hzero (D : QuotientDbar P) : tensorTranslate P 0 D = D := by
    apply Subtype.ext
    change D.val + tensorImage P 0 = D.val
    rw [map_zero, add_zero]
  have hadd (a b : ↥(tensorSections P)) (D : QuotientDbar P) :
      tensorTranslate P (a + b) D = tensorTranslate P a (tensorTranslate P b D) := by
    apply Subtype.ext
    change D.val + tensorImage P (a.val + b.val) =
      (D.val + tensorImage P b.val) + tensorImage P a.val
    rw [map_add, add_assoc, add_comm (tensorImage P b.val) (tensorImage P a.val)]
  let diff : QuotientDbar P → QuotientDbar P → ↥(tensorSections P) :=
    fun E D => Classical.choose (uniqueTensorTranslation P D E).exists
  have hdiff (E D : QuotientDbar P) : tensorTranslate P (diff E D) D = E :=
    Classical.choose_spec (uniqueTensorTranslation P D E).exists
  let T : AddTorsor (↥(tensorSections P)) (QuotientDbar P) :=
    { vadd := tensorTranslate P
      zero_vadd := hzero
      add_vadd := hadd
      vsub := diff
      nonempty := quotientDbar_nonempty P
      vsub_vadd' := hdiff
      vadd_vsub' := fun a D =>
        (uniqueTensorTranslation P D (tensorTranslate P a D)).unique
          (hdiff (tensorTranslate P a D) D) rfl }
  refine ⟨T, ?_, tensorSections_iff_smoothEntries P, tensorSection_vertical P, ?_⟩
  · intro a D x u
    rfl
  · intro a D
    funext x
    apply LinearMap.ext
    intro u
    exact ((verticalTensorTranslations P D.val D.property.1 a 0).1 x u).symm

end ComplexFiberBundle.Geometry.DolbeaultOperators

end
