import NonlinearBKNMorphism.Geometry.ComplexBundles.LocalQuotientSplitting

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open QuotientCoordinates

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, Definition 2.3 and Lemma 2.4,
   eq:quot_exact_seq near line 434. We prove the smooth kernel
   factorization needed for the difference of two dbar operators. -/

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

namespace VerticalFactorization

/-- Complex-linear maps from the conjugate base tangent to the quotient
on the restricted bundle over U. -/
abbrev ToQuotient (U : Set X) :=
  (x : U) → antiSpace B →ₗ[ℂ] QuotientFiber P x.val

/-- Complex-linear maps from the conjugate base tangent to T_{X/S}
on the restricted bundle over U. -/
abbrev ToVertical (U : Set X) :=
  (x : U) → antiSpace B →ₗ[ℂ] P.T10 x.val

/-- Extension used to evaluate the ambient coordinate formulas. -/
def extendQuotient (U : Set X) (H : ToQuotient P U) : MapFamily P := by
  classical
  exact fun y => if hy : y ∈ U then H ⟨y, hy⟩ else 0

/-- Extension used to evaluate the ambient vertical coordinates. -/
def extendVertical (U : Set X) (K : ToVertical P U) :
    (y : X) → antiSpace B →ₗ[ℂ] P.T10 y := by
  classical
  exact fun y => if hy : y ∈ U then K ⟨y, hy⟩ else 0

/-- The quotient morphism coordinate criterion restricted to U.
At points of an open U the extension agrees locally with the given map. -/
def SmoothToQuotient (U : Set X) (H : ToQuotient P U) : Prop :=
  ∀ A C : QuotientCoordinates.Patch P, ∀ x ∈ U, x ∈ A.dom → x ∈ C.dom →
    JointAt 𝓘(ℝ, B × V) (localMatrix A C (extendQuotient P U H)) x

/-- Joint smoothness in the conjugate base frame and the vertical frame,
with independently chosen source and target patches. -/
def SmoothToVertical (U : Set X) (K : ToVertical P U) : Prop :=
  ∀ A C : QuotientCoordinates.Patch P, ∀ x ∈ U, x ∈ A.dom → x ∈ C.dom →
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.kMap y)).comp
      ((extendVertical P U K y).comp (A.uMap y))) x

end VerticalFactorization

open VerticalFactorization

/-- The second component of the local product decomposition is a smooth
left inverse of the vertical inclusion. On the kernel it reconstructs
the original quotient vector. -/
private theorem localKernelCoordinates (x : X) :
    ∃ (W : Set X) (r : (y : X) → QuotientFiber P y →ₗ[ℂ] P.T10 y),
      IsOpen W ∧ x ∈ W ∧
      (∀ y ∈ W, ∀ k : P.T10 y,
        baseProjection P y (verticalInclusion P y k) = 0 ∧
        r y (verticalInclusion P y k) = k) ∧
      (∀ y ∈ W, ∀ a : QuotientFiber P y, baseProjection P y a = 0 →
        a = verticalInclusion P y (r y a)) ∧
      (∀ C : QuotientCoordinates.Patch P, ∀ y ∈ W, y ∈ C.dom →
        JointAt 𝓘(ℝ, B × V) (fun t => (decode (C.kMap t)).comp
          ((r t).comp (C.eMap t))) y) := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨D, e, hd, he⟩ := P.locallyTrivial (P.f x)
  have hx : x ∈ e.source := by
    rw [he.source_eq]
    exact hd
  obtain ⟨r, L, hL, _, hs⟩ := Trivialization.localQuotientSplitting P he
  refine ⟨e.source, r, e.open_source, hx, ?_, ?_, ?_⟩
  · intro y hy k
    have hk := (hL y hy).2.1 k
    rw [(hL y hy).1 (verticalInclusion P y k)] at hk
    exact ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  · intro y hy a ha
    apply (L y hy).injective
    rw [(hL y hy).1 a, (hL y hy).2.1 (r y a), ha]
  · intro C y hy hc
    apply jointAt_iff.mpr
    intro v
    have hp := jointAt_iff.mp (hs C C y hy hc hc).1 v
    exact (smoothPair_iff.mp hp).2

/-- Every fiberwise factor of a smooth quotient morphism is smooth.
Locally it agrees with the composite with the smooth second component. -/
private theorem smoothOfVerticalFactorization (U : Set X) (hU : IsOpen U)
    (H : ToQuotient P U) (hH : SmoothToQuotient P U H)
    (K : ToVertical P U)
    (hfac : ∀ x : U, H x = (verticalInclusion P x.val).comp (K x)) :
    SmoothToVertical P U K := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  intro A C x hx ha hc
  obtain ⟨W, r, hW, hxW, hi, _, hs⟩ := localKernelCoordinates P x
  apply jointAt_iff.mpr
  intro v
  have hcol := jointAt_iff.mp (hH A C x hx ha hc) v
  have hcomp := joint_apply (hs C x hxW hc) hcol
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx, hW.mem_nhds hxW,
    C.openDom.mem_nhds hc] with y hy hyW hyC
  change decode (C.kMap y) (extendVertical P U K y (A.uMap y v)) =
    decode (C.kMap y) (r y (C.eMap y (decode (C.eMap y)
      (extendQuotient P U H y (A.uMap y v)))))
  rw [apply_decode (C.eBij hyC)]
  simp only [extendVertical, extendQuotient, dif_pos hy]
  rw [hfac ⟨y, hy⟩]
  have hk := (hi y hyW (K ⟨y, hy⟩ (A.uMap y v))).2
  exact congrArg (decode (C.kMap y)) hk.symm

/-- Unique smooth factorization through the vertical kernel on every
open subset of X. Both morphism equalities are equalities of complex
linear maps on each fiber of the restricted bundles. -/
theorem smoothVerticalFactorization (U : Set X) (hU : IsOpen U)
    (H : ToQuotient P U) (hH : SmoothToQuotient P U H) :
    (∀ x : U, (baseProjection P x.val).comp (H x) = 0) ↔
      ∃! A : ToVertical P U, SmoothToVertical P U A ∧
        ∀ x : U, H x = (verticalInclusion P x.val).comp (A x) := by
  classical
  constructor
  · intro hz
    have ex (x : U) : ∃ a : antiSpace B →ₗ[ℂ] P.T10 x.val,
        H x = (verticalInclusion P x.val).comp a := by
      obtain ⟨W, r, _, hx, _, hr, _⟩ := localKernelCoordinates P x.val
      refine ⟨(r x.val).comp (H x), ?_⟩
      apply LinearMap.ext
      intro u
      have hu : baseProjection P x.val (H x u) = 0 :=
        congrArg (fun T : antiSpace B →ₗ[ℂ] CVec B => T u) (hz x)
      exact hr x.val hx (H x u) hu
    -- Fiberwise choice glues the local factors. The local left inverse
    -- forces each choice to agree with every local representative.
    let A : ToVertical P U := fun x => Classical.choose (ex x)
    have hA : ∀ x : U, H x = (verticalInclusion P x.val).comp (A x) :=
      fun x => Classical.choose_spec (ex x)
    refine ⟨A, ⟨smoothOfVerticalFactorization P U hU H hH A hA, hA⟩, ?_⟩
    intro D hD
    funext x
    apply LinearMap.ext
    intro u
    obtain ⟨W, r, _, hx, hi, _, _⟩ := localKernelCoordinates P x.val
    have heq : verticalInclusion P x.val (D x u) =
        verticalInclusion P x.val (A x u) :=
      congrArg (fun T : antiSpace B →ₗ[ℂ] QuotientFiber P x.val => T u)
        ((hD.2 x).symm.trans (hA x))
    have hu := congrArg (r x.val) heq
    rw [(hi x.val hx (D x u)).2, (hi x.val hx (A x u)).2] at hu
    exact hu
  · rintro ⟨A, ⟨_, hA⟩, _⟩ x
    obtain ⟨W, r, _, hx, hi, _, _⟩ := localKernelCoordinates P x.val
    rw [hA x]
    apply LinearMap.ext
    intro u
    exact (hi x.val hx (A x u)).1

end ComplexFiberBundle.Geometry.ComplexBundles
end