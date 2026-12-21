import NonlinearBKNMorphism.Geometry.Correspondence.Morphism

/-!
# The two pullbacks in the degree of a morphism

Use the ambient product to evaluate the two-form on the graph. The real
derivative is computed by the product rule. We build the lift pair by
subtracting the vertical components of the differential and impose
orthogonality to the vertical pair. Thus neither the pullback equality
nor the integral identity is part of the compatibility data.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open MeasureTheory

namespace NonlinearBKNMorphism.Graphs.GraphChart

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

abbrev Ambient (F : SmoothMorphism P Q) (x : X) :=
  RealT B V x × RealT B W (F.map x)

def graphVector (F : SmoothMorphism P Q) (x : X) (a : RealT B V x) : Ambient F x :=
  mfderiv 𝓘(ℝ, B × V) ((𝓘(ℝ, B × V)).prod 𝓘(ℝ, B × W))
    (fun y => (F.graphMap y).val) x a

def verticalInclusion (x : X) : E x →ₗ[ℝ] Ambient F x :=
  (((verticalSpace B V P.f x).subtype).prodMap
    (verticalSpace B W Q.f (F.map x)).subtype).comp (C.identify x).symm.toLinearMap

variable (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)

/-- The sum of forms pulled back by the two product projections. -/
def ambientForm (F : SmoothMorphism P Q) (x : X) :
    Ambient F x →ₗ[ℝ] Ambient F x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => A x a.1 b.1 + D (F.map x) a.2 b.2)
    (by intros; simp; abel) (by intros; simp [mul_add])
    (by intros; simp; abel) (by intros; simp [mul_add])

def liftFirst (x : X) (i : Fin n) : Ambient F x :=
  let c := C.coeff K θ η H G x i
  graphVector F x (C.frame x i) - C.verticalInclusion x (c.p + c.q)

def liftSecond (x : X) (i : Fin n) : Ambient F x :=
  let c := C.coeff K θ η H G x i
  graphVector F x (I.J x (C.frame x i)) - C.verticalInclusion x (Complex.I • (c.p - c.q))

/-- The two factors restrict to the given fiber metrics. Orthogonality
means that p and q have been computed using the symplectic splitting. -/
structure ProductForms (metric : GraphMetric P Q I) : Prop where
  unitary : C.IsUnitaryFor metric
  first_alt : ∀ x, (A x).IsAlt
  second_alt : ∀ z, (D z).IsAlt
  first_res : ∀ x (a b : verticalSpace B V P.f x),
    A x a.val b.val = ((metric.first x).form a b).im
  second_res : ∀ z (a b : verticalSpace B W Q.f z),
    D z a.val b.val = ((metric.second z).form a b).im
  first_orth : ∀ x i v, ambientForm A D F x (C.liftFirst K θ η H G x i)
    (C.verticalInclusion x v) = 0
  second_orth : ∀ x i v, ambientForm A D F x (C.liftSecond K θ η H G x i)
    (C.verticalInclusion x v) = 0

variable {metric : GraphMetric P Q I} (h : C.ProductForms K θ η H G A D metric)

def productPair (x : X) (i : Fin n) : LiftPair (E x) (Ambient F x) where
  V := C.liftFirst K θ η H G x i
  W := C.liftSecond K θ η H G x i
  ι := C.verticalInclusion x
  «ω» := ambientForm A D F x
  alt := by
    intro a
    change A x a.1 a.1 + D (F.map x) a.2 a.2 = 0
    rw [h.first_alt x a.1, h.second_alt (F.map x) a.2, add_zero]
  res := by
    intro a b
    let y := (C.identify x).symm a
    let z := (C.identify x).symm b
    change A x y.1.val z.1.val + D (F.map x) y.2.val z.2.val = _
    rw [h.first_res, h.second_res, ← Complex.add_im, ← h.unitary.isometric]
    simp [y,z]
  left := h.first_orth x i
  right := h.second_orth x i

theorem productPair_pull (x : X) (i : Fin n) :
    (C.productPair K θ η H G A D h x i).pull
      (C.coeff K θ η H G x i).p (C.coeff K θ η H G x i).q =
      A x (C.frame x i) (I.J x (C.frame x i)) +
      D (F.map x) (F.d x (C.frame x i)) (F.d x (I.J x (C.frame x i))) := by
  simp only [LiftPair.pull, productPair, liftFirst, liftSecond, sub_add_cancel]
  have eg (v : RealT B V x) : graphVector F x v = (v, F.d x v) := F.d_graph x v
  rw [eg, eg]
  rfl

variable (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)

/-- Pullback of the sum of the two base corrections. -/
def basicSum (x : X) (i : Fin n) : ℝ :=
  let df := bundleD (B := B) (V := V) P.f x
  (ζ₁ (P.f x) + ζ₂ (P.f x)) (df (C.frame x i)) (df (I.J x (C.frame x i)))

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

def firstTrace (x : X) : ℝ :=
  ∑ i, A x (C.frame x i) (I.J x (C.frame x i))

def secondTrace (x : X) : ℝ :=
  ∑ i, D (F.map x) (F.d x (C.frame x i)) (F.d x (I.J x (C.frame x i)))

def tangentialTrace (x : X) : ℝ :=
  ∑ i, (C.coeff K θ η H G x i).correction (C.tangent x)

def basicTrace (x : X) : ℝ := ∑ i, C.basicSum ζ₁ ζ₂ x i

theorem product_density (x : X) :
    Frame.density (C.coeff K θ η H G) C.tangent (C.productPair K θ η H G A D h)
      (C.basicSum ζ₁ ζ₂) x =
    C.firstTrace A x + C.secondTrace D x - C.basicTrace ζ₁ ζ₂ x +
      C.tangentialTrace K θ η H G x := by
  simp only [Frame.density, productPair_pull, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    firstTrace, secondTrace, basicTrace, tangentialTrace]

variable [MeasurableSpace X] (μ : Measure X)

/-- Definition 6.9 written as the sum of two ambient integrals, the
basic correction and the tangential terms of Definition 5.22. -/
def pullbackDegree : ℝ :=
  (∫ x, C.firstTrace A x / n ∂μ) + (∫ x, C.secondTrace D x / n ∂μ) -
    (∫ x, C.basicTrace ζ₁ ζ₂ x / n ∂μ) + (∫ x, C.tangentialTrace K θ η H G x / n ∂μ)

variable (ha : Integrable (C.firstTrace A) μ) (hd : Integrable (C.secondTrace D) μ)
  (hz : Integrable (C.basicTrace ζ₁ ζ₂) μ) (ht : Integrable (C.tangentialTrace K θ η H G) μ)

include ha hd hz ht in
theorem degree_eq_pullbackDegree :
    C.degree K θ η H G (C.productPair K θ η H G A D h) (C.basicSum ζ₁ ζ₂) μ =
    C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ := by
  unfold degree Frame.combinedDegree pullbackDegree
  simp only [product_density, add_div, sub_div]
  have hu : Integrable (fun x => C.firstTrace A x / n + C.secondTrace D x / n) μ :=
    (ha.div_const (n : ℝ)).add (hd.div_const (n : ℝ))
  have hv : Integrable (fun x => C.firstTrace A x / n + C.secondTrace D x / n -
      C.basicTrace ζ₁ ζ₂ x / n) μ := hu.sub (hz.div_const (n : ℝ))
  rw [integral_add hv (ht.div_const (n : ℝ)), integral_sub hu (hz.div_const (n : ℝ)),
    integral_add (ha.div_const (n : ℝ)) (hd.div_const (n : ℝ))]

open Coupling
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {L : X → Type*}
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (d : (x : X) → Fin n → Direction (E x) (L x))

include ha hd hz ht in
/-- Theorem 6.10(i) with all four integrals made explicit. -/
theorem morphism_degree_pullback (hf : F.FiberwiseHolomorphic) (hn : 0 < n)
    (hc : Frame.Compatible (C.coeff K θ η H G) d)
    (hm : Frame.Minimal d (C.productPair K θ η H G A D h) (C.basicSum ζ₁ ζ₂))
    (flat : ∀ x i, (d x i).curvature = 0)
    (hp : Continuous (Frame.prime (C.operators K θ η H G)))
    (hq : Continuous (Frame.doublePrime (C.operators K θ η H G))) :
    ((∫ x, Frame.prime (C.operators K θ η H G) x ∂μ) -
      (∫ x, Frame.doublePrime (C.operators K θ η H G) x ∂μ) =
      n * C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ) ∧
    (F.IsFlat H G → C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ = 0) ∧
    (F.IsHiggs I K θ η → 0 ≤ C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ = 0)) := by
  have he := (C.morphism_degree K θ η H G d _ _ μ metric h.unitary hf hn hc hm flat hp hq).2
  rw [degree_eq_pullbackDegree _ _ _ _ _ _ _ _ _ _ _ _ ha hd hz ht] at he
  exact he

end
end NonlinearBKNMorphism.Graphs.GraphChart
