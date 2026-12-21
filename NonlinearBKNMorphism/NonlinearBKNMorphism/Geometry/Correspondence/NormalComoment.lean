import NonlinearBKNMorphism.Geometry.Correspondence.NormalLifts
import NonlinearBKNMorphism.Geometry.Correspondence.GraphDifferential

/-!
# The two Hamiltonian differentials on the graph

All tests below are on the individual bundles and use their unshifted
connections. In particular the vertical tests are made on arbitrary
vertical vectors, before projecting to the graph normal space.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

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

open MeasureTheory Coupling Transgression

namespace SmoothMorphism

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)


/-- Germ of a Hamiltonian function at a point of one bundle.
The last two fields are the horizontal parallelism and vertical
Hamiltonian equations. -/
structure HamiltonianJet {R : Type*} [LieRing R] [LieAlgebra ℂ R] [Module ℝ R]
    (A : Horizontal P) (x : X) (r : B)
    (m : Hermitian _ (P.J x)) (u : Hermitian.Model m (firstDim P x))
    (D : Direction (EuclideanSpace ℂ (Fin (firstDim P x))) R)
    (z : R) (der : ℝ) (h : X → ℝ) : Prop where
  value : h x = D.μ z
  diff : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ) h x
  parallel : mvfderiv 𝓘(ℝ,B × V) h x (A.lift x r) = der
  vertical : ∀ v : verticalSpace B V P.f x,
    mvfderiv 𝓘(ℝ,B × V) h x v.val = symp (u.toEuclidean v) (D.ev z)

/-- Parallel transport formula in a chart used to define the bracket. -/
abbrev HamiltonianGerm {R : Type*} [LieRing R] [LieAlgebra ℂ R] [Module ℝ R]
    (A : Horizontal P) (x : X) (r : B)
    (m : Hermitian _ (P.J x)) (u : Hermitian.Model m (firstDim P x))
    (D : Direction (EuclideanSpace ℂ (Fin (firstDim P x))) R)
    (a z : R) (h : X → ℝ) : Prop :=
  HamiltonianJet A x r m u D z (D.μ ⁅a,z⁆) h

local notation "C" => F.unitaryChart metric hf

/-- The factors of the lifted differential are evaluated separately.
The two vertical summands form a single pairing in the orthogonal sum. -/
theorem split_normal_differential (x : X) (r s : B)
    {h : X → ℝ} {k : Z → ℝ} {z : L x} {z' : M (F.map x)} {m n : ℝ}
    (hh : HamiltonianJet (H.unshift I θ) x s (metric.first x) (firstModel metric x)
      (d.dir x r) z m h)
    (hk : HamiltonianJet (G.unshift K η) (F.map x) s (metric.second (F.map x))
      (secondModel metric (F.map x)) (e.dir (F.map x) r) z' n k) :
    let D := Products.product (d.dir x r) (e.dir (F.map x) r)
    let u := (C).normalLift K θ η H G x s
    mvfderiv 𝓘(ℝ,B × V) h x u +
      mvfderiv 𝓘(ℝ,B × W) k (F.map x) (F.d x u) =
      m + n + symp ((C).normalPair K θ η H G x s) (D.ev (z,z')) := by
  let w := (C).normalPair K θ η H G x s
  let v := ((C).identify x).symm w
  let l := (mvfderiv 𝓘(ℝ,B × V) h x).toLinearMap.coprod
    (mvfderiv 𝓘(ℝ,B × W) k (F.map x)).toLinearMap
  let D := Products.product (d.dir x r) (e.dir (F.map x) r)
  have hpart : l ((C).verticalInclusion x w) = symp w (D.ev (z,z')) := by
    change mvfderiv 𝓘(ℝ,B × V) h x v.1.val + mvfderiv 𝓘(ℝ,B × W) k (F.map x) v.2.val = _
    rw [hh.vertical, hk.vertical]
    change _ = (inner ℂ w (WithLp.toLp 2 ((d.dir x r).ev z, (e.dir (F.map x) r).ev z'))).im
    conv_rhs => rw [← show (C).identify x v = w from ((C).identify x).apply_symm_apply w]
    rw [WithLp.prod_inner_apply, Complex.add_im]
    rfl
  let u := (C).normalLift K θ η H G x s
  change l (u, F.d x u) = _
  rw [(C).graph_normal_lift K θ η H G x s, map_add, hpart]
  exact congrArg (· + symp w (D.ev (z,z'))) (congrArg₂ (· + ·) hh.parallel hk.parallel)

variable {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)

def baseDirection (x : X) (j : Fin a) : Direction (F.HilbertPair x) (L x × M (F.map x)) :=
  Products.product (d.dir x (b (P.f x) j)) (e.dir (F.map x) (b (P.f x) j))

theorem base_fields (x : X) (j : Fin a) :
    let D := F.baseDirection d e b x j
    let c := (C).onBase K θ η H G b x j
    c.t = ((C).tangent x)ᗮ.starProjection (D.ev D.theta) ∧
      c.b = ((C).tangent x)ᗮ.starProjection (D.ev D.thetaBar) := by
  let r := b (P.f x) j
  dsimp only [GraphChart.onBase, Components.normal, Components.proj]
  constructor
  · apply congrArg (((C).tangent x)ᗮ.starProjection)
    simp only [GraphChart.coeff, GraphChart.withLifts, Fin.addCases_left, H.base]
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (d.theta x r) (e.theta (F.map x) r)
  · apply congrArg (((C).tangent x)ᗮ.starProjection)
    change ((C).withLifts H b).bMap K H G x (((C).withLifts H b).frame x (j.castAdd _)) = _
    rw [GraphChart.bar_pair]
    simp only [GraphChart.withLifts, Fin.addCases_left, H.base]
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (d.bar x r) (e.bar (F.map x) r)

end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
