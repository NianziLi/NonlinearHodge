import NonlinearBKNMorphism.Geometry.Correspondence.NormalComoment

/-!
# A total-space proof of the flat-to-Higgs implication

Work on the source of the graph. Its orthogonal lifts project to the
two real directions of the base frame. The horizontal trace of the sum
of the two comoments has one sign for a flat morphism. Applying Stokes
on the source avoids differentiating an integral over moving fibers.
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


open Bochner

variable {a m : ℕ} (b : S → Module.Basis (Fin a) ℂ B)

local notation "C" => F.unitaryChart metric hf

/-- The two Hamiltonian tests at one point of a single factor. The
directions v and w are constant extensions in the chosen base chart.
The tangent-space representative of the first direction is r. -/
structure ComomentTests {R : Type*} [LieRing R] [LieAlgebra ℂ R] [Module ℝ R]
    (A : Horizontal P) (x : X) (r : B) (h : X → B →L[ℝ] ℝ)
    (u : Hermitian _ (P.J x)) (p : Hermitian.Model u (firstDim P x))
    (D : Direction (EuclideanSpace ℂ (Fin (firstDim P x))) R) (v w : B) : Prop where
  alongX : HamiltonianGerm A x r u p D (D.A + D.B) D.ky (fun y => h y w)
  alongY : HamiltonianGerm A x (Complex.I • r) u p D (Complex.I • (D.A - D.B)) D.kx
    (fun y => h y v)

/-- Under a change of base coordinates, the two derivatives of a
one-form acquire the same term from the symmetric second derivative.
We allow this term separately on each of the two factors. -/
def ChartTests {R : Type*} [LieRing R] [LieAlgebra ℂ R] [Module ℝ R]
    (A : Horizontal P) (x : X) (r : B) (h : X → B →L[ℝ] ℝ)
    (u : Hermitian _ (P.J x)) (p : Hermitian.Model u (firstDim P x))
    (D : Direction (EuclideanSpace ℂ (Fin (firstDim P x))) R) (v w : B) : Prop :=
  ∃ δ : ℝ, HamiltonianJet A x r u p D D.ky (alongX D + δ) (fun y => h y w) ∧
    HamiltonianJet A x (Complex.I • r) u p D D.kx (alongY D + δ) (fun y => h y v)

theorem ComomentTests.chart {R : Type*} [LieRing R] [LieAlgebra ℂ R] [Module ℝ R]
    {A : Horizontal P} {x : X} {r : B} {h : X → B →L[ℝ] ℝ}
    {u : Hermitian _ (P.J x)} {p : Hermitian.Model u (firstDim P x)}
    {D : Direction (EuclideanSpace ℂ (Fin (firstDim P x))) R} {v w : B}
    (t : ComomentTests A x r h u p D v w) : ChartTests A x r h u p D v w := by
  refine ⟨0, ?_⟩
  rw [add_zero, add_zero]
  exact ⟨t.alongX, t.alongY⟩

variable [MeasurableSpace X] [MeasurableSpace (B × V)]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    (g : HorizontalBalance (n := a) A B m
      (fun (x : X) (j : Fin a) => GraphChart.normalLift (F.unitaryChart metric hf) K θ η H G x (b (P.f x) j))
      (fun (x : X) (j : Fin a) => GraphChart.normalLift (F.unitaryChart metric hf) K θ η H G x (Complex.I • b (P.f x) j)))

/-- Chart representatives of the two original comoment one-forms.
Regularity concerns functions on the original bundles in coordinates.
In particular the fields on the two factors are not required to come
from a single global choice of coordinates on the fibers. -/
structure GraphPotentials where
  left : Fin A.count → X → B →L[ℝ] ℝ
  right : Fin A.count → Z → B →L[ℝ] ℝ
  smooth_left : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (left i ∘ (A.patch i).chart.symm) y
  smooth_right : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (right i ∘ F.map ∘ (A.patch i).chart.symm) y
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let r := b (P.f x) j
    ChartTests (H.unshift I θ) x r (left i) (metric.first x) (firstModel metric x)
      (d.dir x r) (g.v i x j) (g.w i x j)
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let r := b (P.f x) j
    ChartTests (G.unshift K η) (F.map x) r (right i) (metric.second (F.map x))
      (secondModel metric (F.map x)) (e.dir (F.map x) r) (g.v i x j) (g.w i x j)

variable {F hf d e b g}
namespace GraphPotentials

variable (p : F.GraphPotentials hf d e b g)

/-- The sum on the graph. Both overlap equations are proved by
evaluation of the two comoments on the fixed intrinsic directions. -/
def form : g.Form where
  α i y := p.left i ((A.patch i).chart.symm y) + p.right i (F.map ((A.patch i).chart.symm y))
  smooth i y hy := (p.smooth_left i y hy).add (p.smooth_right i y hy)
  p x j := (F.baseDirection d e b x j).μ (F.baseDirection d e b x j).kx
  q x j := (F.baseDirection d e b x j).μ (F.baseDirection d e b x j).ky
  first i x hx j := by
    rw [(A.patch i).chart.left_inv hx]
    obtain ⟨_, h₁, h₂⟩ := p.first i x hx j
    obtain ⟨_, k₁, k₂⟩ := p.second i x hx j
    exact congrArg₂ (· + ·) h₂.value k₂.value
  second i x hx j := by
    rw [(A.patch i).chart.left_inv hx]
    obtain ⟨_, h₁, h₂⟩ := p.first i x hx j
    obtain ⟨_, k₁, k₂⟩ := p.second i x hx j
    exact congrArg₂ (· + ·) h₁.value k₁.value

theorem derivative (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (r s w : B) {z : L x} {z' : M (F.map x)} {m n : ℝ}
    (hh : HamiltonianJet (H.unshift I θ) x s (metric.first x) (firstModel metric x)
      (d.dir x r) z m (fun t => p.left i t w))
    (hk : HamiltonianJet (G.unshift K η) (F.map x) s (metric.second (F.map x))
      (secondModel metric (F.map x)) (e.dir (F.map x) r) z' n (fun t => p.right i t w)) :
    let D := Products.product (d.dir x r) (e.dir (F.map x) r)
    fderiv ℝ (p.form.α i) ((A.patch i).chart x)
      (mvfderiv 𝓘(ℝ,B × V) (A.patch i).chart x ((C).normalLift K θ η H G x s)) w =
      m + n + symp ((C).normalPair K θ η H G x s) (D.ev (z,z')) := by
  refine (graph_differential w (A.chart_diff i x hx)
    (F.smooth.mdifferentiable (by decide) x)
    ((p.form.smooth i _ ((A.patch i).chart.map_source hx)).differentiableAt one_ne_zero)
    hh.diff hk.diff ?_ ((C).normalLift K θ η H G x s)).trans
      (F.split_normal_differential hf d e x r s hh hk)
  filter_upwards [(A.patch i).chart.open_source.mem_nhds hx] with y hy
  simp only [form, (A.patch i).chart.left_inv hy, add_apply]

theorem trace_eq (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) :
    p.form.trace i x = ∑ j, -(((C).onBase K θ η H G b x j).conjugateEnergy -
      ((C).onBase K θ η H G b x j).energy) / 2 := by
  unfold HorizontalBalance.Form.trace
  apply Finset.sum_congr rfl
  intro j _
  let r := b (P.f x) j
  let D := F.baseDirection d e b x j
  obtain ⟨δ, h₁, h₂⟩ := p.first i x hx j
  obtain ⟨ε, k₁, k₂⟩ := p.second i x hx j
  have hx' := p.derivative i x hx r r (g.w i x j) h₁ k₁
  have hy' := p.derivative i x hx r (Complex.I • r) (g.v i x j) h₂ k₂
  refine (congrArg₂ (· - ·) hx' hy').trans ?_
  let d₁ := d.dir x r
  let d₂ := e.dir (F.map x) r
  change (alongX d₁ + δ + (alongX d₂ + ε) + symp ((C).normalPair K θ η H G x (b (P.f x) j)) (D.ev D.ky)) -
    (alongY d₁ + δ + (alongY d₂ + ε) + symp ((C).normalPair K θ η H G x (Complex.I • b (P.f x) j)) (D.ev D.kx)) = _
  have cancel (u v : ℝ) :
      (alongX d₁ + δ + (alongX d₂ + ε) + u) - (alongY d₁ + δ + (alongY d₂ + ε) + v) =
      (alongX D + u) - (alongY D + v) := by
    rw [show alongX D = alongX d₁ + alongX d₂ from rfl,
      show alongY D = alongY d₁ + alongY d₂ from rfl]
    ring
  rw [cancel, (C).normalPair_real K θ η H G b x j, (C).normalPair_imag K θ η H G b x j]
  have ht := F.base_fields hf d e b x j
  exact normal_harmonic_pair D ((C).tangent x) ht.1 ht.2
    (by rw [← (C).normalPair_real]; apply GraphChart.normalPair_mem)
    (by rw [← (C).normalPair_imag]; apply GraphChart.normalPair_mem)
    (Products.product_preserves _ _ (d.preserves _ _) (e.preserves _ _))
    (Prod.ext (d.pseudo _ _) (e.pseudo _ _))

variable [OpensMeasurableSpace X] [BorelSpace (B × V)] [FiniteDimensional ℝ B]
    [Measure.IsAddHaarMeasure ν]

include p in
/-- The flat-to-Higgs implication on the graph, with no transport
or transgressed primitive as an input. -/
theorem flat_to_higgs (h : F.IsFlat H G) : F.IsHiggs I K θ η := by
  let c := (C).onBase K θ η H G b
  have flat := (C).flat_onBase K θ η H G b hf h
  have zero (x j) : (c x j).energy = 0 := (c x j).energy_zero_iff.mpr (flat x j)
  let ρ (x : X) := ∑ j, -((c x j).conjugateEnergy - (c x j).energy) / 2
  have sign (x j) : -((c x j).conjugateEnergy - (c x j).energy) / 2 ≤ 0 := by
    rw [zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (c x j).conjugate_nonneg) (by norm_num)
  have hv := p.form.vanish ρ (fun i x hx => (p.trace_eq i x hx).symm)
    (fun x => Finset.sum_nonpos fun j _ => sign x j)
  apply (C).higgs_of_onBase K θ η H G b hf
  intro x j
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => sign x k)).mp (hv x) j
    (Finset.mem_univ _)
  rw [zero, sub_zero, (flat x j).conjugate_eq] at hz
  apply (c x j).doublePrime_zero_iff.mp
  linarith only [hz]

end GraphPotentials
end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
