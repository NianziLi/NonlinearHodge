import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes

/-!
# The divergence in the anomaly identity

Here the velocities are given by a unitary frame of the whole source.
The calculation retains the full
vertical derivative until the anomaly is subtracted. Both symmetric
terms in the changes of the base frame cancel before taking the trace.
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
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)

    (d : (x : X) → B → Direction (EuclideanSpace ℂ (Fin (firstDim P x))) (L x))
    (e : (z : Z) → B → Direction (EuclideanSpace ℂ (Fin (firstDim Q z))) (M z))

open Bochner

local notation "C" => F.unitaryChart metric hf
local notation "base" => bundleD (B := B) (V := V) P.f

def fullDirection (x : X) (j : Fin (sourceDim B V)) :
    Direction (F.HilbertPair x) (L x × M (F.map x)) :=
  let r := base x ((C).frame x j)
  Products.product (d x r) (e (F.map x) r)

theorem split_graph_differential (x : X) (r s : B)
    {h : X → ℝ} {k : Z → ℝ} {z : L x} {z' : M (F.map x)} {m n : ℝ}
    (u : RealT B V x) (a : F.HilbertPair x)
    (eq : (u, F.d x u) - (C).verticalInclusion x a =
      ((H.unshift I θ).lift x s, (G.unshift K η).lift (F.map x) s))
    (hh : HamiltonianJet (H.unshift I θ) x s (metric.first x) (firstModel metric x)
      (d x r) z m h)
    (hk : HamiltonianJet (G.unshift K η) (F.map x) s (metric.second (F.map x))
      (secondModel metric (F.map x)) (e (F.map x) r) z' n k) :
    let D := Products.product (d x r) (e (F.map x) r)
    mvfderiv 𝓘(ℝ,B × V) h x u +
      mvfderiv 𝓘(ℝ,B × W) k (F.map x) (F.d x u) =
      m + n + symp a (D.ev (z,z')) := by
  let w := a
  let v := ((C).identify x).symm w
  let l := (mvfderiv 𝓘(ℝ,B × V) h x).toLinearMap.coprod
    (mvfderiv 𝓘(ℝ,B × W) k (F.map x)).toLinearMap
  let D := Products.product (d x r) (e (F.map x) r)
  have hpart : l ((C).verticalInclusion x w) = symp w (D.ev (z,z')) := by
    change mvfderiv 𝓘(ℝ,B × V) h x v.1.val + mvfderiv 𝓘(ℝ,B × W) k (F.map x) v.2.val = _
    rw [hh.vertical, hk.vertical]
    change _ = (inner ℂ w (WithLp.toLp 2 ((d x r).ev z, (e (F.map x) r).ev z'))).im
    conv_rhs => rw [← show (C).identify x v = w from ((C).identify x).apply_symm_apply w]
    rw [WithLp.prod_inner_apply, Complex.add_im]
    rfl
  change l (u, F.d x u) = _
  rw [sub_eq_iff_eq_add.mp eq, map_add, hpart]
  exact congrArg (· + symp w (D.ev (z,z'))) (congrArg₂ (· + ·) hh.parallel hk.parallel)


variable [MeasurableSpace X] [MeasurableSpace (B × V)]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν} {m : ℕ}
    (g : HorizontalBalance A B m (F.unitaryChart metric hf).frame
      (fun x j => I.J x ((F.unitaryChart metric hf).frame x j)))

/-- Local expressions of the moment one-forms along the graph.
Only directions in the original two factors occur in the tests. -/
structure SourcePotentials where
  left : Fin A.count → X → B →L[ℝ] ℝ
  right : Fin A.count → Z → B →L[ℝ] ℝ
  smooth_left : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (left i ∘ (A.patch i).chart.symm) y
  smooth_right : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (right i ∘ F.map ∘ (A.patch i).chart.symm) y
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let r := base x ((C).frame x j)
    ChartTests (H.unshift I θ) x r (left i) (metric.first x) (firstModel metric x)
      (d x r) (g.v i x j) (g.w i x j)
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let r := base x ((C).frame x j)
    ChartTests (G.unshift K η) (F.map x) r (right i) (metric.second (F.map x))
      (secondModel metric (F.map x)) (e (F.map x) r) (g.v i x j) (g.w i x j)

variable {F hf d e g}
namespace SourcePotentials

variable (p : F.SourcePotentials (K := K) (θ := θ) (η := η) (H := H) (G := G) (metric := metric) hf d e g)

/-- The sum on the graph. Both overlap equations are proved by
evaluation of the two comoments on the fixed intrinsic directions. -/
def form : g.Form where
  α i y := p.left i ((A.patch i).chart.symm y) + p.right i (F.map ((A.patch i).chart.symm y))
  smooth i y hy := (p.smooth_left i y hy).add (p.smooth_right i y hy)
  p x j := (F.fullDirection (metric := metric) hf d e x j).μ (F.fullDirection (metric := metric) hf d e x j).kx
  q x j := (F.fullDirection (metric := metric) hf d e x j).μ (F.fullDirection (metric := metric) hf d e x j).ky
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
    (u : RealT B V x) (a : F.HilbertPair x)
    (eq : (u, F.d x u) - (C).verticalInclusion x a =
      ((H.unshift I θ).lift x s, (G.unshift K η).lift (F.map x) s))
    (hh : HamiltonianJet (H.unshift I θ) x s (metric.first x) (firstModel metric x)
      (d x r) z m (fun t => p.left i t w))
    (hk : HamiltonianJet (G.unshift K η) (F.map x) s (metric.second (F.map x))
      (secondModel metric (F.map x)) (e (F.map x) r) z' n (fun t => p.right i t w)) :
    let D := Products.product (d x r) (e (F.map x) r)
    fderiv ℝ (p.form.α i) ((A.patch i).chart x)
      (mvfderiv 𝓘(ℝ,B × V) (A.patch i).chart x u) w =
      m + n + symp a (D.ev (z,z')) := by
  refine (graph_differential w (A.chart_diff i x hx)
    (F.smooth.mdifferentiable (by decide) x)
    ((p.form.smooth i _ ((A.patch i).chart.map_source hx)).differentiableAt one_ne_zero)
    hh.diff hk.diff ?_ u).trans
      (F.split_graph_differential (metric := metric) hf d e x r s u a eq hh hk)
  filter_upwards [(A.patch i).chart.open_source.mem_nhds hx] with y hy
  simp only [form, (A.patch i).chart.left_inv hy, add_apply]


theorem trace_eq (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) :
    p.form.trace i x = Frame.divergence ((C).coeff K θ η H G)
      (F.fullDirection (metric := metric) hf d e) x := by
  unfold HorizontalBalance.Form.trace Frame.divergence
  apply Finset.sum_congr rfl
  intro j _
  let r := base x ((C).frame x j)
  let D := F.fullDirection (metric := metric) hf d e x j
  let c := (C).coeff K θ η H G x j
  obtain ⟨δ, h₁, h₂⟩ := p.first i x hx j
  obtain ⟨ε, k₁, k₂⟩ := p.second i x hx j
  have h₀ := (C).first_horizontal K θ η H G x j
  have h₀' := (C).second_horizontal K θ η H G x j
  unfold GraphChart.liftFirst at h₀
  unfold GraphChart.liftSecond at h₀'
  have q (a : RealT B V x) : GraphChart.graphVector F x a = (a,F.d x a) := F.d_graph x a
  simp only [q] at h₀ h₀'
  have hx' := p.derivative i x hx r r (g.w i x j) ((C).frame x j)
    (c.p + c.q) h₀ h₁ k₁
  have hy' := p.derivative i x hx r (Complex.I • r) (g.v i x j) (I.J x ((C).frame x j))
    (Complex.I • (c.p - c.q)) h₀' h₂ k₂
  refine (congrArg₂ (· - ·) hx' hy').trans ?_
  let d₁ := d x r
  let d₂ := e (F.map x) r
  change (alongX d₁ + δ + (alongX d₂ + ε) + symp (c.p + c.q) (D.ev D.ky)) -
    (alongY d₁ + δ + (alongY d₂ + ε) + symp (Complex.I • (c.p - c.q)) (D.ev D.kx)) =
      symp (c.p + c.q) (D.ev D.ky) + (alongX d₁ + alongX d₂) -
        (symp (Complex.I • (c.p - c.q)) (D.ev D.kx) + (alongY d₁ + alongY d₂))
  ring

include p in
/-- The anomaly divergence is exact on the source. -/
theorem localized [FiniteDimensional ℝ B] :
    LocalizedDifferential μ ν (Frame.divergence ((C).coeff K θ η H G)
      (F.fullDirection (metric := metric) hf d e)) := by
  have hd : A.HasDivergence p.form.field
      (Frame.divergence ((C).coeff K θ η H G) (F.fullDirection (metric := metric) hf d e)) :=
    ⟨p.form.regular, fun i x hx => (p.trace_eq i x hx).symm.trans (p.form.div_eq i x hx).symm⟩
  exact hd.localized

end SourcePotentials
end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
