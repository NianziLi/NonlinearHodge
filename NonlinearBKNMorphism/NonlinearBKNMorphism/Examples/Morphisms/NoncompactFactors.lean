import NonlinearBKNMorphism.Examples.Morphisms.NoncompactGraph
import NonlinearBKNMorphism.Geometry.Correspondence.FactorDegree

/-!
# Pointwise degree identities for the noncompact example

In a unitary fiber coordinate the horizontal lifts are constant and
the two Higgs coefficients are scalar multiples of the Euler field.
Use the abelian algebra of these coefficients, with its imaginary real
form acting by rotations. This gives the graph degree density and its
pointwise anomaly, with no compactness or integrability hypothesis.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.SmoothMorphism Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open scoped ComplexConjugate InnerProduct
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

local instance : LieRing ℂ := LieRing.ofAssociativeRing

namespace Scalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def imaginary : Submodule ℝ ℂ := LinearMap.ker Complex.reCLM.toLinearMap

theorem totallyReal (z : ℂ) (hz : z ∈ imaginary) (hi : I • z ∈ imaginary) : z = 0 := by
  apply Complex.ext
  · exact hz
  · change (I * z).re = 0 at hi
    simpa using hi

def direction (v : E) (c : ℝ) (r : ℂ) : Direction E ℂ where
  A := 0
  B := 0
  X := I * r.im
  Y := -I * r.re
  k := imaginary
  totallyReal := totallyReal
  x_mem := by change (I * (r.im : ℂ)).re = 0; simp
  y_mem := by change (-I * (r.re : ℂ)).re = 0; simp
  ev := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  μ := c • imCLM.toLinearMap
  equivariant := by
    intro a ha b hb
    change a.re = 0 at ha
    change b.re = 0 at hb
    change _ = (inner ℂ (a • v) (b • v)).im
    simp [LieRing.of_associative_ring_bracket,mul_comm a b,inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow,ha,hb]

theorem theta (v : E) (c : ℝ) (r : ℂ) :
    (direction v c r).ev (direction v c r).theta = r • v := by
  change ((I * r.im + I * (-I * r.re)) : ℂ) • v = r • v
  congr 1
  apply Complex.ext <;> simp

theorem bar (v : E) (c : ℝ) (r : ℂ) :
    (direction v c r).ev (direction v c r).thetaBar = conj r • v := by
  change ((-(I * r.im) + I * (-I * r.re)) : ℂ) • v = conj r • v
  congr 1
  apply Complex.ext <;> simp

theorem preserves (v : E) (c : ℝ) (r : ℂ) : (direction v c r).Preserves := by
  intro w hw
  simp [direction]

theorem curvature (v : E) (c : ℝ) (r : ℂ) : (direction v c r).curvature = 0 := by
  simp [Direction.curvature, LieRing.of_associative_ring_bracket, mul_comm]

theorem pseudo (v : E) (c : ℝ) (r : ℂ) : (direction v c r).pseudoDouble = 0 := by
  simp [Direction.pseudoDouble, direction]

end Scalar


variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

local notation "M₁" => Source q h₀ h₁
local notation "P₁" => sourceBundle q h₀ h₁
local notation "F₀" => descended q h₀ h₁
local notation "J₁" => sourceJ q h₀ h₁
local notation "θ₁" => sourceTensor q h₀ h₁
local notation "H₁" => sourceHorizontal q h₀ h₁
local notation "g₀" => graphMetric q h₀ h₁
local notation "hf₀" => descended_fiberwise q h₀ h₁
local notation "C₀" => Graphs.SmoothMorphism.unitaryChart F₀ g₀ hf₀
def sourceBilinear (x : M₁) : RealT ℂ ℂ x →ₗ[ℝ] RealT ℂ ℂ x →ₗ[ℝ] ℝ :=
  bilinear (val (omega q h₀ h₁) x)

def targetBilinear (z : Target) : RealT ℂ ℂ z →ₗ[ℝ] RealT ℂ ℂ z →ₗ[ℝ] ℝ :=
  bilinear (val targetForm z)

local notation "ω₁" => sourceBilinear q h₀ h₁
local notation "ω₂" => targetBilinear

private theorem theta_eval (x : M₁) (r : ℂ) :
    (firstModel g₀ x).toEuclidean ((θ₁).theta x r) =
      r • (firstModel g₀ x).toEuclidean ((θ₁).theta x 1) := by
  have he : r.re • (1 : ℂ) + r.im • (I • (1 : ℂ)) = r := by
    simp [real_smul]
  have h : (θ₁).theta x r = r.re • ((θ₁).theta x 1) + r.im • (P₁).J x ((θ₁).theta x 1) := by
    rw [← (θ₁).linear_I x 1, ← map_smul, ← map_smul, ← map_add, he]
  rw [h,map_add,map_smul,map_smul,(firstModel g₀ x).complex]
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

private theorem anti_eval (x : M₁) (r : ℂ) :
    (H₁).anti J₁ x r = (θ₁).theta x (conj r) := by
  apply Subtype.ext
  rw [source_anti]
  rfl

/-- The speed corresponding to the scalar i in the chosen Lie algebra
is −log(q)/2 for the rotation action. -/
def sourceScalar (x : M₁) (r : ℂ) :=
  Scalar.direction ((firstModel g₀ x).toEuclidean ((θ₁).theta x 1))
    (Metric.globalMu q h₀ h₁ x (-Real.log q / 2)) r

theorem sourceScalar_mu (x : M₁) (r t : ℂ) :
    (sourceScalar q h₀ h₁ x r).μ t = Metric.globalMu q h₀ h₁ x (-Real.log q / 2 * t.im) := by
  change Metric.globalMu q h₀ h₁ x (-Real.log q / 2) * t.im = _
  unfold Metric.globalMu
  ring

def sourceFactor :
    FactorData J₁ θ₁ H₁ (g₀).first (firstModel g₀) ω₁ 0 (fun _ => ℂ) where
  alt := (source_induces q h₀ h₁).alternating
  res := (product_restrictions q h₀ h₁).first_res
  orth x r v := by
    rw [source_unshift]
    exact (source_induces q h₀ h₁).orthogonal x r v
  dir := sourceScalar q h₀ h₁
  theta x r := (theta_eval q h₀ h₁ x r).trans (Scalar.theta _ _ _).symm
  bar x r := by
    rw [anti_eval]
    exact (theta_eval q h₀ h₁ x (conj r)).trans (Scalar.bar _ _ _).symm
  preserves x r := Scalar.preserves _ _ _
  curvature x r := Scalar.curvature _ _ _
  pseudo x r := Scalar.pseudo _ _ _
  coupling x r := by
    rw [source_unshift,source_unshift]
    have h : ∀ w : ℂ × ℂ, omega q h₀ h₁ x ![(metricConnection q h₀ h₁).lift x r,w] = 0 := by
      intro w
      let p := chartAt (ℂ × ℂ) x x
      change Metric.omegaX q p ![Metric.horizontal q p r,w] = 0
      rw [Metric.omegaX_apply]
      simp [Metric.omega,Metric.horizontal,Metric.vertical,area]
    refine (h _).trans ?_
    simp [sourceScalar,Scalar.direction,diag]

def targetFactor :
    FactorData targetJ targetTensor targetHorizontal (g₀).second (secondModel g₀) ω₂ 0
      (fun _ => ℂ) where
  alt := target_induces.alternating
  res := (product_restrictions q h₀ h₁).second_res
  orth z r v := by
    rw [target_unshift]
    exact target_induces.orthogonal z r v
  dir _ r := Scalar.direction 0 0 r
  theta z r := by
    rw [Scalar.theta, smul_zero]
    exact map_zero _
  bar z r := by rw [target_anti,map_zero, Scalar.bar, smul_zero]
  preserves z r := Scalar.preserves _ _ _
  curvature z r := Scalar.curvature _ _ _
  pseudo z r := Scalar.pseudo _ _ _
  coupling z r := by
    rw [target_unshift,target_unshift]
    have hz : bilinear (val targetForm z) (productConnection.lift z r)
        (productConnection.lift z (I • r)) = 0 :=
      (target_full_kernel_iff z (r,0)).mpr rfl _
    refine hz.trans ?_
    simp [Scalar.direction]


local notation "d₁" => sourceFactor q h₀ h₁
local notation "d₂" => targetFactor q h₀ h₁
local notation "coeff₀" => GraphChart.coeff C₀ targetJ θ₁ targetTensor H₁ targetHorizontal
local notation "tangent₀" => GraphChart.tangent C₀
local notation "dir₀" => SmoothMorphism.graphDirection F₀ hf₀ d₁ d₂

/-- Pointwise cancellation of the three traces in the degree density.
The two chosen coupling forms have zero basic corrections. -/
theorem graph_degree_density (x : M₁) :
    (C₀).firstTrace ω₁ x + (C₀).secondTrace ω₂ x +
      (C₀).tangentialTrace targetJ θ₁ targetTensor H₁ targetHorizontal x = 0 := by
  let p := ProductRestrictions.forms targetJ θ₁ targetTensor H₁ targetHorizontal
    g₀ F₀ hf₀ ω₁ ω₂ (product_restrictions q h₀ h₁)
  have e : Frame.prime (Frame.normal coeff₀ tangent₀) x -
      Frame.doublePrime (Frame.normal coeff₀ tangent₀) x =
        Frame.density coeff₀ tangent₀
          ((C₀).productPair targetJ θ₁ targetTensor H₁ targetHorizontal ω₁ ω₂ p)
          ((C₀).basicSum 0 0) x :=
    Frame.harmonic_difference _ _ _ _ _ ((F₀).graph_compatible hf₀ d₁ d₂)
      ((F₀).graph_minimal hf₀ d₁ d₂ p) ((F₀).graph_curvature hf₀ d₁ d₂) x
  have he : Frame.prime (Frame.normal coeff₀ tangent₀) x =
      Frame.doublePrime (Frame.normal coeff₀ tangent₀) x :=
    Finset.sum_congr rfl fun i _ => (graphNormal_flat q h₀ h₁ C₀ x i).eq_energies
  rw [he, sub_self, GraphChart.product_density] at e
  simpa [GraphChart.basicTrace,GraphChart.basicSum] using e.symm

/-- The local anomaly formula evaluates the discrepancy between
the conjugate and flat energies. -/
theorem graph_anomaly (x : M₁) :
    -2 * Frame.divergence coeff₀ dir₀ x - Frame.anomaly coeff₀ tangent₀ x =
      4 * Frame.doublePrime (Frame.normal coeff₀ tangent₀) x := by
  rw [← Frame.harmonic_anomaly _ _ _ ((F₀).graph_compatible hf₀ d₁ d₂) x]
  unfold Frame.conjugate Frame.energy Frame.doublePrime
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hf,_,he⟩ := graphNormal_energy q h₀ h₁ C₀ x i
  exact (congrArg₂ (· - ·) he hf).trans (sub_zero _)

/-- Each fiber contains a point with strictly positive discrepancy. -/
theorem graph_anomaly_positive (s : Torus) :
    ∃ x : M₁, projection q h₀ h₁ x = s ∧
      0 < -2 * Frame.divergence coeff₀ dir₀ x - Frame.anomaly coeff₀ tangent₀ x := by
  obtain ⟨x,hx,i,hi⟩ := graphNormal_positive q h₀ h₁ C₀ s
  refine ⟨x,hx,?_⟩
  rw [graph_anomaly]
  exact mul_pos (by norm_num) (Finset.sum_pos'
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨i, Finset.mem_univ i,hi⟩)


open MeasureTheory

/-- The four-term formula integrates to zero for any measure making the
two pullback traces integrable. The tangential trace is then integrable
automatically. This statement does not assume the natural volume is finite. -/
theorem graph_degree_zero_of_integrable [MeasurableSpace M₁] (μ : Measure M₁)
    (h₁' : Integrable ((C₀).firstTrace ω₁) μ)
    (h₂' : Integrable ((C₀).secondTrace ω₂) μ) :
    Integrable ((C₀).tangentialTrace targetJ θ₁ targetTensor H₁ targetHorizontal) μ ∧
    (C₀).pullbackDegree targetJ θ₁ targetTensor H₁ targetHorizontal ω₁ ω₂ 0 0 μ = 0 := by
  have h : (C₀).tangentialTrace targetJ θ₁ targetTensor H₁ targetHorizontal =
      -((C₀).firstTrace ω₁ + (C₀).secondTrace ω₂) := by
    funext x
    exact eq_neg_of_add_eq_zero_right (graph_degree_density q h₀ h₁ x)
  rw [h]
  refine ⟨(h₁'.add h₂').neg,?_⟩
  unfold GraphChart.pullbackDegree
  simp only [h,Pi.neg_apply,Pi.add_apply,neg_div,add_div,integral_neg]
  rw [integral_add (h₁'.div_const _) (h₂'.div_const _)]
  simp [GraphChart.basicTrace, GraphChart.basicSum]

private theorem vertical_frame (x : M₁) :
    ∃ i, (C₀).frame x i ∈ verticalSpace ℂ ℂ (P₁).f x := by
  by_contra! h
  let v : RealT ℂ ℂ x := ((0 : ℂ), (1 : ℂ))
  have hv : v ∈ verticalSpace ℂ ℂ (P₁).f x :=
    projection_derivative q h₀ h₁ ℝ x ((0 : ℂ), (1 : ℂ))
  have e : (C₀).coordinates g₀ x v = (C₀).coordinates g₀ x 0 := by
    rw [map_zero]
    funext i
    change ((g₀).source x).form ((C₀).frame x i) v = 0
    rw [((g₀).source x).symm,
      ((F₀).unitaryChart_adapted g₀ hf₀ x i).resolve_left (h i) v hv, star_zero]
  have hv0 := (C₀).coordinates_injective g₀ x e
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd hv0)

private theorem vertical_trace (x : M₁) (v : ℂ × ℂ) :
    ω₁ x v ((J₁).J x v) =
      let d := fderiv ℝ (Metric.unitary q) (chartAt (ℂ × ℂ) x x)
      (star (d v) * d v).re := by
  let p := chartAt (ℂ × ℂ) x x
  let d := fderiv ℝ (Metric.unitary q) p
  change Metric.omegaX q p ![v,Metric.J q p v] = (star (d v) * d v).re
  have he : d ∘ ![v,Metric.J q p v] = ![d v,I * d v] := by
    funext i
    fin_cases i
    · rfl
    · exact Metric.gauge_identifies_J q p v
  rw [Metric.omegaX,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    he,Examples.Square.areaForm_apply]
  change area (d v) (I * d v) = (star (d v) * d v).re
  simp [area]

/-- Exactly one complex frame direction contributes to the first trace. -/
theorem graph_first_trace (x : M₁) : (C₀).firstTrace ω₁ x = 1 := by
  obtain ⟨i,hi⟩ := vertical_frame q h₀ h₁ x
  let d := fderiv ℝ (Metric.unitary q) (chartAt (ℂ × ℂ) x x)
  let f (j : Fin (sourceDim ℂ ℂ)) : ℂ × ℂ := (C₀).frame x j
  have hi' : (f i).1 = 0 := (projection_derivative q h₀ h₁ ℝ x (f i)).symm.trans hi
  have ho (j : Fin (sourceDim ℂ ℂ)) :
      star (d (f i)) * d (f j) = if i = j then 1 else 0 := by
    have e := ((F₀).unitaryChart_isUnitaryFor g₀ hf₀).orthonormal x i j
    change star (f i).1 * (f j).1 + star (d (f i)) * d (f j) = _ at e
    simpa only [hi',star_zero,zero_mul,zero_add] using e
  have hii : star (d (f i)) * d (f i) = 1 := by simpa using ho i
  unfold GraphChart.firstTrace
  rw [Finset.sum_eq_single i]
  · exact (vertical_trace q h₀ h₁ x (f i)).trans (congrArg Complex.re hii)
  · intro j _ hji
    have h : star (d (f i)) * d (f j) = 0 := by simpa [Ne.symm hji] using ho j
    have hd : d (f j) = 0 := (mul_eq_zero.mp h).resolve_left
      (left_ne_zero_of_mul (hii.symm ▸ one_ne_zero))
    refine (vertical_trace q h₀ h₁ x (f j)).trans ?_
    change (star (d (f j)) * d (f j)).re = 0
    simp [hd]
  · simp

theorem first_integrable_iff [MeasurableSpace M₁] (μ : Measure M₁) :
    Integrable ((C₀).firstTrace ω₁) μ ↔ IsFiniteMeasure μ := by
  rw [show (C₀).firstTrace ω₁ = fun _ => 1 from funext (graph_first_trace q h₀ h₁)]
  exact integrable_const_iff_isFiniteMeasure one_ne_zero

end NonlinearBKNMorphism.GraphDegree.Noncompact
