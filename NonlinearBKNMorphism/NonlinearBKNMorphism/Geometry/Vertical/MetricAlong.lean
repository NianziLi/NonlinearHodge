import NonlinearBKNMorphism.Geometry.Vertical.MovingForms
import NonlinearBKNMorphism.Geometry.Vertical.HorizontalMetric
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalChern

/-!
# Hermitian compatibility along arbitrary maps

The full Hermitian pairing is evaluated on actual vertical tangent
vectors, with linearity in the second variable. The product rule holds
on X itself and along every smooth map, with arbitrary moving fields.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Vertical.Native
open HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner


open Complex
local instance realManifold : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (C : ProductChart P E) (H : RealConnection B E P.f)
    (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)

/-- The Hermitian form on the actual vertical tangent bundle. -/
def hermitian (x : X) (a b : P.T10 x) : ℂ :=
  ⟨g.omegaRel.form x (realRepresentative x a) (P.J x (realRepresentative x b)),
    g.omegaRel.form x (realRepresentative x a) (realRepresentative x b)⟩

/-- The same pairing as a real-bilinear form on a fixed vector space. -/
def form (y : B × E) : E →ₗ[ℝ] E →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (MetricChart.pairing C g y)
    (by intros; apply Complex.ext <;> simp [MetricChart.pairing])
    (by intros; apply Complex.ext <;> simp [MetricChart.pairing])
    (by intros; apply Complex.ext <;> simp [MetricChart.pairing,smul_add])
    (by intros; apply Complex.ext <;> simp [MetricChart.pairing,smul_comm I (_ : ℝ)])

theorem form_frame {x : X} (hx : x ∈ C.c.source) (v w : P.T10 x) :
    form C g (C.c x) (C.frame hx v) (C.frame hx w) = hermitian g x v w :=
  Complex.ext (MetricChart.pairing_frame C g hx v w) (VerticalDet.omega_frame g C hx v w)

theorem matrix_I {R : B × E → E →L[ℝ] E →L[ℂ] E} (x : X) (Z : B × E) (a : E) :
    matrix C A D R x Z (I • a) = I • matrix C A D R x Z a := by
  unfold matrix coefficient
  rw [verticalPrime_I,map_smul,smul_add,smul_neg]

namespace FiberConnection
variable (L : FiberConnection P E)

/-- Complex pairing version of the matrix equation. -/
theorem matrix_hermitian (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hL : L.FiberMetric g)
    (i x : X) (hx : x ∈ (L.chart i).c.source) (Z : B × E) (a b : E) :
    let c := L.chart i
    let Q := form c g
    let R := matrix c A D (L.symbol i) x Z
    fderiv ℝ (fun y => Q y a b) (c.c x) Z = Q (c.c x) (R a) b + Q (c.c x) a (R b) := by
  let c := L.chart i
  let R := matrix c A D (L.symbol i) x Z
  let y := c.c x
  have h := L.matrix_metric H g A D ha hd hp hL i x hx Z a
  have dh := ((MetricChart.pairing_smooth c g (c.c.map_source hx) a b).differentiableAt
    (by simp)).hasFDerivAt
  apply Complex.ext
  · have he := DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp y dh).fderiv Z
    refine he.symm.trans ?_
    change fderiv ℝ (fun p => MetricChart.omega c g p a (I • b)) y Z =
      MetricChart.omega c g y (R a) (I • b) + MetricChart.omega c g y a (I • R b)
    have eq : I • R b = R (I • b) := (matrix_I c A D x Z b).symm
    rw [eq]
    exact h (I • b)
  · have he := DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp y dh).fderiv Z
    exact he.symm.trans (h b)

universe m n
variable {T : Type m} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {M : Type n} [TopologicalSpace M] [ChartedSpace T M]
    (f : M → X) (σ τ : ∀ s, P.T10 (f s)) {s : M}

local notation "IT" => 𝓘(ℝ,T)
local notation "IE" => 𝓘(ℝ,E)

/-- Propositions 2.17 and 2.21. Use f = id on X for the ambient
equation, or any section, without assuming holomorphicity. -/
theorem metric_along (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hL : L.FiberMetric g)
    (i : X) (hi : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IT IX f s)
    (hσ : MDifferentiableAt IT IE (components (L.chart i) f σ) s)
    (hτ : MDifferentiableAt IT IE (components (L.chart i) f τ) s) (v : T) :
    mder (fun t => hermitian g (f t) (σ t) (τ t)) s v =
      hermitian g (f s) (L.covariant A D f σ s v) (τ s) +
      hermitian g (f s) (σ s) (L.covariant A D f τ s v) := by
  let c := L.chart i
  let y := c.c ∘ f
  let a := components c f σ
  let b := components c f τ
  let G := form c g
  have he : (fun t => hermitian g (f t) (σ t) (τ t)) =ᶠ[𝓝 s]
      fun t => G (y t) (a t) (b t) := by
    filter_upwards [hf.continuousAt.eventually (c.c.open_source.mem_nhds hi)] with t ht
    exact (form_frame c g ht (σ t) (τ t)).symm
  have hG (u w : E) : ContDiffAt ℝ ∞ (fun q => G q u w) (y s) :=
    MetricChart.pairing_smooth c g (c.c.map_source hi) u w
  have hy : MDifferentiableAt IT IX y s := ((c.chartAt hi).mdifferentiableAt (by simp)).comp s hf
  have h := moving_pair (g := G) (u := y) (a := a) (b := b) hG hy hσ hτ v
  let R := matrix c A D (L.symbol i) (f s) (mder y s v)
  have hm : fderiv ℝ (fun p => G p (a s) (b s)) (y s) (mder y s v) =
      G (y s) (R (a s)) (b s) + G (y s) (a s) (R (b s)) :=
    L.matrix_hermitian H g A D ha hd hp hL i (f s) hi (mder y s v) (a s) (b s)
  have ee : mder (fun t => hermitian g (f t) (σ t) (τ t)) s v =
      mder (fun t => G (y t) (a t) (b t)) s v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := IT) (I' := 𝓘(ℝ,ℂ))) v
  rw [ee,h,hm,← form_frame c g hi,← form_frame c g hi]
  have hv : c.frame hi (L.covariant A D f σ s v) = mder a s v + R (a s) :=
    L.covariant_frame A D f σ i hi hf hσ v
  have hw : c.frame hi (L.covariant A D f τ s v) = mder b s v + R (b s) :=
    L.covariant_frame A D f τ i hi hf hτ v
  rw [hv,hw,map_add,LinearMap.add_apply,map_add]
  change G (y s) (a s) (mder b s v) + (G (y s) (mder a s v) (b s) +
    (G (y s) (R (a s)) (b s) + G (y s) (a s) (R (b s)))) =
    (G (y s) (mder a s v) (b s) + G (y s) (R (a s)) (b s)) +
      (G (y s) (a s) (mder b s v) + G (y s) (a s) (R (b s)))
  abel

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
