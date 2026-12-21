import NonlinearBKNMorphism.Geometry.Vertical.FiberChernChange
import NonlinearBKNMorphism.Geometry.Vertical.ChernValue
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators

/-!
# The vertical and pulled-back Chern connections of a Kähler connection

From the original metric and real connection we obtain the adapted
charts, the fiber Chern family, both quotient operators, and the
ambient and pullback derivatives. No torsion test is required.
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


open Complex Graphs

local instance realBaseKahler : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

namespace FiberChern

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)

/-- The fiber Chern family with the atlas supplied by fiberwise
integrability alone. -/
def connection : FiberConnection P E where
  chart x := (product_at P x).choose
  mem x := (product_at P x).choose_spec
  symbol x := symbol (product_at P x).choose g
  compatible _ _ _ h h' := symbol_change _ _ g h h'

theorem connection_smooth : (connection g).Smooth := by
  intro i y hy
  exact (symbol_smooth (product_at P i).choose g hy).contDiffWithinAt

theorem connection_fiberDolbeault : (connection g).FiberDolbeault := by
  intro i x hx w
  let c := (product_at P i).choose
  exact symbol_I c g (c.c.map_source hx) w

theorem connection_fiberMetric : (connection g).FiberMetric g := by
  intro i x hx w a b
  let c := (product_at P i).choose
  let y := c.c x
  have hy := c.c.map_source hx
  have dh := ((MetricChart.pairing_smooth c g hy a b).differentiableAt (by simp)).hasFDerivAt
  have he := DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp y dh).fderiv ((0:B),w)
  exact he.trans (congrArg Complex.im (symbol_metric c g hy w a b))

/-- The vertical covariant derivative along a map, built from the
metric and the real Ehresmann splitting. -/
def derivative {T M : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [TopologicalSpace M] [ChartedSpace T M] (f : M → X) (σ : ∀ s, P.T10 (f s))
    (s : M) (v : T) : P.T10 (f s) :=
  (connection g).covariant (H.quotientPartial P) (H.quotientDbar P) f σ s v

local notation "IE" => 𝓘(ℝ,E)

theorem metric_of_preserves {T M : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [TopologicalSpace M] [ChartedSpace T M] (hp : PreservesFiberForm g H)
    (f : M → X) (σ τ : ∀ s, P.T10 (f s)) {s : M}
    (C : ProductChart P E) (hi : f s ∈ C.c.source)
    (hf : MDifferentiableAt 𝓘(ℝ,T) IX f s)
    (hσ : MDifferentiableAt 𝓘(ℝ,T) IE (components C f σ) s)
    (hτ : MDifferentiableAt 𝓘(ℝ,T) IE (components C f τ) s) (v : T) :
    mder (fun t => hermitian g (f t) (σ t) (τ t)) s v =
      hermitian g (f s) (derivative g H f σ s v) (τ s) +
      hermitian g (f s) (σ s) (derivative g H f τ s v) := by
  let L := connection g
  have h := L.mem (f s)
  exact L.metric_along H g _ _ f σ τ (H.inducesPartial P) (H.inducesDbar P) hp
    (connection_fiberMetric g) _ h hf
    (derivative_change C _ f σ hi h hf hσ).1 (derivative_change C _ f τ hi h hf hτ).1 v

/-- Theorems 2.18 and 2.21 with no additional atlas, fiber operator
or compatibility data. -/
theorem chern (hp : PreservesFiberForm g H)
    (hi : BracketClosed B E (antiPlane P (H.quotientDbar P))) :
    let D := H.quotientDbar P
    ∃ R : BaseCover (dolbeaultJ P D), ∃ hR : R.toCover.Smooth,
      (∀ i x, x ∈ (R.atPoint i).e.source → ∀ τ : ∀ x, P.T10 x,
        MDifferentiableAt IX IE (components (R.product hR i) id τ) x →
        ∀ (v : B × E) (w : P.T10 x),
          ChernValue (T := B × E) (R.product hR i) g id τ x v ((dolbeaultJ P D).J x v) w ↔
          w = derivative g H id τ x v) ∧
      ∀ u : SmoothSection B E P.f, (∀ s, dbar P u D s = 0) →
        ∀ i s, u.map s ∈ (R.atPoint i).e.source → ∀ τ : ∀ x, P.T10 (u.map x),
        MDifferentiableAt IB IE (components (R.product hR i) u.map τ) s →
        ∀ (v : B) (w : P.T10 (u.map s)),
          ChernValue (R.product hR i) g u.map τ s v (I • v) w ↔
          w = derivative g H u.map τ s v :=
  (connection g).integrable_chern H g _ _ (H.inducesPartial P) (H.inducesDbar P)
    hp (connection_fiberMetric g) (connection_fiberDolbeault g) hi

end FiberChern
end NonlinearBKNMorphism.Vertical.Native
