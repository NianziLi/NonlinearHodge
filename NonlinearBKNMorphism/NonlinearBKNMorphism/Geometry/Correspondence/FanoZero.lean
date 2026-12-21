import NonlinearBKNMorphism.Geometry.Correspondence.FanoHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.ExteriorSectionsAll

/-!
# The Fano section criterion when a dimension vanishes

For a zero-dimensional base the two section derivatives vanish and
the degree uses the empty exterior trace. In fiber dimension zero the
vertical tangent is trivial and the log determinant is locally constant.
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

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance lowFanoRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance lowFanoRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance lowFanoComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)

open Graphs Subfibrations MetricChart

variable (u : SmoothSection B E P.f) (K : RealConnection B E P.f)
    (hz : Module.finrank ℂ B = 0 ∨ Subsingleton E)

omit [FiniteDimensional ℂ E] in
include hz C hC in
theorem fano_zero_flat : IsFlat u K := by
  rcases hz with hb|hv
  · exact flat_of_empty u K hb
  intro s
  apply LinearMap.ext
  intro v
  apply (graph10_injective P (u.map s))
  apply ((C.product hC (u.map s)).frame (C.mem _)).injective
  exact Subsingleton.elim _ _

omit [FiniteDimensional ℂ E] in
include hz C hC in
theorem fano_zero_higgs : IsHiggsSection P u D θ := by
  rcases hz with hb|hv
  · exact higgs_of_empty u hb D θ
  intro s
  apply LinearMap.ext
  intro v
  apply ((C.product hC (u.map s)).frame (C.mem _)).injective
  exact Subsingleton.elim _ _

omit [FiniteDimensional ℂ E] in
include hz in
theorem fano_zero_killing (c : Centered P u) (hc : c.Unitary g)
    (t : B) (ht : t ∈ c.base.target) :
    (c.data (Centered.kahlerOperators g A D θ θbar)).KillingAt t := by
  let Q := c.data (Centered.kahlerOperators g A D θ θbar)
  intro v
  have he : Q.realPart t v = fun _ => (0 : E) := by
    rcases hz with hb|hv
    · rw [empty_vector hb v,Chart.realPart,map_zero,map_zero]
      funext z
      simp
    · exact Subsingleton.elim _ _
  change DifferentiableAt ℂ (Q.realPart t v) 0 ∧
    ∀ a b, metricLie (Q.g t) (Q.realPart t v) 0 a b = 0
  have hu (a b : E) : Q.g t 0 a b = (inner ℂ a b).re :=
    hc.data A D θ θbar t ht a b
  rw [he]
  refine ⟨differentiableAt_const _,fun a b => ?_⟩
  simp [metricLie,hu,VectorField.lieBracket]

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

include hz in
theorem fano_zero_degree (hu : IsHiggsSection P u D θ) :
    twoDegree Ω hΩ (adaptedDet C hC g u hu).c₁ = 0 := by
  by_cases hn : Module.finrank ℂ B = 0
  · exact wedgeDegree_empty hn Ω hΩ _
  have hv := hz.resolve_left hn
  have he (x : X) (a b : B × E) : chartRicci C hC g x ![a,b] = 0 := by
    let c := C.product hC x
    let z := (C.atPoint x).e x
    have hx : z ∈ c.c.target := c.c.map_source (C.mem x)
    let d := Real.log (DetMetric.weight (fun _ _ : E => (0 : ℂ)))
    have hlog : logGram g c =ᶠ[𝓝 z] fun _ => d := by
      filter_upwards [c.c.open_target.mem_nhds hx] with y hy
      apply congrArg (Real.log ∘ DetMetric.weight)
      funext v w
      rw [← form_eq c g hy,Subsingleton.elim w 0,map_zero]
    erw [chartRicci_apply,levi_congr hlog,levi_apply contDiffAt_const]
    simp
  rw [adapted_chern,twoDegree_eq_integral Ω hΩ (Nat.pos_of_ne_zero hn)]
  have he' (s : S) (v w : B) : val (pullTwo B u.map (chartRicci C hC g)) s ![v,w] = 0 := by
    rw [val_pull]
    exact he _ _ _
  simp [contraction,he']

include hz in
theorem fano_zero (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hb : SmoothConjugateField P θbar)
    (hK : IsTotalConnection P A D θ θbar K) (hf : Graphs.FlatConnection (P := P) K)
    (ht : (Graphs.realHiggs P θ).Integrable C.toCover) :
    FanoConclusion g A D θ θbar K C hC hΩ := by
  intro s
  have hflat := fano_zero_flat C hC s K hz
  have higgs := fano_zero_higgs (θ := θ) C hC s hz
  refine ⟨⟨fun _ => ⟨higgs,fano_zero_degree C hC s hz hΩ higgs⟩,fun _ => hflat⟩,
    fun _ => ⟨hA,hD,?_⟩⟩
  exact harmonic_from_integrable g H A D θ θbar s C.toCover hC ht ha hd hA hD hp hb
    (fun c hc => fano_zero_killing s hz c hc) hK hf higgs hflat

end NonlinearBKNMorphism.HarmonicMetric
