import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoAxes

/-!
# The holomorphic determinant on a Higgs section

On the base, take determinants of the changes between the actual
vertical tangent frames along a Higgs section. Their holomorphic line
atlas has the Chern form used in the section criterion. The resulting
degree is independent of the projection atlas and of the auxiliary
fiber metric used to compute it.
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

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℂ,B × E) 1 X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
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

local instance detPullRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance detPullRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance detPullComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {D : QuotientDbar P} {θ : AlmostHiggsField P}
    (realizes : RealizesDbar P D)
    (R : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hR : R.toCover.Smooth)
    (k : FiberwiseKahlerMetric P)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ)

namespace VerticalDet

omit [IsManifold 𝓘(ℂ,B × E) 1 X] [FiniteDimensional ℂ E] in
include hu realizes in
theorem higgs_holomorphic : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B × E) u.map :=
  (dbar_zero_iff_holomorphic P u D realizes).mp ((isHiggsSection_iff P u D θ).mp hu).1

/-- The holomorphic line det(u* T_{X/S}). -/
def sectionDet : Bochner.Line.Atlas B S :=
  (detAtlas R hR realizes k).pullback u.map (higgs_holomorphic realizes u hu)

local notation "L" => sectionDet realizes R hR k u hu

theorem section_transition (s t p : S)
    (hs : u.map p ∈ (R.atPoint (u.map s)).e.source)
    (ht : u.map p ∈ (R.atPoint (u.map t)).e.source) :
    (L).g s t p = LinearMap.det
      ((((R.product hR (u.map t)).frame ht).symm.trans
        ((R.product hR (u.map s)).frame hs)).toLinearMap) := by
  change jacobian R (u.map s) (u.map t) (u.map p) = _
  rw [jacobian,change_eq R hR _ _ hs ht]

theorem section_metric (s p : S) :
    (L).h s p = density R hR (u.map s) k (u.map p) := rfl

theorem section_chern :
    (L).c₁ = Subfibrations.pullTwo B u.map (detAtlas R hR realizes k).c₁ :=
  (detAtlas R hR realizes k).c₁_pullback u.map (higgs_holomorphic realizes u hu)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

theorem section_degree :
    twoDegree Ω hΩ (L).c₁ = tangentDegree R hR realizes k Ω hΩ u := by
  rw [section_chern]
  rfl

end VerticalDet

section Criterion

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] [FiniteDimensional ℂ F] {U : X → Opens (B × F)} {ι : X → Type*}

open LocalField GeometricData

variable {m : FiberComoment B E P.f}
  (r : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
  (hp : m.Parallel H) (he : Equivariant g m) (hr : RelativeLaw g m)
  (hs : PreservesFiberForm g H) (ht : ∀ x, (r x).pair.Harmonic)

local notation "K" => totalConnection P H θ θbar
  (HarmonicCharts.conjugate (HarmonicCharts.of_coordinates r hp he hr hs ht))


local notation "dimB" => Module.finrank ℂ B

variable (l : ℝ) (hl : 0 < l)
    (ke : ∃ (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth),
        Einstein C hC g l)

include hl ke ha hd dΩ in
theorem fano_line_criterion (hn : 0 < dimB) (flat : Graphs.FlatConnection (P := P) K) :
    IsFlat u K ↔ ∃ h : IsHiggsSection P u D θ,
      twoDegree Ω hΩ (sectionDet realizes R hR k u h).c₁ = 0 := by
  have e := (fano_from_axes realizes ha hd hΩ dΩ r hp he hr hs ht l hl ke R hR k hn flat u).1
  rw [e]
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨h,(section_degree realizes R hR k u h Ω hΩ).trans hz⟩
  · rintro ⟨h,hz⟩
    exact ⟨h,(section_degree realizes R hR k u h Ω hΩ).symm.trans hz⟩

end Criterion
end NonlinearBKNMorphism.HarmonicMetric
