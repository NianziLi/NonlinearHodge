import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensitySection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityMoment
import NonlinearBKNMorphism.Geometry.Correspondence.FanoHarmonic

/-!
# The Fano section criterion from an invariant metric on the determinant

In an adapted chart the full Chern form, computed with the prescribed
metric on the relative anticanonical bundle, is the positive multiple
of the coupling form. Passing to the section preserves its degree.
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

local instance densityFanoRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance densityFanoRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance densityFanoComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (p : X → ℝ) (hsmooth : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ p)
    (hpar : ∀ x v, Global.D (B × E) ℝ p x (H.lift x v) = 0)
    (hinv : ∀ x v, Global.D (B × E) ℝ p x
      (Graphs.realVertical P x (Graphs.Hamiltonian.intrinsic θ θbar x v)).val = 0)
    (l : ℝ) (hl : 0 < l) (ke : PositiveDensity C hC g p l)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] [FiniteDimensional ℂ F] {U : X → Opens (B × F)} {ι : X → Type*}

open LocalField GeometricData

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable (q : HarmonicCharts g H θ θbar U ι)
  (hc : ∀ x, ∀ a ∈ (q.presentation x).k, ∀ b ∈ (q.presentation x).k,
      ⁅a,b⁆ ∈ (q.presentation x).k)

local notation "dimB" => Module.finrank ℂ B

include hsmooth hinv hl ke ha hd hc in
theorem density_normalization (hA : RelativeLift A)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    (x : X) (v w : B) :
    realPotential q.presentation x ![v,w] =
      l⁻¹ * ((4 * Real.pi)⁻¹ * adjustedAction C hC g A p x v w) := by
  have par := q.action.toFiberAction.localParallel q.conjugate q.law q.parallel q.induces
  have eq := (q.charts x).curvature_generators (q.fullEquations x) (hc x) v w
  exact adjusted_potential C hC x q.presentation par q.induces q.smooth q.closed p hsmooth hinv A
    q.conjugate hθ hU hl ke (q.fullEquations x) (hc x) v w
    (curvature_bracket C hC x A H ha hd hA θ θbar q.conjugate hθ hU v w eq)

include hsmooth hpar hinv hl ke ha hd hc in
/-- The curvature identity identifies the whole form, including its
horizontal component. -/
theorem adjustedRicci_coupling (hA : RelativeLift A)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    l⁻¹ • adjustedRicci C hC g p = q.coupling := by
  let curv := l⁻¹ • adjustedRicci C hC g p
  have ind := adjustedRicci_induces C hC g H A ha hd hA q.preserves p hsmooth hpar hl ke
  have hh : Global.Horizontal B P.f (curv - q.coupling) := horizontal_difference
    (fun x b => ⟨H.lift x b,H.right x b,fun v hv =>
      ⟨q.induces.orthogonal x b ⟨v,hv⟩,ind.orthogonal x b ⟨v,hv⟩⟩⟩)
    (fun x u v hu hv => (q.induces.restricts x ⟨u,hu⟩ ⟨v,hv⟩).trans
      (ind.restricts x ⟨u,hu⟩ ⟨v,hv⟩).symm)
  have hor (x : X) (a b : B) :
      val (curv - q.coupling) x ![H.lift x a,H.lift x b] = 0 := by
    have he := q.corrected x a b
    change q.coupling x ![H.lift x a,H.lift x b] + realPotential q.presentation x ![a,b] = 0 at he
    rw [density_normalization C hC p hsmooth hinv l hl ke ha hd q hc hA hθ hU] at he
    change l⁻¹ * adjustedRicci C hC g p x ![H.lift x a,H.lift x b] -
      q.coupling x ![H.lift x a,H.lift x b] = 0
    rw [adjusted_horizontal C hC g H A ha hd hA q.preserves p hsmooth hpar,
      neg_mul, mul_neg, eq_neg_of_add_eq_zero_left he, sub_self]
  apply sub_eq_zero.mp
  funext x
  apply two_ext (A := B × E)
  intro a b
  let u := Global.D (B × E) B P.f x a
  let v := Global.D (B × E) B P.f x b
  have hu : Global.D (B × E) B P.f x a =
      Global.D (B × E) B P.f x (H.lift x u) := (H.right x u).symm
  have hv : Global.D (B × E) B P.f x b =
      Global.D (B × E) B P.f x (H.lift x v) := (H.right x v).symm
  exact (horizontal_congr hh hu hv).trans (hor x u v)

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)

local notation "Kq" => totalConnection P H θ θbar q.conjugate

include hsmooth hpar hinv hl ke ha hd hc dΩ in
theorem fano_density_charts (hn : 0 < dimB)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) Kq)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    FanoConclusion g A D θ θbar Kq C hC hΩ := by
  have par := q.action.toFiberAction.localParallel q.conjugate q.law q.parallel q.induces
  have hρ := adjustedRicci_coupling C hC p hsmooth hpar hinv l hl ke ha hd q hc hA hθ hU
  obtain ⟨fr,hfr,iff⟩ := fano_from_integrable q.induces q.smooth q.conjugate ha hd hΩ dΩ
    q.presentation par q.flat q.higgs q.corrected hn l hl q.closed hA hD flat
    C.toCover hC hθ hU
  have eq : (fun x => l • bilinear (val q.coupling x)) =
      (fun x => bilinear (val (adjustedRicci C hC g p) x)) := by
    rw [← hρ]
    funext x
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact mul_inv_cancel_left₀ hl.ne' _
  intro u
  refine ⟨?_, fun h => ⟨hA,hD,(iff u).2 h⟩⟩
  have h := (iff u).1
  rw [eq] at h
  refine h.trans ⟨fun ⟨hu,he⟩ => ⟨hu,?_⟩,fun ⟨hu,he⟩ => ⟨hu,?_⟩⟩
  · exact (adjusted_degree C hC g u hu p hsmooth Ω hΩ hn
      (closedPowerOn_of_closed hΩ.1 dΩ _) hfr).symm.trans he
  · exact (adjusted_degree C hC g u hu p hsmooth Ω hΩ hn
      (closedPowerOn_of_closed hΩ.1 dΩ _) hfr).trans he

variable {m : FiberComoment B E P.f}
  (r : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
  (hp : m.Parallel H) (he : Equivariant g m) (hr : RelativeLaw g m)
  (hs : PreservesFiberForm g H) (ht : ∀ x, (r x).pair.Harmonic)

local notation "K" => totalConnection P H θ θbar
  (HarmonicCharts.conjugate (HarmonicCharts.of_coordinates r hp he hr hs ht))

include hsmooth hpar hinv hl ke ha hd dΩ in
theorem fano_density_axes (hn : 0 < dimB)
    (flat : Graphs.FlatConnection (P := P) K) :
    FanoConclusion g A D θ θbar K C hC hΩ := by
  exact fano_density_charts C hC p hsmooth hpar hinv l hl ke ha hd (HarmonicCharts.of_coordinates r hp he hr hs ht)
    (HarmonicCharts.closed_of_coordinates r hp he hr hs ht) hΩ dΩ hn
    (HolomorphicAxes.relativeLift r ha) (HolomorphicAxes.lifting r hd) flat
    (axes_higgs hd r ht C.toCover hC) (HolomorphicAxes.preservesAnti r)

end NonlinearBKNMorphism.HarmonicMetric

