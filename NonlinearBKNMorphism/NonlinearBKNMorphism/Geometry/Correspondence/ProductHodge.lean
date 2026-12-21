import NonlinearBKNMorphism.Geometry.Correspondence.FiberwiseHodge
import NonlinearBKNMorphism.Geometry.Correspondence.FiberTransitions

/-!
# Morphism identities in product coordinates

The frame in the source charts is the differential of the same
unitary frame. The relative density of two product charts gives the
change of fiber measure required by the pushforward argument.
-/

noncomputable section
namespace NonlinearBKNMorphism
open MeasureTheory
open scoped Manifold ContDiff

theorem Bochner.VolumeAtlas.smooth_jacobian
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [ChartedSpace E M]
    [MeasurableSpace M] {α : Measure M} {β : Measure E} [β.IsAddHaarMeasure]
    (A : Bochner.VolumeAtlas α β)
    (den : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart (A.patch i).chart.source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart.symm (A.patch i).chart.target) :
    A.JacobianLaw := by
  apply A.jacobianLaw_of_continuous den
  intro i j
  apply contMDiffOn_iff_contDiffOn.mp
  refine ((cf j).of_le (by simp)).comp ((ci i).of_le (by simp) |>.mono ?_) ?_
  · exact fun _ ht => ht.1
  · exact fun _ ht => ht.2

end NonlinearBKNMorphism
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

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

variable {R T : Type u}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)]
    [∀ z, Module ℝ (M z)] [∀ z, IsScalarTower ℝ ℂ (M z)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {E' ι' : Z → Type*} [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : (x : X) → Presentation g₁ H θ θbar x R (L x) (E x) (ι x))
    (d : (z : Z) → Presentation g₂ G η ηbar z T (M z) (E' z) (ι' z))
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)


local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X]
    [Measure.IsAddHaarMeasure ν]
    (degreeAtlas : VolumeAtlas μ ν)
    (jac : ∀ i, ContinuousOn (degreeAtlas.patch i).jac (degreeAtlas.patch i).chart.source)
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

variable [Measure.IsAddHaarMeasure τ]
    [MeasurableSpace Y] {δ : Measure Y} {dV : Measure V}
    [Measure.IsAddHaarMeasure dV] {C : VolumeAtlas δ dV}
    (a : Balanced degreeAtlas (sourceDim B V))
    [BorelSpace Y] [CompactSpace Y]
    (D : ProductCharts degreeAtlas A₀ C P.f)
    (tr : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (degreeAtlas.patch i).chart
      (degreeAtlas.patch i).chart.source)
    (ti : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (degreeAtlas.patch i).chart.symm
      (degreeAtlas.patch i).chart.target)
    (cd : ∀ a, ContinuousOn (C.patch a).jac (C.patch a).chart.source)
    (cr : ∀ a, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (C.patch a).chart (C.patch a).chart.source)
    (ct : ∀ a, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (C.patch a).chart.symm (C.patch a).chart.target)
    (projects : ∀ i j x, x ∈ (degreeAtlas.patch (D.patch i j)).chart.source →
      ((degreeAtlas.patch (D.patch i j)).chart x).1 = (A₀.patch i).chart (P.f x))
    (den : ∀ i, ContinuousOn (A₀.patch i).jac (A₀.patch i).chart.source)
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart.symm (A₀.patch i).chart.target)

variable (hv : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source → ∀ j, a.v i x j =
      degreeAtlas.coordVector (fun z =>
        (sourceModel (bundleMetric H g₁ g₂ h) z).frame j) i x)
    (hw : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source → ∀ j, a.w i x j =
      degreeAtlas.coordVector (fun z => (inducedJ P H).J z
        ((sourceModel (bundleMetric H g₁ g₂ h) z).frame j)) i x)


variable
    {m₁ : FiberComoment B V P.f} {m₂ : FiberComoment B W Q.f}
    (law₁ : m₁.HamiltonianLaw Ω₁) (law₂ : m₂.HamiltonianLaw Ω₂)
    (pr₁ : m₁.Parallel H) (pr₂ : m₂.Parallel G)

omit [FiniteDimensional ℝ B] [BorelSpace V] [BorelSpace B] [MeasurableSpace S]
  [BorelSpace X] [CompactSpace X] [ν.IsAddHaarMeasure] [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] in
include hv hw in
theorem source_frame_change : a.FrameChange := by
  apply a.frameChange_of_global (fun x => (sourceModel mGraph x).frame)
    (fun x j => (I₁).J x ((sourceModel mGraph x).frame j))
  · intro i x hx r
    rw [hv i x hx r]
    exact GraphVolume.reverse_chart degreeAtlas i x hx _
  · intro i x hx r
    rw [hw i x hx r]
    exact GraphVolume.reverse_chart degreeAtlas i x hx _

omit [BorelSpace X] [CompactSpace X] [Measure.IsAddHaarMeasure τ] in
include tr ti cd cr ct jac projects hv hw in
/-- All the block and overlap identities follow from product charts. -/
theorem product_blocks :
    ∃ K : FiberBlocks (T := degreeAtlas) a A₀ C P.f,
      ∃ _ : K.Transitions, ∀ i j x, x ∈ (degreeAtlas.patch (K.patch i j)).chart.source →
        ((degreeAtlas.patch (K.patch i j)).chart x).1 = (A₀.patch i).chart (P.f x) := by
  have fr := source_frame_change h degreeAtlas a hv hw
  have tj := degreeAtlas.smooth_jacobian jac tr ti
  have cj := C.smooth_jacobian cd cr ct
  exact ⟨D.toFiberBlocks a fr tj cj,D.transitions a fr tj cj jac cd,projects⟩

include tr ti cd cr ct projects den cf ci hv hw smooth₁ smooth₂ closed₁ closed₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- One pair of closed corrections for the two bundles. The full
energy identity and both directions of the degree criterion hold
simultaneously for all smooth fiberwise holomorphic morphisms. -/
theorem product_hodge [ConnectedSpace Y] [ConnectedSpace U]
    (ρ : CurvatureAction c m₁) (ρ' : CurvatureAction d m₂)
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      (Subfibrations.ClosedTwo z.1 ∧ Subfibrations.ClosedTwo z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      ((∫ x, Frame.prime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
          (basic z.1) (basic z.2) μ) ∧
      (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
          ω₁ ω₂ (basic z.1) (basic z.2) μ = 0)) := by
  obtain ⟨K,O,proj⟩ := product_blocks h degreeAtlas jac a D tr ti cd cr ct projects hv hw
  exact fiberwise_hodge h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ closed₁ closed₂ degreeAtlas jac cont a K O proj den cf ci hv hw
    law₁ law₂ pr₁ pr₂ ρ ρ' hn

variable (pres₁ : PreservesFiberForm g₁ H) (pres₂ : PreservesFiberForm g₂ G)
    (f₁ : FiberAction c m₁) (f₂ : FiberAction d m₂)

local notation "CC" => (F.unitaryChart mGraph hf)

include tr ti cd cr ct projects den cf ci hv hw smooth₁ smooth₂ cont jac pres₁ pres₂ f₁ f₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- Theorem 6.10(ii) with a parallel fiberwise comoment. No curvature
potential or closed extension is required in this implication. -/
theorem product_anomaly [Nonempty Y]
    (idx : Fin degreeAtlas.count → Fin A₀.count)
    (maps : ∀ i x, x ∈ (degreeAtlas.patch i).chart.source →
      P.f x ∈ (A₀.patch (idx i)).chart.source) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  obtain ⟨K,O,proj⟩ := product_blocks h degreeAtlas jac a D tr ti cd cr ct projects hv hw
  exact fiberwise_anomaly F hf h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ degreeAtlas jac cont a K O proj den cf ci hv hw
    law₁ law₂ pr₁ pr₂ pres₁ pres₂ f₁ f₂ idx maps ti

/-- The zero-correction correspondence, using the vertical Hamiltonian
equation and parallelism of the original comoments. -/
def productDegreeZeroEquiv [Nonempty Y]
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ} :=
  fiberwiseDegreeZeroEquiv h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ degreeAtlas jac cont a _
    (D.transitions a (source_frame_change h degreeAtlas a hv hw)
      (degreeAtlas.smooth_jacobian jac tr ti) (C.smooth_jacobian cd cr ct) jac cd)
    projects den cf ci hv hw law₁ law₂ pr₁ pr₂ pres₁ pres₂ f₁ f₂ Z₁ Z₂ hn

end NonlinearBKNMorphism.Graphs.Hamiltonian
