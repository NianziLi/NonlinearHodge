import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.GraphAtlas

/-!
# The two implications for a morphism of Hamiltonian bundles

The degree is evaluated with the fixed metric of the source. For the
other implication we apply Stokes to the graph with its own closed
extension. This second choice of volume can depend on the flat morphism.
Both moment terms come from the given bundle data.
-/

noncomputable section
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
    {ζ₁ ζ₂ : Subfibrations.TwoForm B S}
    (corr₁ : Corrected c Ω₁ ζ₁) (corr₂ : Corrected d Ω₂ ζ₂)
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)
    (D : ModelChanges A₀)
    (reg₁ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (reg₂ : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs d))
    (par₁ : ∀ x, ParallelAt c x) (par₂ : ∀ z, ParallelAt d z)

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "leftData" =>
  factors c hs Ω₁ ζ₁ corr₁ (firstModel mGraph) ind₁ flat₁ higgs₁
local notation "rightData" =>
  factors d ht Ω₂ ζ₂ corr₂ (secondModel mGraph) ind₂ flat₂ higgs₂


open Coupling.Global

variable [OpensMeasurableSpace X] [CompactSpace X]
    [BorelSpace (B × V)] [Measure.IsAddHaarMeasure ν]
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

/-- The graph charts may be chosen after the flat map is given. -/
def GraphCover {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    (g : Balanced A₀ a) (ν : Measure (B × V)) : Prop :=
  ∃ (ρ : Measure X) (A : VolumeAtlas ρ ν) (k : ℕ),
    Nonempty (GraphVolume.Adapted A g P.f k
      (fun i => Global.plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))

omit [OpensMeasurableSpace X] [CompactSpace X] [BorelSpace (B × V)] [Measure.IsAddHaarMeasure ν] in
include smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ in
theorem graph_data_of_cover
    (C : GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν) :
    F.HorizontalData (metric := mGraph) hf leftData rightData b ν := by
  obtain ⟨ρ,A,k,⟨J⟩⟩ := C
  exact graph_horizontal_data F hf h c d hs ht corr₁ corr₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
    J smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂

include smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ cont jac corr₁ corr₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- Theorem 1.12 with adapted integration charts. Smoothness of the
original extensions and the descended corrections suffices for the
degree calculation. The charts are required only on the flat locus. -/
theorem hodge_of_corrected
    (hz : Subfibrations.SmoothTwo ζ₁) (hz' : Subfibrations.SmoothTwo ζ₂)
    (hn : 0 < sourceDim B V)
    (T : F.IsFlat D₁ D₂ → GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν) :
    (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
      (basic ζ₁) (basic ζ₂) μ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
      (basic ζ₁) (basic ζ₂) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
        ω₁ ω₂ (basic ζ₁) (basic ζ₂) μ = 0)) := by
  have r := bundle_regularTraces H G g₁ g₂ h θ η θbar ηbar hs ht ω₁ ω₂ cont
    (continuousForm_of_smooth smooth₁) (continuousForm_of_smooth smooth₂) leftData rightData
    (fun s v => by
      change bilinear (Global.val ζ₁ s) v v + bilinear (Global.val ζ₂ s) v v = 0
      rw [bilinear_isAlt _ v, bilinear_isAlt _ v, add_zero])
    (continuousBaseSum hz hz') F hf
  exact F.horizontal_correspondence (metric := mGraph) hf leftData rightData degreeAtlas jac b hn r
    (fun hF => graph_data_of_cover F hf h c d hs ht corr₁ corr₂ ind₁ ind₂ flat₁ higgs₁ flat₂
      higgs₂ b smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ (T hF))


include smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ cont jac
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- A single pair of corrections works for all morphisms, all of which
are measured against the original volume of the source. -/
theorem morphism_hodge_of_closed [ConnectedSpace Y] [ConnectedSpace U]
    (block₁ : Subfibrations.SmoothTwo (total (B × V) P.f (block Ω₁ (lift (P := P) H))))
    (block₂ : Subfibrations.SmoothTwo (total (B × W) Q.f (block Ω₂ (lift (P := Q) G))))
    (moment₁ : Subfibrations.SmoothTwo (total (B × V) P.f (realPotential c)))
    (moment₂ : Subfibrations.SmoothTwo (total (B × W) Q.f (realPotential d)))
    (C₁ : HamiltonianCover V P.f Ω₁ (lift (P := P) H) (realPotential c))
    (C₂ : HamiltonianCover W Q.f Ω₂ (lift (P := Q) G) (realPotential d))
    (hn : 0 < sourceDim B V)
    (T : ∀ F : SmoothMorphism P Q, F.FiberwiseHolomorphic → F.IsFlat D₁ D₂ →
      GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
          ω₁ ω₂ (basic z.1) (basic z.2) μ = 0)) := by
  let _ := realBaseSmooth B S
  obtain ⟨z₁,⟨h₁,c₁⟩,u₁⟩ :=
    correction c Ω₁ ind₁ (bundle_submersion P) smooth₁ closed₁ block₁ moment₁ C₁
  obtain ⟨z₂,⟨h₂,c₂⟩,u₂⟩ :=
    correction d Ω₂ ind₂ (bundle_submersion Q) smooth₂ closed₂ block₂ moment₂ C₂
  refine ⟨(z₁,z₂),⟨⟨h₁,c₁⟩,⟨h₂,c₂⟩,?_⟩,fun z hz =>
    Prod.ext (u₁ _ hz.1) (u₂ _ hz.2.1)⟩
  intro F hf
  exact hodge_of_corrected F hf h c d hs ht c₁ c₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
    smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ degreeAtlas jac cont h₁ h₂ hn (T F hf)

/-- At zero correction this is an equivalence over the set of smooth
maps. In particular the arrow in each direction fixes the underlying map. -/
def hamiltonianDegreeZeroEquiv
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V)
    (T : ∀ F : SmoothMorphism P Q, F.FiberwiseHolomorphic → F.IsFlat D₁ D₂ →
      GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ} :=
  graphDegreeZeroEquiv (metric := mGraph) degreeAtlas b jac
    (continuous_sourceMetric H h cont)
    (bundle_continuousData P H θ θbar hs (continuousForm_of_smooth smooth₁))
    (bundle_continuousData Q G η ηbar ht (continuousForm_of_smooth smooth₂))
    (factors c hs Ω₁ 0 Z₁ (firstModel mGraph) ind₁ flat₁ higgs₁)
    (factors d ht Ω₂ 0 Z₂ (secondModel mGraph) ind₂ flat₂ higgs₂) hn
    (fun F hf hF => graph_data_of_cover F hf h c d hs ht Z₁ Z₂ ind₁ ind₂ flat₁ higgs₁ flat₂
      higgs₂ b smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ (T F hf hF))

end NonlinearBKNMorphism.Graphs.Hamiltonian
