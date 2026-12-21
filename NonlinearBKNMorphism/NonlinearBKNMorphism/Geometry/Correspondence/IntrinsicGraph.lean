import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicComoment
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianGraph
import NonlinearBKNMorphism.Geometry.Correspondence.SourceComoment

/-!
# Graph potentials without a global choice of tangent coordinates

Use the differential of the inverse base chart to evaluate the two
comoments. Local parallelism can be checked in unrelated charts on
the two bundles. The test directions live in the integration chart.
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

    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart.symm (A₀.patch i).chart.target)
    (p : ∀ x, LocalParallel c x) (q : ∀ z, LocalParallel d z)
    (idx : Fin A.count → Fin A₀.count)
    (maps : ∀ i x, x ∈ (A.patch i).chart.source → P.f x ∈ (A₀.patch (idx i)).chart.source)
    (smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (A.patch i).chart.symm
      (A.patch i).chart.target)

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "leftData" =>
  factors c hs Ω₁ ζ₁ corr₁ (firstModel mGraph) ind₁ flat₁ higgs₁
local notation "rightData" =>
  factors d ht Ω₂ ζ₂ corr₂ (secondModel mGraph) ind₂ flat₂ higgs₂


local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "leftDir" => (fun x b => BundleDirection.inModel (Presentation.direction (c x) b) (firstModel mGraph x))
local notation "rightDir" => (fun z b => BundleDirection.inModel (Presentation.direction (d z) b) (secondModel mGraph z))
local notation "CC" => (F.unitaryChart mGraph hf)

include p cf ci smooth maps in
theorem inChart_first (i : Fin A.count) (y : B × V) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (inChart c ((A₀.patch (idx i)).chart) ∘ (A.patch i).chart.symm) y := by
  have hm : Set.MapsTo (A.patch i).chart.symm (A.patch i).chart.target
      (P.f ⁻¹' ((A₀.patch (idx i)).chart).source) := fun t ht => maps i _ ((A.patch i).chart.map_target ht)
  have h₁ := (inChart_regular (cf (idx i)) (ci (idx i)) p).comp
    ((smooth i).of_le (by simp)) hm
  exact (contMDiffOn_iff_contDiffOn.mp h₁).contDiffAt
    ((A.patch i).chart.open_target.mem_nhds hy)

include q cf ci smooth maps in
theorem inChart_second (i : Fin A.count) (y : B × V) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (inChart d ((A₀.patch (idx i)).chart) ∘ F.map ∘ (A.patch i).chart.symm) y := by
  have hm : Set.MapsTo (F.map ∘ (A.patch i).chart.symm) (A.patch i).chart.target
      (Q.f ⁻¹' ((A₀.patch (idx i)).chart).source) := by
    intro t ht
    rw [Set.mem_preimage, Function.comp_apply, F.over_apply]
    exact maps i _ ((A.patch i).chart.map_target ht)
  have h₂ := (inChart_regular (cf (idx i)) (ci (idx i)) q).comp
    ((F.smooth.comp_contMDiffOn (smooth i)).of_le (by simp)) hm
  exact (contMDiffOn_iff_contDiffOn.mp h₂).contDiffAt
    ((A.patch i).chart.open_target.mem_nhds hy)

include p q cf ci maps in
theorem inChart_tests (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (r v w : B) (hv : Global.D B B ((A₀.patch (idx i)).chart).symm ((A₀.patch (idx i)).chart (P.f x)) v = r)
    (hw : Global.D B B ((A₀.patch (idx i)).chart).symm ((A₀.patch (idx i)).chart (P.f x)) w = Complex.I • r) :
    ChartTests ((D₁).unshift I₁ T₁) x r (inChart c ((A₀.patch (idx i)).chart))
      (fiberHermitian P g₁ x) (firstModel mGraph x) (leftDir x r) v w ∧
    ChartTests ((D₂).unshift I₂ T₂) (F.map x) r (inChart d ((A₀.patch (idx i)).chart))
      (fiberHermitian Q g₂ (F.map x)) (secondModel mGraph (F.map x)) (rightDir (F.map x) r) v w := by
  have hp := maps i x hx
  exact ⟨(p x).tests hp (cf _) (ci _) hs (firstModel mGraph x) r v w hv hw,
    (q (F.map x)).tests (f := (A₀.patch (idx i)).chart) (by rw [F.over_apply]; exact hp) (cf _) (ci _)
      ht (secondModel mGraph (F.map x)) r v w (by rw [F.over_apply]; exact hv)
      (by rw [F.over_apply]; exact hw)⟩

variable {m : ℕ}
    (L₀ : HorizontalBalance (n := a) A B m
      (fun x j => (F.unitaryChart (bundleMetric H g₁ g₂ h) hf).normalLift (inducedJ Q G)
        (realHiggs P θ) (realHiggs Q η) (shiftedHorizontal P H θ θbar hs)
        (shiftedHorizontal Q G η ηbar ht) x (b (P.f x) j))
      (fun x j => (F.unitaryChart (bundleMetric H g₁ g₂ h) hf).normalLift (inducedJ Q G)
        (realHiggs P θ) (realHiggs Q η) (shiftedHorizontal P H θ θbar hs)
        (shiftedHorizontal Q G η ηbar ht) x (Complex.I • b (P.f x) j)))

def intrinsicGraphPotentials (fc : FrameCharts g b)
    (hv : ∀ i x j, L₀.v i x j = g.v (idx i) (P.f x) j)
    (hw : ∀ i x j, L₀.w i x j = g.w (idx i) (P.f x) j) :
    F.GraphPotentials (metric := mGraph) hf leftData rightData b L₀ := by
  have tests (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (j : Fin a) :=
    inChart_tests F h c d hs ht cf ci p q idx maps i x hx (b (P.f x) j) (L₀.v i x j) (L₀.w i x j)
      (by rw [hv]; exact fc.first _ _ (maps i x hx) j)
      (by rw [hw]; exact fc.second _ _ (maps i x hx) j)
  exact {
    left := fun i => inChart c ((A₀.patch (idx i)).chart)
    right := fun i => inChart d ((A₀.patch (idx i)).chart)
    smooth_left := inChart_first c cf ci p idx maps smooth
    smooth_right := inChart_second F d cf ci q idx maps smooth
    first := fun i x hx j => (tests i x hx j).1
    second := fun i x hx j => (tests i x hx j).2 }

variable [OpensMeasurableSpace X] [CompactSpace X] [BorelSpace (B × V)]
    [Measure.IsAddHaarMeasure ν]

include higgs₁ higgs₂ cf ci p q maps smooth in
/-- The integrated anomaly identity of Theorem 6.10(ii). The chart
projection and the resulting one-form are both constructed here.
The last equivalence describes the obstruction seen by the integral. -/
theorem intrinsic_anomaly
    (cs : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (jac : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (a : Balanced A (sourceDim B V))
    (hv : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j, a.v i x j =
      A.coordVector (fun z => (CC).frame z j) i x)
    (hw : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j, a.w i x j =
      A.coordVector (fun z => (I₁).J z ((CC).frame z j)) i x) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → (F.IsHiggs I₁ I₂ T₁ T₂ ↔ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0)) := by
  let _ : IsLocallyFiniteMeasure μ := A.locallyFinite jac
  let _ : μ.IsOpenPosMeasure := A.openPos
  let _ := realBaseSmooth B S
  let v := (CC).frame
  let w (x : X) (j : Fin (sourceDim B V)) := (I₁).J x (v x j)
  let a' := a.along v w hv hw A₀ idx P.f P.smooth maps smooth cf
  have h₁ := a.along_v v w hv hw A₀ idx P.f P.smooth maps smooth cf
  have h₂ := a.along_w v w hv hw A₀ idx P.f P.smooth maps smooth cf
  have htest (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
      (j : Fin (sourceDim B V)) :=
    inChart_tests F h c d hs ht cf ci p q idx maps i x hx
      (bundleD (B := B) (V := V) P.f x (v x j)) (a'.v i x j) (a'.w i x j)
      (by rw [show a'.v i x j = _ from h₁ i x hx j]
          exact GraphVolume.reverse_chart A₀ _ _ (maps i x hx) _)
      (by rw [show a'.w i x j = _ from h₂ i x hx j, ← (I₁).base]
          exact GraphVolume.reverse_chart A₀ _ _ (maps i x hx) _)
  let pp : F.SourcePotentials (K := I₂) (θ := T₁) (η := T₂) (H := D₁) (G := D₂)
      (metric := mGraph) hf leftDir rightDir a' := {
    left := fun i => inChart c (A₀.patch (idx i)).chart
    right := fun i => inChart d (A₀.patch (idx i)).chart
    smooth_left := inChart_first c cf ci p idx maps smooth
    smooth_right := inChart_second F d cf ci q idx maps smooth
    first := fun i x hx j => (htest i x hx j).1
    second := fun i x hx j => (htest i x hx j).2 }
  exact (CC).morphism_anomaly_localized I₂ T₁ T₂ D₁ D₂ _ μ hf
    (full_compatible F hf h c d hs ht higgs₁ higgs₂)
    (bundle_regularEnergies H G g₁ g₂ h θ η θbar ηbar hs ht cs F hf) ν pp.localized

end NonlinearBKNMorphism.Graphs.Hamiltonian
