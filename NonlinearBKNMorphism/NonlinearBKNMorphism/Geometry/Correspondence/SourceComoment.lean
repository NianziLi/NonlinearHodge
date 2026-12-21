import NonlinearBKNMorphism.Analysis.Integration.ProjectedBalance
import NonlinearBKNMorphism.Geometry.Correspondence.GraphEnergies
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.GraphDivergence
import NonlinearBKNMorphism.Geometry.Correspondence.GraphAtlas

/-!
# Source trace from the two parallel comoments

The equations used in the anomaly calculation are independent of the
existence of a closed extension of the relative forms. All evaluations
are made before passing to the normal quotient.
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

    [FiniteDimensional ℝ B]
    (higgs₁ : ∀ x, (c x).Higgs) (higgs₂ : ∀ z, (d z).Higgs)

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "CC" => (F.unitaryChart mGraph hf)
local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "leftDir" => (fun x b => BundleDirection.inModel (Presentation.direction (c x) b) (firstModel mGraph x))
local notation "rightDir" => (fun z b => BundleDirection.inModel (Presentation.direction (d z) b) (secondModel mGraph z))
local notation "base" => bundleD (B := B) (V := V) P.f

omit [FiniteDimensional ℝ B] in
include higgs₁ higgs₂ in
theorem full_compatible :
    Frame.Compatible ((CC).coeff I₂ T₁ T₂ D₁ D₂)
      (F.fullDirection (metric := mGraph) hf leftDir rightDir) where
  theta x i := by
    let r := base x ((CC).frame x i)
    have a := (c x).field r
    have b := (d (F.map x)).field r
    rw [(c x).adapted] at a
    rw [(d (F.map x)).adapted] at b
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (congrArg (fiberCoordinates (firstModel mGraph x)) a)
      (congrArg (fiberCoordinates (secondModel mGraph (F.map x))) b)
  thetaBar x i := by
    change (CC).bMap I₂ D₁ D₂ x ((CC).frame x i) = _
    rw [GraphChart.bar_pair, shifted_anti, shifted_anti]
    let r := base x ((CC).frame x i)
    have a := (c x).conjugate_field r
    have b := (d (F.map x)).conjugate_field r
    rw [(c x).conjugate] at a
    rw [(d (F.map x)).conjugate] at b
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext (congrArg (fiberCoordinates (firstModel mGraph x)) a)
      (congrArg (fiberCoordinates (secondModel mGraph (F.map x))) b)
  preserves x i := by
    let r := base x ((CC).frame x i)
    exact Products.product_preserves (leftDir x r) (rightDir (F.map x) r)
      ((c x).preserves r) ((d (F.map x)).preserves r)
  pseudo x i := by
    let r := base x ((CC).frame x i)
    have a := (c x).pseudo_zero (higgs₁ x) r r
    have b := (d (F.map x)).pseudo_zero (higgs₂ (F.map x)) r r
    rw [(c x).adapted] at a
    rw [(d (F.map x)).adapted] at b
    exact Prod.ext a b

variable
    [MeasurableSpace X] [MeasurableSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    (D : ModelChanges A₀)
    (reg₁ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (reg₂ : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs d))
    (par₁ : ∀ x, ParallelAt c x) (par₂ : ∀ z, ParallelAt d z)


    {m : ℕ} (g : HorizontalBalance A B m (F.unitaryChart (bundleMetric H g₁ g₂ h) hf).frame
      (fun x j => (inducedJ P H).J x ((F.unitaryChart (bundleMetric H g₁ g₂ h) hf).frame x j)))
    (idx : Fin A.count → Fin A₀.count)
    (maps : ∀ i x, x ∈ (A.patch i).chart.source → P.f x ∈ (A₀.patch (idx i)).chart.source)
    (smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (A.patch i).chart.symm
      (A.patch i).chart.target)
    (first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j, g.v i x j =
      Global.D B B (A₀.patch (idx i)).chart (P.f x)
        (bundleD (B := B) (V := V) P.f x ((F.unitaryChart (bundleMetric H g₁ g₂ h) hf).frame x j)))
    (second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j, g.w i x j =
      Global.D B B (A₀.patch (idx i)).chart (P.f x)
        (Complex.I • bundleD (B := B) (V := V) P.f x ((F.unitaryChart (bundleMetric H g₁ g₂ h) hf).frame x j)))

def sourcePotentials :
    F.SourcePotentials (K := I₂) (θ := T₁) (η := T₂) (H := D₁) (G := D₂)
      (metric := mGraph) hf leftDir rightDir g := by
  have tests (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (j : Fin (sourceDim B V)) :
      D.matrix (idx i) (P.f x) (g.v i x j) = base x ((CC).frame x j) ∧
      D.matrix (idx i) (P.f x) (g.w i x j) = Complex.I • base x ((CC).frame x j) := by
    have hx' := maps i x hx
    rw [ModelChanges.matrix, Function.comp_apply, D.agrees _ _ hx',
      first i x hx j, second i x hx j]
    exact ⟨GraphVolume.reverse_chart A₀ _ _ hx' _, GraphVolume.reverse_chart A₀ _ _ hx' _⟩
  refine {
    left := fun i => kForm c (D.matrix (idx i))
    right := fun i => kForm d (D.matrix (idx i))
    smooth_left := ?_
    smooth_right := ?_
    first := ?_
    second := ?_ }
  · intro i y hy
    have hm : Set.MapsTo (A.patch i).chart.symm (A.patch i).chart.target
        (P.f ⁻¹' (A₀.patch (idx i)).chart.source) :=
      fun t ht => maps i _ ((A.patch i).chart.map_target ht)
    have h₁ := (smooth_kForm c D reg₁ (idx i)).comp
      ((smooth i).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h₁).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i y hy
    have hm : Set.MapsTo (F.map ∘ (A.patch i).chart.symm) (A.patch i).chart.target
        (Q.f ⁻¹' (A₀.patch (idx i)).chart.source) := by
      intro t ht
      rw [Set.mem_preimage, Function.comp_apply, F.over_apply]
      exact maps i _ ((A.patch i).chart.map_target ht)
    have h₂ := (smooth_kForm d D reg₂ (idx i)).comp
      ((F.smooth.comp_contMDiffOn (smooth i)).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h₂).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i x hx j
    have hx' := maps i x hx
    obtain ⟨hv, hw⟩ := tests i x hx j
    have hd := ((D.smooth_matrix (idx i)).contMDiffAt
      ((A₀.patch (idx i)).chart.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have symm := D.matrix_symmetry (idx i) _ hx' (g.v i x j)
      (g.w i x j)
    rw [hv, hw] at symm
    exact (par₁ x).chartTests hs (firstModel mGraph x) (D.matrix (idx i))
      (base x ((CC).frame x j)) _ _ hd hv hw symm
  · intro i x hx j
    have hx' := maps i x hx
    obtain ⟨hv, hw⟩ := tests i x hx j
    have hd := ((D.smooth_matrix (idx i)).contMDiffAt
      ((A₀.patch (idx i)).chart.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have symm := D.matrix_symmetry (idx i) _ hx' (g.v i x j)
      (g.w i x j)
    rw [hv, hw] at symm
    exact (par₂ (F.map x)).chartTests ht (secondModel mGraph (F.map x)) (D.matrix (idx i))
      (base x ((CC).frame x j)) (g.v i x j) (g.w i x j)
      (by rw [F.over_apply]; exact hd) (by rw [F.over_apply]; exact hv)
      (by rw [F.over_apply]; exact hw) (by rw [F.over_apply]; exact symm)



variable [OpensMeasurableSpace X] [CompactSpace X] [BorelSpace (B × V)]
    [Measure.IsAddHaarMeasure ν]

include higgs₁ higgs₂ D reg₁ reg₂ par₁ par₂ maps smooth in
/-- The integrated anomaly identity of Theorem 6.10(ii). The chart
projection and the resulting one-form are both constructed here.
The last equivalence describes the obstruction seen by the integral. -/
theorem source_anomaly
    (cs : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (jac : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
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
  let a' := a.along v w hv hw A₀ idx P.f P.smooth maps smooth hb
  have h₁ := a.along_v v w hv hw A₀ idx P.f P.smooth maps smooth hb
  have h₂ := a.along_w v w hv hw A₀ idx P.f P.smooth maps smooth hb
  have p := sourcePotentials F hf h c d hs ht D reg₁ reg₂ par₁ par₂ a' idx maps smooth
    h₁ (fun i x hx j => by
      rw [← (I₁).base]
      exact h₂ i x hx j)
  exact (CC).morphism_anomaly_localized I₂ T₁ T₂ D₁ D₂ _ μ hf
    (full_compatible F hf h c d hs ht higgs₁ higgs₂)
    (bundle_regularEnergies H G g₁ g₂ h θ η θbar ηbar hs ht cs F hf) ν p.localized

end NonlinearBKNMorphism.Graphs.Hamiltonian
