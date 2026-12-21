import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume
import NonlinearBKNMorphism.Geometry.Correspondence.GlobalGraph
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Correspondence.SectionForms

/-!
# Hamiltonian data for integration on the graph

Both systems of Hamiltonians use the same change of base coordinates.
Its second derivative contributes the same scalar to the two jets in
each factor. Their difference therefore depends only on the original
comoment and its covariant derivative.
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
    (J : GraphVolume.Adapted A g P.f k
      (fun i => Global.plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))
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

/-- Both representatives are obtained by evaluating the original
one-forms on the same two tangent vectors in the fixed base model. -/
def graphPotentials :
    F.GraphPotentials (metric := mGraph) hf leftData rightData b
      (F.graphBalance (metric := mGraph) hf b leftData rightData J smooth₁ smooth₂ closed₁ closed₂) := by
  have tests (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (j : Fin a) :
      D.matrix (J.idx i) (P.f x) (g.v (J.idx i) (P.f x) j) = b (P.f x) j ∧
      D.matrix (J.idx i) (P.f x) (g.w (J.idx i) (P.f x) j) = Complex.I • b (P.f x) j := by
    have hx' := J.maps i x hx
    rw [ModelChanges.matrix, Function.comp_apply, D.agrees _ _ hx',
      ← J.first i x hx j, ← J.second i x hx j]
    exact ⟨GraphVolume.reverse_chart A₀ _ _ hx' _, GraphVolume.reverse_chart A₀ _ _ hx' _⟩
  refine {
    left := fun i => kForm c (D.matrix (J.idx i))
    right := fun i => kForm d (D.matrix (J.idx i))
    smooth_left := ?_
    smooth_right := ?_
    first := ?_
    second := ?_ }
  · intro i y hy
    have hm : Set.MapsTo (A.patch i).chart.symm (A.patch i).chart.target
        (P.f ⁻¹' (A₀.patch (J.idx i)).chart.source) :=
      fun t ht => J.maps i _ ((A.patch i).chart.map_target ht)
    have h₁ := (smooth_kForm c D reg₁ (J.idx i)).comp
      ((J.smooth i).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h₁).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i y hy
    have hm : Set.MapsTo (F.map ∘ (A.patch i).chart.symm) (A.patch i).chart.target
        (Q.f ⁻¹' (A₀.patch (J.idx i)).chart.source) := by
      intro t ht
      rw [Set.mem_preimage, Function.comp_apply, F.over_apply]
      exact J.maps i _ ((A.patch i).chart.map_target ht)
    have h₂ := (smooth_kForm d D reg₂ (J.idx i)).comp
      ((F.smooth.comp_contMDiffOn (J.smooth i)).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h₂).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i x hx j
    have hx' := J.maps i x hx
    obtain ⟨hv, hw⟩ := tests i x hx j
    have hd := ((D.smooth_matrix (J.idx i)).contMDiffAt
      ((A₀.patch (J.idx i)).chart.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have symm := D.matrix_symmetry (J.idx i) _ hx' (g.v (J.idx i) (P.f x) j)
      (g.w (J.idx i) (P.f x) j)
    rw [hv, hw] at symm
    exact (par₁ x).chartTests hs (firstModel mGraph x) (D.matrix (J.idx i))
      (b (P.f x) j) _ _ hd hv hw symm
  · intro i x hx j
    have hx' := J.maps i x hx
    obtain ⟨hv, hw⟩ := tests i x hx j
    have hd := ((D.smooth_matrix (J.idx i)).contMDiffAt
      ((A₀.patch (J.idx i)).chart.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have symm := D.matrix_symmetry (J.idx i) _ hx' (g.v (J.idx i) (P.f x) j)
      (g.w (J.idx i) (P.f x) j)
    rw [hv, hw] at symm
    exact (par₂ (F.map x)).chartTests ht (secondModel mGraph (F.map x)) (D.matrix (J.idx i))
      (b (P.f x) j) (g.v (J.idx i) (P.f x) j) (g.w (J.idx i) (P.f x) j)
      (by rw [F.over_apply]; exact hd) (by rw [F.over_apply]; exact hv)
      (by rw [F.over_apply]; exact hw) (by rw [F.over_apply]; exact symm)

include J smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂ in
/-- Integration data on the graph from two parallel comoments and
the two original closed extensions. -/
theorem graph_horizontal_data :
    F.HorizontalData (metric := mGraph) hf leftData rightData b ν :=
  ⟨μ, A, A₀.dim, F.graphBalance (metric := mGraph) hf b leftData rightData J
    smooth₁ smooth₂ closed₁ closed₂,
    ⟨graphPotentials F hf h c d hs ht corr₁ corr₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ b
      J smooth₁ smooth₂ closed₁ closed₂ D reg₁ reg₂ par₁ par₂⟩⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
