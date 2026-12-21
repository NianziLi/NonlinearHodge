import NonlinearBKNMorphism.Geometry.Correspondence.StableAxes
import NonlinearBKNMorphism.Geometry.Correspondence.MorphismAll

/-!
# Theorem 6.10(i) for Hermitian sources

The two smooth corrections are determined before the morphism is selected.
The degree formula works on a compact Hermitian source without
closedness of the penultimate power of its fundamental form.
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

universe u v v' w z z' j j'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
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
    [NormedAddCommGroup R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : DegreeCharts.{u,v,w,z,j} g₁ H θ θbar R)
    (d : DegreeCharts.{u,v',w,z',j'} g₂ G η ηbar T)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    [MeasurableSpace X] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)


local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X]
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

local notation "μ" => sourceVolume H h cont


set_option maxHeartbeats 1000000
namespace DegreeCharts

include smooth₁ smooth₂ closed₁ closed₂ ind₁ ind₂ in
/-- The first identity uses Assumption 4.2(i), (ii) and (iv). -/
theorem energy [ConnectedSpace Y] [ConnectedSpace U] :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c.presentation Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d.presentation Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  let _ := realBaseSmooth B S
  have l₁ := (relativeLaw_iff ind₁).mp c.vertical
  have l₂ := (relativeLaw_iff ind₂).mp d.vertical
  by_cases hn : 0 < sourceDim B V
  · exact morphism_wedge_degree h c.presentation d.presentation c.conjugate d.conjugate
      ind₁ ind₂ c.flat c.higgs d.flat d.higgs smooth₁ smooth₂ closed₁ closed₂ cont
      (FiberComoment.smooth_along c.action.represents l₁)
      (FiberComoment.smooth_along d.action.represents l₂)
      (FiberComoment.curvature_hamiltonian c.action.represents l₁)
      (FiberComoment.curvature_hamiltonian d.action.represents l₂) hn
  have hz := Nat.eq_zero_of_not_pos hn
  have o₁ := fun x b v hv => ind₁.orthogonal x b ⟨v,hv⟩
  have o₂ := fun x b v hv => ind₂.orthogonal x b ⟨v,hv⟩
  obtain ⟨w₁,⟨hw₁,he₁⟩,u₁⟩ :=
    bundle_minimal_of_comoment (P := P) c.action.represents l₁ smooth₁ closed₁ o₁
  obtain ⟨w₂,⟨hw₂,he₂⟩,u₂⟩ :=
    bundle_minimal_of_comoment (P := Q) d.action.represents l₂ smooth₂ closed₂ o₂
  refine ⟨(w₁,w₂),⟨⟨hw₁,he₁⟩,⟨hw₂,he₂⟩,?_⟩,?_⟩
  · intro F hf
    dsimp only
    let C := F.unitaryChart mGraph hf
    have e := C.energies_empty I₂ T₁ T₂ D₁ D₂ hz
    have e₁ : Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) = fun _ => 0 :=
      funext fun x => (e x).1
    have e₂ : Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) = fun _ => 0 :=
      funext fun x => (e x).2.1
    have hd := C.wedgeDegree_empty (F.unitaryChart_isUnitaryFor mGraph hf)
      (continuous_sourceMetric H h cont) hz I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic w₁) (basic w₂)
    rw [e₁,e₂,integral_zero,hd]
    exact ⟨by simp,fun _ => rfl,
      fun _ => ⟨le_rfl,fun _ => rfl,fun _ => F.flat_empty hz D₁ D₂⟩⟩
  · intro z hz'
    exact Prod.ext (u₁ z.1 hz'.1) (u₂ z.2 hz'.2.1)

end DegreeCharts

end NonlinearBKNMorphism.Graphs.Hamiltonian
