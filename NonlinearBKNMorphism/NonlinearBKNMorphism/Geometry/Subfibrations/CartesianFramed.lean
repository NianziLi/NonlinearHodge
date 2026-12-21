import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianLocalFrames
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianGenerated

/-!
# Pullback of a locally framed real Lie algebra of fields

A smooth finite-dimensional domain admits local frames on arbitrary
neighborhoods. A scalar cutoff allows the original chart-wise comoment
hypotheses to be used on each of those frames.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance locfrModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance locfrModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance locfrSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance locfrSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField GeometricData Set
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (m : FiberComoment B V P.f)

/-- Local triviality of the original family of real vector spaces of
fields. The zero-rank case is included. -/
def Framed : Prop :=
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ n : ℕ, ∃ F : (x : X) → (Fin n → ℝ) →ₗ[ℝ] TangentSpace IX x,
      (∀ w x, P.f x ∈ U → ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
        (fun z => (⟨z,F z w⟩ : TangentBundle IX X)) x) ∧
      (∀ z ∈ U, ∀ w, FiberComoment.along P.f (fun x => F x w) z ∈ m.space z) ∧
      (∀ w, (∀ x : {x : X // P.f x = s}, F x.val w = 0) → w = 0) ∧
      ∀ z ∈ U, ∀ W ∈ m.space z, ∃ w, ∀ x : {x : X // P.f x = z}, F x.val w = W x

theorem Framed.extend (h : Framed P m) :
    HasLocalFrames P m := by
  intro s
  obtain ⟨U,ho,hs,n,F,hd,hm,hi,hf⟩ := h s
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  obtain ⟨χ,hzero,hone,_⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed IS (n := ⊤)
      ho.isClosed_compl (isClosed_singleton (x := s)) (by simpa using hs)
  have hχ : ∀ᶠ z in 𝓝 s, χ z = 1 := by simpa using hone
  let G (x : X) := χ (P.f x) • F x
  have he (w : Fin n → ℝ) (z : S) :
      FiberComoment.along P.f (fun x => G x w) z =
        χ z • FiberComoment.along P.f (fun x => F x w) z := by
    funext x
    change χ (P.f x.val) • (F x.val w) = χ z • (F x.val w)
    rw [x.property]
  refine ⟨n,G,?_,?_,?_⟩
  · intro w x _
    constructor
    · by_cases hx : P.f x ∈ U
      · exact ((χ.contMDiff _).comp x (P.smooth x)).smul_section (hd w x hx)
      · have hc := (P.smooth x).continuousAt.eventually
          (hzero.filter_mono (nhds_le_nhdsSet (show P.f x ∈ Uᶜ from hx)))
        apply ((Bundle.contMDiff_zeroSection ℝ (TangentSpace IX : X → Type _)) x).congr_of_eventuallyEq
        filter_upwards [hc] with z hz
        change (⟨z,χ (P.f z) • F z w⟩ : TangentBundle IX X) = ⟨z,0⟩
        rw [hz,zero_smul]
    · rw [he]
      by_cases hx : P.f x ∈ U
      · exact (m.space _).smul_mem _ (hm _ hx w)
      · rw [hzero.self_of_nhdsSet _ hx,zero_smul]
        exact (m.space _).zero_mem
  · intro w hw
    apply hi
    intro x
    have h₀ := hw x
    change χ (P.f x.val) • F x.val w = 0 at h₀
    rwa [x.property,hχ.self_of_nhds,one_smul] at h₀
  · filter_upwards [hχ,ho.eventually_mem hs] with z hz hu
    intro W hW
    obtain ⟨w,hw⟩ := hf z hu W hW
    refine ⟨w,fun x => ?_⟩
    change χ (P.f x.val) • F x.val w = W x
    rw [x.property,hz,one_smul,hw]

theorem Framed.generated (h : Framed P m) : LocallyGenerated P p hp m :=
  generated_of_frames P p hp m (h.extend P m)

variable [PreconnectedSpace Y] (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "μ" => comoment P p m hp
local notation "φ" => pullHiggs P p hp H θ θbar
local notation "ψ" => pullConjugate P p hp H θ θbar

include hol

theorem framed_parallel (hf : Framed P m) (d : ParallelOperators g H θ θbar m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ParallelOperators (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ :=
  generated_parallel P p hp g H m (hf.generated P p hp m) θ θbar hol d

theorem framed_geometry (hf : Framed P m) {Ω : TwoForm (B × V) X}
    (d : ComomentGeometry g H θ θbar m Ω) :
    letI := atlas P p hp
    letI := manifold P p hp
    ComomentGeometry (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ (pullTwo E π₂ Ω) :=
  generated_geometry P p hp g H m (hf.generated P p hp m) θ θbar hol d

end NonlinearBKNMorphism.Subfibrations.Cartesian
