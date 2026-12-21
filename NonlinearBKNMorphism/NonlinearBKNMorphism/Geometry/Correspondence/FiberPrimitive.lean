import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianStability

/-! Transport of primitives along maps into a level set. This works on noncompact fibers. -/


noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance exactParamBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance exactParamBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance exactParamBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance exactParamMeasV : MeasurableSpace V := borel V
local instance exactParamMeasY : MeasurableSpace Y := borel Y
local instance exactParamBorelV : BorelSpace V := ⟨rfl⟩
local instance exactParamBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

open SmoothMorphism Transgression MetricTensor

local notation "E₀" => B × V
local notation "IX" => 𝓘(ℝ,B × V)


variable {s : S} {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace Z] [ChartedSpace U Z]

open Set

/-- The inverse of the chosen trivialization is smooth on any smooth parametrization of a level set. -/
theorem fiberCoordinate (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (q : Z → {x : X // P.f x = s})
    (hq : ContMDiff 𝓘(ℝ,U) IX ∞ (fun z => (q z).val)) :
    ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,V) ∞ ((RealFiber.slice P g H s).e.symm ∘ q) := by
  let e := (P.locallyTrivial s).choose_spec.choose
  have h := (P.locallyTrivial s).choose_spec.choose_spec
  intro z
  have hx : (q z).val ∈ e.source := by
    rw [h.2.source_eq,mem_preimage,(q z).property]
    exact h.1
  change ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,V) ∞ ((fun x : X => (e x).2) ∘ (fun t => (q t).val)) z
  exact ((RelativeCover.smooth_second h.2).contMDiffAt
    (e.open_source.mem_nhds hx)).comp z (hq z)

/-- A Hamiltonian primitive pulls back along every smooth map into the fiber, with
no integrability or finite-volume condition. -/
theorem exactDomain_pull {ξ : {x : X // P.f x = s} → B × V}
    (h : ξ ∈ exactDomain P g H s) (q : Z → {x : X // P.f x = s})
    (hq : ContMDiff 𝓘(ℝ,U) IX ∞ (fun z => (q z).val)) :
    ∃ f : Z → ℝ, MDifferentiable 𝓘(ℝ,U) 𝓘(ℝ,ℝ) f ∧ ∀ z v,
      D U ℝ f z v = -val (connectionTwo g H) (q z).val
        ![ξ (q z), D U (B × V) (fun t => (q t).val) z v] := by
  obtain ⟨_,f,hf,he⟩ := h
  let F := RealFiber.slice P g H s
  let k := F.e.symm ∘ q
  have hk : MDifferentiable 𝓘(ℝ,U) 𝓘(ℝ,V) k :=
    (fiberCoordinate g H q hq).mdifferentiable (by simp)
  have eq (z : Z) : F.e (k z) = q z := F.e.apply_symm_apply (q z)
  have ec : F.incl ∘ k = fun t => (q t).val := funext fun t => congrArg Subtype.val (eq t)
  refine ⟨f ∘ k,hf.comp hk,?_⟩
  intro z v
  have hd : D U (B × V) (fun t => (q t).val) z v =
      D V (B × V) F.incl (k z) (D U V k z v) := by
    have hz : MDifferentiableAt 𝓘(ℝ,V) IX F.incl (k z) :=
      (F.smooth _).mdifferentiableAt (by simp)
    exact DFunLike.congr_fun (ec ▸ mfderiv_comp z hz (hk z) :
      D U (B × V) (fun t => (q t).val) z =
      (D V (B × V) F.incl (k z)).comp (D U V k z)) v
  refine (DFunLike.congr_fun (mfderiv_comp z (hf _) (hk z)) v).trans ?_
  change D V ℝ f (k z) (D U V k z v) = _
  rw [he, SymplecticSlice.contraction_eval,hd]
  change -val (connectionTwo g H) (F.e (k z)).val
    ![ξ (F.e (k z)), D V (B × V) F.incl (k z) (D U V k z v)] = _
  rw [eq]

end NonlinearBKNMorphism.Graphs.Hamiltonian
