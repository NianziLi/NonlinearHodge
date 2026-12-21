import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateSmooth

/-!
# Smooth conjugation from sections of the vertical direct image

Smoothness of the real generators on constant coordinate axes gives a
smooth evaluation map in every moving tangent direction. Subtracting
twice its value from the given Higgs field recovers the conjugate field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


variable {θ : AlmostHiggsField P}
  {θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y} {x : X}

local instance generatorSmoothBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance generatorSmoothRank : FiniteDimensional ℝ B :=
  Module.Finite.trans (R := ℝ) ℂ B

set_option maxHeartbeats 850000

/-- The germ of the real part of the Higgs pair varies smoothly on
each constant coordinate axis of the base. -/
def SmoothGenerators (P : ComplexFiberBundleOver B V X S Y)
    (θ : AlmostHiggsField P) (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) : Prop :=
  ∀ (s : S) (b : B) (x : X), P.f x ∈ (chartAt B s).source →
    SmoothTangentAt B V (realGenerator θ θbar s b) x

theorem GeneratorSections.regular (h : GeneratorSections P θ θbar) :
    SmoothGenerators P θ θbar := by
  intro s b x hx
  obtain ⟨a,ha,_,O,hO,hxO,he⟩ := h s b x hx
  unfold SmoothTangentAt
  apply ha.1.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hxO,(P.smooth x).continuousAt.preimage_mem_nhds
    ((chartAt B s).open_source.mem_nhds hx)] with y hy hfy
  exact congrArg (fun r : P.T10 y => chartD B V x y (vr r.val)) (he y hy hfy)

namespace SmoothGenerators

private def evalAxis (θ : AlmostHiggsField P)
    (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) (s : S) (x y : X) : B →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun b := chartD B V x y (generators θ θbar s b y)
    map_add' b a := by rw [map_add, Pi.add_apply, map_add]
    map_smul' r b := by rw [map_smul, Pi.smul_apply, map_smul]; rfl }

variable (h : SmoothGenerators P θ θbar)
include h

private theorem regular_eval (s : S) (hs : P.f x ∈ (chartAt B s).source) :
    ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] E) ∞ (evalAxis θ θbar s x) x := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let T : (B →L[ℝ] E) →ₗ[ℝ] (I → E) :=
    { toFun := fun u i => u (e i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro u v he
    have h₀ : u.toLinearMap = v.toLinearMap := e.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun h₀ a
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  let u := evalAxis θ θbar s x
  have ht : ContMDiffAt IX 𝓘(ℝ,I → E) ∞ (T ∘ u) x := by
    apply contMDiffAt_pi_module_iff.mpr
    exact fun i => h s (axisCoord s (e i)) x hs
  have eq : L.toContinuousLinearMap ∘ (T ∘ u) = u := by
    funext y
    exact DFunLike.congr_fun hL (u y)
  change ContMDiffAt _ _ _ u x
  rw [← eq]
  exact (L.toContinuousLinearMap.contDiff.contMDiff _).comp x ht

theorem moving (b : X → B) (s : S) (hs : P.f x ∈ (chartAt B s).source)
    (hb : ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B s) (P.f y) (b y)) x) :
    SmoothTangentAt B V
      (fun y => (realVertical P y (Hamiltonian.intrinsic θ θbar y (b y))).val) x := by
  let e := chartAt B s
  have ce : ContMDiffOn IB IB ∞ e e.source := contMDiffOn_chart
  have ci : ContMDiffOn IB IB ∞ e.symm e.target := contMDiffOn_chart_symm
  apply ((h.regular_eval s hs).clm_apply hb).congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds hs)] with y hy
  have hc : ContMDiffAt IC IC 1 e (P.f y) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy)
  have hr := (ce.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbr : inChartD ℂ e (P.f y) (b y) = D B B e (P.f y) (b y) :=
    base_deriv_real (hc.mdifferentiableAt one_ne_zero) hr _
  have ha (v : B) : axisCoord s v = v :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := IB) (x := s)) v
  have he : baseAxis s (axisCoord s (inChartD ℂ e (P.f y) (b y))) (P.f y) = b y := by
    rw [ha,hbr]
    exact DFunLike.congr_fun (anchor_at e (P.f y) hy ce ci) (b y)
  let C (a : B) := chartD B V x y (realVertical P y (Hamiltonian.intrinsic θ θbar y a)).val
  exact congrArg C he.symm

theorem conjugate : SmoothConjugateField P θbar := by
  intro a y ha
  obtain ⟨s,hs,hb,hi⟩ := ha
  let b (z : X) := vr (a z).val
  have e (z : X) : a z = baseBar (b z) := by
    apply Subtype.ext
    obtain ⟨v,hv⟩ := (a z).property
    unfold b
    rw [← hv]
    rfl
  have h₁ : ContMDiffAt IX IB ∞ (fun z => inChartD ℂ (chartAt B s) (P.f z) (b z)) y := hb
  have h₂ : ContMDiffAt IX IB ∞
      (fun z => inChartD ℂ (chartAt B s) (P.f z) (Complex.I • b z)) y := by
    simp_rw [e] at hi
    exact hi
  have h₀ : SmoothBaseAt B V P.f (fun z => incl10 (b z)) y :=
    ⟨s,hs,h₁,by
      change ContMDiffAt IX IB ∞ (fun z => inChartD ℂ (chartAt B s) (P.f z) (-(Complex.I • b z))) y
      simp only [map_neg]
      exact h₂.neg⟩
  have ht := (θ.smooth b y h₀).1
  have hr := h.moving b s hs h₁
  have hreal : SmoothTangentAt B V (fun z => vr (θbar z (a z)).val) y := by
    unfold SmoothTangentAt at *
    apply (ht.sub (hr.add hr)).congr_of_eventuallyEq
    filter_upwards with z
    have he : θbar z (a z) = θ.field z (b z) -
        (Hamiltonian.intrinsic θ θbar z (b z) + Hamiltonian.intrinsic θ θbar z (b z)) := by
      rw [e z]
      unfold Hamiltonian.intrinsic
      module
    simp only [he,realVertical,sub_eq_add_neg,Submodule.coe_add,Submodule.coe_neg,vr_add,
      vr_neg,map_add,map_neg,Pi.add_apply]
  refine ⟨hreal,?_⟩
  let r := fun z => realVertical P z (θbar z (a z))
  have hJ := P.smooth_J r y hreal
  have hneg : SmoothTangentAt B V (fun z => -(P.J z (r z)).val) y := by
    unfold SmoothTangentAt
    simp only [map_neg]
    exact hJ.neg
  unfold SmoothTangentAt
  apply hneg.congr_of_eventuallyEq
  filter_upwards with z
  obtain ⟨u,hu⟩ := (θbar z (a z)).property
  have hv : r z = u := Subtype.ext (by change vr (θbar z (a z)).val = _; rw [hu]; rfl)
  rw [hv,hu]
  rfl

end SmoothGenerators

/-- Smoothness of the conjugate field is automatic for the direct-image
section form of the real generators. -/
theorem GeneratorSections.smooth (h : GeneratorSections P θ θbar) :
    SmoothConjugateField P θbar :=
  h.regular.conjugate
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
