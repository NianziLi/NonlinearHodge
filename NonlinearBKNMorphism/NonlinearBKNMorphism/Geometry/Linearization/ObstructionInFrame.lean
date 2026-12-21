import NonlinearBKNMorphism.Geometry.Linearization.HiggsObstruction
import NonlinearBKNMorphism.Geometry.Linearization.HiggsFromCover
import NonlinearBKNMorphism.Geometry.Linearization.IntrinsicHiggsJet

/-!
# The obstruction in a holomorphic frame of the actual pullback

An integrable Higgs tensor provides the required holomorphic coefficient,
and vanishing of the Dolbeault derivative of the section provides a
holomorphic graph. The matrix below represents the intrinsic covariant
derivative of the vertical field, including when the field has no zero.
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

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved NonlinearHodge.PaperGeometry

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "IT" => 𝓘(ℂ,B × V)
local instance obstructionFinite : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)


variable (i : X)

/-- Only the holomorphic section equation is needed at the point. -/
theorem graph_hol_of_dbar (hs : s ∈ (C.product hC i).domain u)
    (hu : Sections.dbar P u D s = 0) :
    let c := C.product hC i
    DifferentiableAt ℂ (c.localGraph u) (c.d s) := by
  let c := C.product hC i
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero
    ((c.graph_smooth hs).differentiableAt (by simp))
  apply ContinuousLinearMap.ext
  intro b
  have h := c.dbar_read D hs b
  change c.frame (x := u.map s) hs (Sections.dbar P u D s (baseBar (c.argument b s))) =
    delta false (c.localGraph u) (c.d s) b -
      dbarCoefficient P D c.d.symm c.g c.c.symm b (c.point u s) at h
  rw [hu,LinearMap.zero_apply,map_zero,C.canonical hC i (c.in_target hs) b,sub_zero] at h
  exact h.symm

theorem contracted_holomorphic (hθ : (realHiggs P θ).Integrable C.toCover)
    (hs : s ∈ (C.product hC i).domain u) (b : B) :
    let c := C.product hC i
    ContDiffAt ℂ 2 (c.higgsLocal θ b) (c.point u s) := by
  let c := C.product hC i
  have hf := (C.holomorphic hC i hθ (c.in_target hs)).clm_apply
    (contDiffAt_const (c := b))
  apply hf.congr_of_eventuallyEq
  filter_upwards [c.c.open_target.mem_nhds (c.in_target hs)] with y hy
  exact (c.higgs_local_eq θ hy b).trans (C.expression hC i hy b).symm

variable (N : FiberConnection P)

def jetMatrix (θ : AlmostHiggsField P) (u : SmoothSection B V P.f)
    (b : B) : B → V →L[ℂ] V :=
  let c := C.product hC i
  linearHiggs (N.symbol c) (c.higgsLocal θ b) (c.localGraph u)

theorem jetMatrix_read (hr : RelativeField θ) (hs : s ∈ (C.product hC i).domain u)
    (b : B) (v : P.T10 (u.map s)) :
    let c := C.product hC i
    c.frame (x := u.map s) hs (N.higgsJet θ (u.map s) (c.argument b s) v) =
      C.jetMatrix hC i N θ u b (c.d s) (c.frame (x := u.map s) hs v) :=
  N.jet_section hr (C.product hC i) hs b v

/-- The local antiholomorphic derivative of the actual linearization.
No hypothesis that the Higgs field vanishes on the section is used. -/
theorem jetMatrix_obstruction (hθ : (realHiggs P θ).Integrable C.toCover)
    (hs : s ∈ (C.product hC i).domain u) (hu : Sections.dbar P u D s = 0)
    (hN : let c := C.product hC i
          DifferentiableAt ℝ (N.symbol c) (c.point u s)) (b : B) (a : V) (d : B) :
    let c := C.product hC i
    delta false (fun t => C.jetMatrix hC i N θ u b t a) (c.d s) d =
      higgsObstruction (N.symbol c) (c.higgsLocal θ b) (c.localGraph u) (c.d s) a d :=
  linearHiggs_obstruction (C.contracted_holomorphic hC i hθ hs b)
    (C.graph_hol_of_dbar hC i hs hu) hN a d

theorem jetMatrix_holomorphic_iff (hθ : (realHiggs P θ).Integrable C.toCover)
    (hs : s ∈ (C.product hC i).domain u) (hu : Sections.dbar P u D s = 0)
    (hN : let c := C.product hC i
          DifferentiableAt ℝ (N.symbol c) (c.point u s)) (b : B) :
    let c := C.product hC i
    DifferentiableAt ℂ (C.jetMatrix hC i N θ u b) (c.d s) ↔ ∀ a d,
      higgsObstruction (N.symbol c) (c.higgsLocal θ b) (c.localGraph u) (c.d s) a d = 0 :=
  linearHiggs_holomorphic_iff (C.contracted_holomorphic hC i hθ hs b)
    (C.graph_hol_of_dbar hC i hs hu) hN

end NonlinearBKNMorphism.Graphs.BaseCover
