import NonlinearBKNMorphism.Geometry.Linearization.VerticalJetChange
import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSlice

/-!
# Holomorphic vertical jet bundle

Work on the actual fiber of the given projection. The first and second
derivatives of transitions in fiber coordinates are holomorphic. The
vertical jet frames consequently give a holomorphic vector bundle. The
first jet of the original contraction is a holomorphic section on that
fiber, even if the reference connection is not holomorphic.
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

namespace NonlinearBKNMorphism.Linearization.Curved.VerticalJet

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

local notation "J" => V × (V →L[ℂ] V)
local notation "End" => Module.End ℂ

open Subfibrations NonlinearHodge.PaperGeometry
open private FiberSlice.transition from NonlinearBKNMorphism.Geometry.Subfibrations.FiberSlice
open private slice_regular from NonlinearBKNMorphism.Geometry.Linearization.VerticalJetChange

private theorem columns {𝕜 E F G M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → F →L[𝕜] G} {x : M}
    (h : ∀ a, ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G) ∞ (fun y => f y a) x) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F →L[𝕜] G) ∞ f x := by
  classical
  let e := Module.finBasis 𝕜 F
  let A := fun i => ContinuousLinearMap.smulRightL 𝕜 F G
    (LinearMap.toContinuousLinearMap (e.coord i))
  have eq : f = fun y => ∑ i, A i (f y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    simp only [sum_apply]
    change f y b = ∑ i, e.repr b i • f y (e i)
    simpa only [map_sum,map_smul] using (congrArg (f y) (e.sum_repr b)).symm
  rw [eq]
  generalize (Finset.univ : Finset (Fin (Module.finrank 𝕜 F))) = I
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiffAt_const
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((A i).contDiff.contDiffAt.comp_contMDiffAt (h (e i))).add ih

local instance sliceComplexRank : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance sliceAtlas (P : ComplexFiberBundleOver B V X S Y) (s : S) :
    ChartedSpace V {x : X // P.f x = s} := FiberSlice.atlas P s

local notation "F" => {x : X // P.f x = s}
local notation "IV" => 𝓘(ℂ,V)
local notation "A" => FiberSlice.adapted P s
local notation "E" => FiberSlice.chart P s

/-- The atlas on the actual fiber has holomorphic transitions of all orders. -/
theorem fiber_manifold (P : ComplexFiberBundleOver B V X S Y) (s : S) :
    IsManifold IV ∞ {x : X // P.f x = s} := by
  let _ := FiniteDimensional.completeSpace ℂ V
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have h := ((FiberSlice.chart P s i).symm.trans (FiberSlice.chart P s j)).open_source
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex h
    (fun _ hz => (FiberSlice.transition P s i j hz).2.differentiableWithinAt)).mono fun _ hz => hz.1

attribute [local instance] fiber_manifold

variable (N : FiberConnection P) (i j : {x : X // P.f x = s}) {y : {x : X // P.f x = s}}

private theorem along (hi : y ∈ (E i).source) :
    ((A i).c y.val).1 = (A i).d s :=
  ((A i).over _ hi).2.trans (congrArg (A i).d y.property)

private theorem slice_map (hi : y ∈ (E i).source) :
    ContMDiffAt IV IV ∞ (E i) y :=
  (contMDiffOn_chart (I := IV) (n := ∞) (x := i)).contMDiffAt ((E i).open_source.mem_nhds hi)

private theorem derivatives (hi : y ∈ (E i).source) (hj : y ∈ (E j).source) :
    ContMDiffAt IV 𝓘(ℂ,V →L[ℂ] V) ∞ (fun z : F => first (A i) (A j) z.val) y ∧
    ContMDiffAt IV 𝓘(ℂ,V →L[ℂ] V →L[ℂ] V) ∞ (fun z : F => second (A i) (A j) z.val) y := by
  let K := (A i).transition (A j)
  let k := fun v => K ((A i).d s,v)
  have d : ContDiffAt ℂ ∞ k (E i y) := by
    unfold k
    rw [← along i hi]
    exact slice_regular ((A i).transition_near (A j) hi hj)
  have hd := d.fderiv_right (m := ∞) (by simp)
  have h := slice_map i hi
  constructor
  · apply (hd.comp_contMDiffAt h).congr_of_eventuallyEq
    filter_upwards [(E i).open_source.eventually_mem hi] with z hz
    unfold first verticalD
    rw [along i hz]
    rfl
  · apply ((hd.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt h).congr_of_eventuallyEq
    filter_upwards [(E i).open_source.eventually_mem hi] with z hz
    unfold second
    rw [along i hz]
    rfl

theorem change_holomorphic (hi : y ∈ (E i).source) (hj : y ∈ (E j).source) :
    ContMDiffAt IV 𝓘(ℂ,J →L[ℂ] J) ∞
      (fun z : F => change N (A i) (A j) z.val) y := by
  have h₁ := derivatives i j hi hj
  have h₂ := (derivatives j i hj hi).1
  have h₃ := ((E i).open_source.eventually_mem hi).and ((E j).open_source.eventually_mem hj)
  apply columns
  intro w
  have hfst : ContMDiffAt IV IV ∞
      (fun z : F => (change N (A i) (A j) z.val w).1) y := by
    apply (h₁.1.clm_apply (contMDiffAt_const (c := w.1))).congr_of_eventuallyEq
    filter_upwards [h₃] with z hz
    exact (change_apply N (A i) (A j) hz.1 hz.2 w).1
  have hsnd : ContMDiffAt IV 𝓘(ℂ,V →L[ℂ] V) ∞
      (fun z : F => (change N (A i) (A j) z.val w).2) y := by
    apply columns
    intro a
    have hb := h₂.clm_apply (contMDiffAt_const (c := a))
    have h := h₁.1.clm_apply (w.2.contDiff.contDiffAt.comp_contMDiffAt hb)
    have h' := (h₁.2.clm_apply (contMDiffAt_const (c := w.1))).clm_apply hb
    apply (h.add h').congr_of_eventuallyEq
    filter_upwards [h₃] with z hz
    exact (change_apply N (A i) (A j) hz.1 hz.2 w).2 a
  exact hfst.prodMk_space hsnd

def frames (s : S) : ComplexFrames V (fun x : {x : X // P.f x = s} => Fiber P x.val) J where
  source i := (FiberSlice.chart P s i).source
  isOpen i := (FiberSlice.chart P s i).open_source
  mem i := FiberSlice.mem P s i
  frame i _ hi := frame N (FiberSlice.adapted P s i) hi
  change i j x := change N (FiberSlice.adapted P s i) (FiberSlice.adapted P s j) x.val
  reads i j _ hi hj := change_read N (FiberSlice.adapted P s i) (FiberSlice.adapted P s j) hi hj
  regular i j _ hi hj := change_holomorphic N i j hi hj

theorem holomorphic_bundle (s : S) : ContMDiffVectorBundle ∞ J (frames N s).core.Fiber IV :=
  (frames N s).holomorphic_bundle

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
