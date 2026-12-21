import NonlinearBKNMorphism.Geometry.Linearization.JetSequence
import NonlinearBKNMorphism.Geometry.Linearization.ObstructionInFrame

/-!
# Smooth jet splitting on the total space

The regularity assumption is intrinsic. Covariant differentiation of
locally smooth vertical fields preserves their smoothness. Evaluating
on the coordinate fields recovers regularity of the Christoffel symbols
and hence the smooth bundle map on the actual jet bundle.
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

namespace NonlinearBKNMorphism.Linearization.Curved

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


namespace FiberConnection

variable (N : FiberConnection P)

/-- Smoothness of the covariant derivative on the original vertical fields. -/
def Regular : Prop :=
  ∀ (x : X) (U Z : (y : X) → P.T10 y),
    SmoothComplexAt B V (fun y => (U y).val) x →
    SmoothComplexAt B V (fun y => (Z y).val) x →
    SmoothComplexAt B V (fun y => (N.cov y U (Z y)).val) x

private theorem smooth_columns {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L : E → F →L[ℂ] G} {t : E}
    (h : ∀ b, ContDiffAt ℝ ∞ (fun y => L y b) t) : ContDiffAt ℝ ∞ L t := by
  classical
  let e := Module.finBasis ℂ F
  let A := fun i => ContinuousLinearMap.smulRightL ℂ F G
    (LinearMap.toContinuousLinearMap (e.coord i))
  have eq : L = fun y => ∑ i, A i (L y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    simp only [sum_apply]
    change L y b = ∑ i, e.repr b i • L y (e i)
    simpa only [map_sum,map_smul] using (congrArg (L y) (e.sum_repr b)).symm
  rw [eq]
  exact ContDiffAt.sum fun i _ =>
    ((A i).contDiff.restrict_scalars ℝ).contDiffAt.comp t (h (e i))

theorem regular_symbol [FiniteDimensional ℂ W] (hN : N.Regular)
    (C : ProductChart P W) {p : B × W} (hp : p ∈ C.c.target) :
    ContDiffAt ℝ ∞ (N.symbol C) p := by
  apply smooth_columns
  intro a
  apply smooth_columns
  intro b
  let U := fun y => N.cov y (C.constant b) (C.constant a y)
  have hx := C.c.map_target hp
  have d := C.components_smooth U hx
    (hN _ _ _ (C.smooth_constant hx b) (C.smooth_constant hx a))
  rw [C.c.right_inv hp] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [C.c.open_target.eventually_mem hp] with q hq
  have h := C.c.map_target hq
  have he : N.symbol C (C.c (C.c.symm q)) a b = C.components U (C.c (C.c.symm q)) := by
    rw [N.symbol_eq C h,C.components_frame U h]
    rfl
  rwa [C.c.right_inv hq] at he

end FiberConnection

namespace VerticalJet
open Subfibrations
open private along from NonlinearBKNMorphism.Geometry.Linearization.VerticalJetBundle

local instance regJetDim : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
attribute [local instance] sliceAtlas fiber_manifold

local notation "J" => V × (V →L[ℂ] V)
local notation "IV" => 𝓘(ℝ,V)

variable (N : FiberConnection P)

def retraction (s : S) (p : Bundle.TotalSpace J (frames N s).core.Fiber) :
    Bundle.TotalSpace (V →L[ℂ] V) (endFrames P s).core.Fiber :=
  ⟨p.proj, (endFrames P s).identify p.proj
    (split P p.proj.val (((frames N s).identify p.proj).symm p.snd))⟩

private theorem split_in_slice (i y : {x : X // P.f x = s})
    (hi : y ∈ (FiberSlice.chart P s i).source) (a : Fiber P y.val) :
    let C := FiberSlice.adapted P s i
    endFrame C hi (split P y.val a) =
      splittingModel N C (C.d s) (FiberSlice.chart P s i y,frame N C hi a) := by
  let C := FiberSlice.adapted P s i
  have e := split_frame N C (x := y.val) hi a
  rw [show C.c y.val = (C.d s,FiberSlice.chart P s i y) from
    Prod.ext (along i hi) rfl] at e
  exact e

theorem retraction_model (i : {x : X // P.f x = s})
    (p : Bundle.TotalSpace J (frames N s).core.Fiber)
    (hi : p.proj ∈ (FiberSlice.chart P s i).source) :
    let C := FiberSlice.adapted P s i
    ((endFrames P s).core.localTriv i (retraction N s p)).2 =
      splittingModel N C (C.d s) (FiberSlice.chart P s i p.proj,
        ((frames N s).core.localTriv i p).2) := by
  let C := FiberSlice.adapted P s i
  let a := ((frames N s).identify p.proj).symm p.snd
  have h : ((frames N s).core.localTriv i p).2 = frame N C hi a := by
    have e := (frames N s).identify_local i p.proj hi a
    have eq := ((frames N s).identify p.proj).apply_symm_apply p.snd
    have d := congrArg (fun b => ((frames N s).core.localTriv i ⟨p.proj,b⟩).2) eq.symm
    exact d.trans (congrArg Prod.snd e)
  have h₁ := congrArg Prod.snd ((endFrames P s).identify_local i p.proj hi
    (split P p.proj.val a))
  have h₂ := congrArg (fun b : J =>
    splittingModel N C (C.d s) (FiberSlice.chart P s i p.proj,b)) h.symm
  exact h₁.trans ((split_in_slice N i p.proj hi a).trans h₂)

/-- The splitting is a real smooth map between total spaces of the
holomorphic bundles. -/
theorem smooth_retraction (hN : N.Regular) (s : S) :
    ContMDiff ((IV).prod 𝓘(ℝ,J)) ((IV).prod 𝓘(ℝ,V →L[ℂ] V)) ∞ (retraction N s) := by
  let _ := Graphs.realBaseSmooth V {x : X // P.f x = s}
  intro p
  let i := p.proj
  let C := FiberSlice.adapted P s i
  let e := FiberSlice.chart P s i
  have hi : i ∈ e.source := FiberSlice.mem P s i
  have h₀ : ContMDiffAt ((IV).prod 𝓘(ℝ,J)) ((IV).prod 𝓘(ℝ,J)) ∞ id p := contMDiffAt_id
  have h := Bundle.contMDiffAt_totalSpace_iff.mp h₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨h.1,?_⟩
  have he : ContMDiffAt IV IV ∞ e i :=
    (contMDiffOn_chart (I := IV) (n := ∞) (x := i)).contMDiffAt (e.open_source.mem_nhds hi)
  have hd := (he.comp p h.1).prodMk_space h.2
  have ht : (C.d s,e i) ∈ C.c.target := by
    rw [show (C.d s,e i) = C.c i.val from Prod.ext (along i hi).symm rfl]
    exact C.c.map_source hi
  have hs := splitting_smooth N C (t := C.d s)
    (p := (e i,((frames N s).core.localTriv i p).2)) (N.regular_symbol hN C ht)
  have d := ContDiffAt.comp_contMDiffAt (f := fun q : Bundle.TotalSpace J (frames N s).core.Fiber =>
    (e q.proj,((frames N s).core.localTriv i q).2)) (x := p) hs hd
  apply d.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.eventually (e.open_source.eventually_mem hi)] with q hq
  exact retraction_model N i q hq

end VerticalJet

end NonlinearBKNMorphism.Linearization.Curved
