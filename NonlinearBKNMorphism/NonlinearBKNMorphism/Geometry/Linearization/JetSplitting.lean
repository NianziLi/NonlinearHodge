import NonlinearBKNMorphism.Geometry.Linearization.VerticalJetBundle

/-!
# Holomorphic jet sections and smooth splittings

The actual first jet of a vertical field is holomorphic over the fiber.
A connection with smooth Christoffel symbols gives a smooth splitting
of the jet sequence. Its value on that jet is the linearized Higgs field.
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
open private slice_regular from NonlinearBKNMorphism.Geometry.Linearization.VerticalJetChange
open private columns along slice_map derivatives from NonlinearBKNMorphism.Geometry.Linearization.VerticalJetBundle

local instance jetSplitDim : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
attribute [local instance] sliceAtlas fiber_manifold

local notation "F" => {x : X // P.f x = s}
local notation "IV" => 𝓘(ℂ,V)
local notation "A" => FiberSlice.adapted P s
local notation "E" => FiberSlice.chart P s

variable (N : FiberConnection P) (i j : {x : X // P.f x = s}) {y : {x : X // P.f x = s}}

/-- Coordinate formula for the jet section. The derivative is taken
in the actual holomorphic fiber variable. -/
theorem section_read (hθ : RelativeField θ) (hi : y ∈ (E i).source) (a : B) :
    let C := A i
    let t := C.d s
    let hs : s ∈ C.d.source := by
      have hs := (C.over _ hi).1
      rwa [y.property] at hs
    let f := fun z => C.higgsLocal θ (C.baseFrame hs a) (t,z)
    ((frames N s).core.localTriv i
      ⟨y,(frames N s).identify y (ofHiggs N θ y.val a)⟩).2 =
        (f (E i y), fderiv ℂ f (E i y)) := by
  let C := A i
  have hs : s ∈ C.d.source := by
    have hs := (C.over _ hi).1
    rwa [y.property] at hs
  have h := frame_ofHiggs N C hθ (x := y.val) hi (C.baseFrame hs a)
  have he : C.argument (C.baseFrame hs a) (P.f y.val) = a := by
    rw [y.property,C.argument_center]
  rw [he] at h
  have hz : C.c y.val = (C.d s,E i y) := Prod.ext (along i hi) rfl
  rw [hz] at h
  rw [(frames N s).identify_local i y hi]
  exact h

def sectionJet (θ : AlmostHiggsField P) (s : S) (a : B) (y : {x : X // P.f x = s}) :
    (frames N s).core.Fiber y := (frames N s).identify y (ofHiggs N θ y.val a)

/-- The jet is a genuine holomorphic section of the constructed bundle. -/
theorem holomorphic_section (hθ : RelativeField θ) (s : S) (a : B) :
    ContMDiff IV ((IV).prod 𝓘(ℂ,J)) ∞
      (fun y => Bundle.TotalSpace.mk' J y (sectionJet N θ s a y)) := by
  intro i
  rw [Bundle.contMDiffAt_section_iff]
  let C := FiberSlice.adapted P s i
  let e := FiberSlice.chart P s i
  have hi : i ∈ e.source := FiberSlice.mem P s i
  have ht : s ∈ C.d.source := by
    have h := (C.over _ hi).1
    rwa [i.property] at h
  let b := C.baseFrame ht a
  let f := fun z => C.higgsLocal θ b (C.d s,z)
  have hv : ∀ᶠ p in 𝓝 (C.c i.val), RelativeAt (C.higgsLocal θ b) p := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source hi)] with p hp
    have h := C.higgs_relative hθ (C.c.map_target hp) b
    rwa [C.c.right_inv hp] at h
  rw [show C.c i.val = (C.d s,e i) from Prod.ext (along i hi) rfl] at hv
  have d : ContDiffAt ℂ ∞ f (e i) := slice_regular hv
  have d' := d.prodMk (d.fderiv_right (m := ∞) (by simp))
  apply (d'.comp_contMDiffAt (slice_map i hi)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hi] with y hy
  exact section_read N i hθ hy a

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
