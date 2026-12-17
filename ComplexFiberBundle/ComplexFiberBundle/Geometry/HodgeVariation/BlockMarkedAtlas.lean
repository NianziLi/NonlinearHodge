import ComplexFiberBundle.Geometry.HodgeVariation.MarkedVerticalMap
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSections
import ComplexFiberBundle.Geometry.HodgeVariation.BlockRegularMark

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
open SurfaceMarking
variable {B : Opens W} {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold 𝓘(ℝ,Plane) ∞ S]

local notation "A" => W × Plane
local notation "X" => B × S

namespace BlockStructure

variable (F : BlockStructure B S) (C : ∀ p, F.Patch p)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Matching the central vertical tensor identifies the central fiber
biholomorphically with the prescribed marked curve. -/
theorem center_biholomorphic (b : B) {m : S ≃ₜ Y} (hY : ComplexAtlas Y)
    (hm : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ m)
    (hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ m.symm)
    (hJ : RealizesVertical (fun x => F.J x (b.val,chartAt Plane x x)) m) :
    letI := (F.charts C).fiberCharts b
    HolomorphicMap ((mark B S b).symm.trans m) ∧ HolomorphicMap ((mark B S b).symm.trans m).symm := by
  let H := F.charts C
  let _ := H.fiberCharts b
  have hs := F.charts_smooth C
  have h₀ := H.fiber_atlas b
  have h₁ := H.marking_smooth b hs
  have h₂ := H.marking_inverse b hs
  have h₃ : RealizesVertical (fun x => F.J x (b.val,chartAt Plane x x)) (mark B S b) :=
    F.marking_intertwines C b
  exact ⟨hol_of_vertical h₀ hY h₁ h₂ hm h₃ hJ,
    hol_of_vertical hY h₀ hm hi h₁ hJ h₃⟩

/-- A block family determines a relative holomorphic atlas. Its base
projection and constant marked sections are holomorphic, and its
central marking identifies the central fiber with the given curve. -/
theorem marked_atlas (b : B) {m : S ≃ₜ Y} (hY : ComplexAtlas Y)
    (hm : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ m)
    (hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ m.symm)
    (hJ : RealizesVertical (fun x => F.J x (b.val,chartAt Plane x x)) m) :
    ∃ H : RelativeCharts B S, H.Smooth ∧
      (∀ s : S, letI := H.totalCharts
                ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,W × ℂ) 1 (fun z : B => (z,s))) ∧
      (letI := H.totalCharts
       ContMDiff 𝓘(ℂ,W × ℂ) 𝓘(ℂ,W) 1 (Prod.fst : B × S → B)) ∧
      (letI := H.fiberCharts b
       HolomorphicMap ((mark B S b).symm.trans m) ∧
       HolomorphicMap ((mark B S b).symm.trans m).symm) := by
  let D : ∀ p, F.Patch p := fun p => Classical.choice (F.patch_exists p)
  exact ⟨F.charts D,F.charts_smooth D,F.constant_sections D,
    (F.charts D).projection_holomorphic,F.center_biholomorphic D b hY hm hi hJ⟩

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
