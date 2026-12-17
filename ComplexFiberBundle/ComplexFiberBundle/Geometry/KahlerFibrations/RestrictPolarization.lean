import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedCorrespondence

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

open Classical in
/-- A local inverse of the open inclusion, defined everywhere using a point of U. -/
def retract (a : U) (y : Y) : U := if h : y ∈ U then ⟨y,h⟩ else a

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem retract_eq (a x : U) : retract a x.val = x := by
  simp [retract,x.property]

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] in
theorem retract_hol (a : U) {y : Y} (hy : y ∈ U) :
    MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (retract a) y := by
  suffices ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ (retract a) y from
    this.mdifferentiableAt (by simp)
  rw [← ContMDiffAt.subtypeVal_comp_iff U]
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds hy] with z hz
  change z ∈ U at hz
  simp [retract,hz]

/-- The same coordinate patch, regarded as a parametrization in the ambient space. -/
def up (c : Patch n U) : Patch n Y where
  dom := c.dom
  param := Subtype.val ∘ c.param
  openDom := c.openDom
  openImage := by
    rw [Set.image_comp]
    exact U.isOpen.isOpenMap_subtype_val _ c.openImage
  meas := measurable_subtype_coe.comp c.meas
  hol z hz :=
    ((contMDiff_subtype_val (I := 𝓘(ℂ,Coord n)) (n := ∞) (U := U)).mdifferentiable
      (by simp) (c.param z)).comp z (c.hol z hz)
  inverse := by
    obtain ⟨f,hf⟩ := c.inverse
    by_cases h : Nonempty U
    · obtain ⟨a⟩ := h
      refine ⟨f ∘ retract a,fun z hz => ?_⟩
      have he : retract a (c.param z).val = c.param z := retract_eq a _
      exact ⟨(congrArg f he).trans (hf z hz).1,MDifferentiableAt.comp _ (g := f)
        (f := retract a) (by rw [Function.comp_apply,he]; exact (hf z hz).2) (retract_hol a (c.param z).property)⟩
    · exact ⟨fun _ => 0,fun z _ => (h ⟨c.param z⟩).elim⟩

/-- Restrict the given line bundle using exactly the original frames. -/
def line (U : TopologicalSpace.Opens Y) (L : LineAtlas n Y ι) : LineAtlas n U ι where
  U i := Subtype.val ⁻¹' L.U i
  isOpen i := (L.isOpen i).preimage continuous_subtype_val
  cover y := L.cover y.val
  τ i j := L.τ i j ∘ Subtype.val
  nonzero i j y := L.nonzero i j y.val
  cocycle i j k y := L.cocycle i j k y.val
  hol i j c x := L.hol i j (up c) x

end Component
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
