import ComplexFiberBundle.Geometry.HodgeVariation.MarkedVerticalReading
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceLabel
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
open Filter Set
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

open ComplexFiberBundle.Geometry.HodgeVariation
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ U : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z} {c : δ → OpenPartialHomeomorph S ℂ}


variable {M₀ W₀ B₀ : Type*} [Zero W₀] [TopologicalSpace W₀]
    [ChartedSpace SurfaceMarking.Plane S] [T2Space S] [CompactSpace S]
    {o : SurfaceOrientation S} {g : ℕ}
    {b : B₀ → δ → OpenPartialHomeomorph S ℂ} {b₀ : B₀}
    {f : U → FixedTensor ι E Z}
    {Y : U → Space F (X := fun _ => S) (V := fun _ => Q) (fun _ => B) b H e}
    {v : W₀ → Subtype (stablePair B (b b₀) H e F)}
    {X : W₀ → Fiber F B (b b₀) H e}

/-- On the central level the change of marking given by the classifier
works even if the original label used a different representative of
the same isotopy class. -/
theorem ctw_level_labels (hc : InCurveCharts.Regular (b b₀)) (hg : HasGenus S g)
    (h₂ : 2 ≤ g) (M : SliceMotion j U) (a : U → DirectDiffeo o)
    (ha : ∀ᶠ y in 𝓝 0, M.α y = (MarkedAtlas.surfaceHomeo (a y)).symm ∧
      isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
      CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo (a y)) (b (Y y).1)) A (f y)
        (Y y).2.val)
    (π : U → M₀) {w : U → W₀} {s : W₀ → U} (hw : Tendsto w (𝓝 0) (𝓝 0))
    (hs : ∀ᶠ y in 𝓝 0, π y = π 0 → s (w y) = y)
    (hY : ∀ᶠ t in 𝓝 0, Y (s t) = ⟨b₀,X t⟩)
    (hv : ∀ t, Quot.mk _ (v t) = (X t).val) :
    ∀ᶠ y in 𝓝 0, π y = π 0 → ∃ a : S ≃ₜ S, M.α y = a.symm ∧
      Labels a A (f y) (Quot.mk _ (v (w y))) := by
  filter_upwards [ha,hs,hw.eventually hY] with y h₁ h₂' h₃
  intro hy
  obtain ⟨hm,hi,hl⟩ := h₁
  refine ⟨MarkedAtlas.surfaceHomeo (a y),hm,?_⟩
  rw [h₂' hy] at h₃
  rw [h₃] at hl
  rw [hv]
  exact (ctwLabel_iff hc hg h₂ hi).mp hl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
