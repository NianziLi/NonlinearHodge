import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStabilizerTransport
import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinMatrixConnectionAtlas

/-! # Structure group and adjoint fibers of the global flat transport -/

noncomputable section

open Set CategoryTheory Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι M A : Type u} [TopologicalSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {cover : TransportCover ι M}

namespace MatrixConnectionAtlas

variable (atlas : MatrixConnectionAtlas E cover A) (R : SmoothUnitRepresentation A W) (w : W)

/-- A radial frame for a stabilizer Lie algebra-valued connection
takes values in the stabilizer group. -/
theorem frame_mem_structureGroup
    (lie : ∀ i x, x ∈ (atlas.chart i).target → ∀ v, atlas.connection i x v ∈ R.stabilizerLie w)
    (i : ι) (x : M) (hx : x ∈ cover.domain i) :
    atlas.frame i x ∈ R.stabilizer w := by
  have hx' : atlas.chart i x ∈ (atlas.chart i).target := by
    apply (atlas.chart i).map_source
    rwa [atlas.source_eq]
  let o := atlas.center i
  let v := atlas.chart i x - o
  let a := radialCoefficient (atlas.connection i) o v
  have mem (t : Time) : a t ∈ R.stabilizerLie w := by
    have inside : o + t.val • v ∈ (atlas.chart i).target := by
      simpa only [AffineMap.lineMap_apply_module', add_comm o] using
        (atlas.convex i).lineMap_mem (atlas.center_mem i) hx' t.property
    exact (R.stabilizerLie w).neg_mem (lie i _ inside v)
  have hold := R.solution_mem_stabilizer a mem endTime
  change R.action (↑(isUnit_solution a endTime).unit : A) w = w at hold
  rw [IsUnit.unit_spec] at hold
  change R.action (atlas.frame i x : A) w = w
  rw [atlas.frame_val]
  exact hold

/-- If the ordinary transitions lie in the stabilizer group and the
local connection forms are Lie algebra-valued, the global flat
transport takes values in the same structure group. -/
theorem transport_mem_structureGroup
    (lie : ∀ i x, x ∈ (atlas.chart i).target → ∀ v, atlas.connection i x v ∈ R.stabilizerLie w)
    (change : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
      atlas.change i j x ∈ R.stabilizer w)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    atlas.transport f ∈ R.stabilizer w := by
  let H := R.stabilizer w
  have parallel (i j : ι) (x : M) (hi : x ∈ cover.domain i) (hj : x ∈ cover.domain j) :
      atlas.parallelAtlas.transition i j x ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem (atlas.frame_mem_structureGroup R w lie j x hj))
      (change i j x hi hj)) (atlas.frame_mem_structureGroup R w lie i x hi)
  have mid := atlas.parallelAtlas.transport_mem_subgroup H parallel f
  exact H.mul_mem (H.mul_mem (atlas.frame_mem_structureGroup R w lie _
    _ (cover.mem_domain y.as)) mid)
    (H.inv_mem (atlas.frame_mem_structureGroup R w lie _ _ (cover.mem_domain x.as)))

namespace FixedFrameFamily

variable {family : ℝ → MatrixConnectionAtlas E cover A}
  (data : FixedFrameFamily family) (R : SmoothUnitRepresentation A W) (w : W)
  (lie : ∀ s i x, x ∈ ((family s).chart i).target → ∀ v,
    (family s).connection i x v ∈ R.stabilizerLie w)
  (change : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
    (family 0).change i j x ∈ R.stabilizer w)

include data lie change in
theorem transport_mem_structureGroup (s : ℝ) {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    (family s).transport f ∈ R.stabilizer w :=
  (family s).transport_mem_structureGroup R w (lie s)
    (fun i j x hi hj => by rw [data.change_eq s i j x hi hj]; exact change i j x hi hj) f

include lie change in
/-- The right-translated variation is Lie algebra-valued on every
arrow of the global fundamental groupoid. -/
theorem rightTranslated_variation_mem {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    data.transportVariation.variation f *
      (↑(data.transportVariation.transport f)⁻¹ : A) ∈ R.stabilizerLie w := by
  apply R.rightDerivative_mem_stabilizerLie
    (MatrixConnectionAtlas.hasDerivAt_transportVariation family data.differentiableFrame
      data.differentiableChange f)
  exact Eventually.of_forall fun s => data.transport_mem_structureGroup R w lie change s f

include lie change in
/-- The global transport preserves the infinitesimal stabilizer under
the adjoint action. -/
theorem conjugate_transport_mem {x y : FundamentalGroupoid M} (f : x ⟶ y)
    {a : A} (ha : a ∈ R.stabilizerLie w) :
    (data.transportVariation.transport f : A) * a *
      (↑(data.transportVariation.transport f)⁻¹ : A) ∈ R.stabilizerLie w :=
  R.conjugate_mem_stabilizerLie (data.transport_mem_structureGroup R w lie change 0 f) ha

end FixedFrameFamily
end MatrixConnectionAtlas

end NonlinearHodge.PaperGeometry.RelativeHolonomy
