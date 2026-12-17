import ComplexFiberBundle.Geometry.HodgeVariation.OrientedMotion

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

namespace Embeddings
variable (T : M.Embeddings)

theorem include_preserves (b : T.base) (hb : M.PreservesAreaSign b.val) {p : SurfaceMarking.Plane → X}
    (hp : ContMDiffAt 𝓘(ℝ,SurfaceMarking.Plane) 𝓘(ℝ,ℂ) ∞ p 0) :
    PositiveGerm complexFrames (fun z => T.includeFiber b (p z)) ↔
      PositiveGerm complexFrames p := by
  let i := M.pick (p 0)
  let d := D.d (M.index i)
  have hx : p 0 ∈ d.inner (1/4) := M.incl i (M.pick_mem (p 0))
  obtain ⟨hd,he⟩ := positive_largeCoordinate d hp hx.1
  change 0 < frameArea (fun z => T.fiberChart i b (T.includeFiber b (p z))) ↔ _
  have eg : (fun z => T.fiberChart i b (T.includeFiber b (p z))) =
      M.gauge i b.val ∘ (d.e ∘ p) := funext fun z => T.fiber_formula i b (p z)
  rw [eg]
  exact (gauge_positive i hb hd hx.2).trans he

variable [CompleteSpace B] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {m : S ≃ₜ X}

def marking (m : S ≃ₜ X) (b : T.base) := m.trans (T.includeFiber b)

theorem direct_marking (hm : DirectMark o m) (b : T.base) (hb : M.PreservesAreaSign b.val) :
    DirectMark o (T.marking m b) := by
  refine ⟨(T.include_smooth b).comp hm.smooth,
    hm.inverse.comp (T.include_inverse_smooth b),?_⟩
  intro p hp
  exact (T.include_preserves b hb ((hm.smooth _).comp 0 hp)).trans (hm.preserves p hp)

omit [CompleteSpace B] [ChartedSpace SurfaceMarking.Plane S] in
theorem continuous_marking (m : S ≃ₜ X) :
    Continuous (fun z : T.base × S => (T.marking m z.1 z.2).val) :=
  continuous_fst.prodMk (m.continuous.comp continuous_snd)

omit [CompleteSpace B] [ChartedSpace SurfaceMarking.Plane S] in
theorem marking_inverse (m : S ≃ₜ X) (b : T.base) (s : S) :
    m.symm (T.marking m b s).val.2 = s := m.symm_apply_apply _

/-- The local deformation after shrinking to a ball. Its complex atlas is the moving
atlas, and its marked curves are precisely the fibers of the first projection. -/
theorem marked_deformation [Fintype κ] (hm : DirectMark o m) :
    ∃ R : M.Embeddings, R.e = T.e ∧ R.V ⊆ T.V ∧ PathConnectedSpace R.base ∧
      (letI := R.totalCharts
       IsManifold 𝓘(ℂ,B × ℂ) 1 (R.base × X) ∧
       ContMDiff 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B) 1 R.projection) ∧
      (∀ b, ComplexAtlas (Fiber R.projection b)) ∧
      (∀ b, DirectMark o (R.marking m b)) ∧
      Continuous (fun z : R.base × S => (R.marking m z.1 z.2).val) ∧
      Continuous (fun z : R.base × X => m.symm z.2) ∧
      (∀ b s, m.symm (R.marking m b s).val.2 = s) ∧
      MovingCharts (R.curveFamily m) ∧
      HolomorphicMap (R.includeFiber R.origin) ∧
      HolomorphicMap (R.includeFiber R.origin).symm := by
  obtain ⟨R,he,hs,hp,ha⟩ := T.small_ball
  exact ⟨R,he,hs,hp,⟨R.total_manifold,R.projection_holomorphic⟩,
    R.fiber_analytic,fun b => R.direct_marking hm b (ha b),R.continuous_marking m,
    m.symm.continuous.comp continuous_snd,R.marking_inverse m,R.moving_charts m,
    R.central_forward,R.central_inverse⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
