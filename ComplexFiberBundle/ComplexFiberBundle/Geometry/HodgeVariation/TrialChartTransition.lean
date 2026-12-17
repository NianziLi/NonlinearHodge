import ComplexFiberBundle.Geometry.HodgeVariation.MarkingFromTrial
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


variable {T κ : Type*} [TopologicalSpace T] {N : ComplexBase T}
  {c : T → κ → OpenPartialHomeomorph S ℂ}
  {φ : Coord n → T} {U : Set (Coord n)} (a : Coord n → DirectDiffeo o)

def JointChange (U : Set (Coord n)) (d : Coord n → κ → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ k l (y : ℂ × Coord n), y.2 ∈ U → y.1 ∈ (d y.2 k).target →
    (d y.2 k).symm y.1 ∈ (d y.2 l).source →
    (∀ᶠ z in 𝓝 y, (d z.2 k).symm z.1 ∈ (d z.2 l).source) ∧
    (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (fun w : ℂ × Coord n => d w.2 l ((d w.2 k).symm w.1)) z) ∧
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ (fun w : ℂ × Coord n => d w.2 l ((d w.2 k).symm w.1)) z

/-- Moving markings cancel in the transition from one family frame to
another. The relative transition is holomorphic on a neighborhood of
each point of the overlap in the ambient product. -/
theorem compatible_pulled (ho : IsOpen U)
    (hc : RelativeCoordinates (X := fun _ => S) N c)
    (hp : ∀ x ∈ U, ContinuousAt φ x ∧ ∀ i, φ x ∈ (N.c i).source →
      DifferentiableAt ℂ (N.c i ∘ φ) x) :
    JointChange U (pulledCharts c φ a) := by
  intro k l y hy ht hs
  let d := pulledCharts c φ a
  have overlap (z : ℂ × Coord n) :
      (d z.2 k).symm z.1 ∈ (d z.2 l).source ↔
        (c (φ z.2) k).symm z.1 ∈ (c (φ z.2) l).source := by
    let e := motionHomeo (a z.2)
    change (e.symm ((c (φ z.2) k).symm z.1) ∈ univ ∧ e (e.symm ((c (φ z.2) k).symm z.1)) ∈ (c (φ z.2) l).source) ↔ _
    simp only [mem_univ,true_and,e.apply_symm_apply]
  have value (z : ℂ × Coord n) :
      d z.2 l ((d z.2 k).symm z.1) = c (φ z.2) l ((c (φ z.2) k).symm z.1) := by
    let e := motionHomeo (a z.2)
    change c (φ z.2) l (e (e.symm ((c (φ z.2) k).symm z.1))) = _
    rw [e.apply_symm_apply]
  have nh : ∀ᶠ z in 𝓝 y, z.2 ∈ U ∧ z.1 ∈ (c (φ z.2) k).target ∧
      (c (φ z.2) k).symm z.1 ∈ (c (φ z.2) l).source := by
    have hv : ContinuousAt (fun z : ℂ × Coord n => (φ z.2,z.1)) y :=
      ((hp y.2 hy).1.comp (x := y) (f := Prod.snd) continuousAt_snd).prodMk continuousAt_fst
    exact (continuousAt_snd.eventually (ho.eventually_mem hy)).and
      (hv.eventually ((hc.2.2.1 k l).eventually_mem ⟨ht.1,(overlap y).mp hs⟩))
  have hd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ
      (fun w : ℂ × Coord n => d w.2 l ((d w.2 k).symm w.1)) z := by
    filter_upwards [nh] with z hz
    let i := φ z.2
    have hi : φ z.2 ∈ (N.c i).source := N.mem i
    let r := fun w : ℂ × Coord n => (N.c i (φ w.2),w.1)
    have hr : DifferentiableAt ℂ r z :=
      (((hp _ hz.1).2 i hi).comp z differentiableAt_snd).prodMk differentiableAt_fst
    have a₁ := hz.2.1
    have a₂ := hz.2.2
    have eq : (N.c i).symm (r z).1 = φ z.2 := (N.c i).left_inv hi
    have ht := hc.2.2.2 i k l (r z) ((N.c i).map_source hi)
      (by rw [eq]; exact a₁) (by rw [eq]; exact a₂)
    apply (ht.comp z hr).congr_of_eventuallyEq
    have hs := ((hp _ hz.1).1.comp (x := z) (f := Prod.snd) continuousAt_snd)
    filter_upwards [hs.eventually ((N.c i).open_source.eventually_mem hi)] with w hw
    dsimp only [Function.comp_apply,r]
    change φ w.2 ∈ (N.c i).source at hw
    rw [(N.c i).left_inv hw,value]
  exact ⟨nh.mono fun z h => (overlap z).mpr h.2.2,hd.eventually_nhds.mono fun _ h =>
    NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt h,hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
