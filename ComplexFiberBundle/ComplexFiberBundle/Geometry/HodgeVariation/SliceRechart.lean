import ComplexFiberBundle.Geometry.HodgeVariation.StandardRealCharts

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

/-- It is enough to check the sign of the smooth differential in any
pair of holomorphic local coordinates at a point and its image. -/
theorem direct_in_charts (m : X ≃ₜ Y) (x : X)
    (a : OpenPartialHomeomorph X ℂ) (b : OpenPartialHomeomorph Y ℂ)
    (ha : x ∈ a.source) (hb : m x ∈ b.source)
    (h₁ : DirectAt (real a ∘ (real (chartAt ℂ x)).symm) (real (chartAt ℂ x) x))
    (h₂ : DirectAt (real (chartAt ℂ (m x)) ∘ (real b).symm) (real b (m x)))
    (h : DirectAt (real b ∘ m ∘ (real a).symm) (real a x)) :
    DirectAt (expression m x) (real (chartAt ℂ x) x) := by
  let u := real (chartAt ℂ x)
  let v := real (chartAt ℂ (m x))
  let i := real a
  let j := real b
  have hu : x ∈ u.source := mem_chart_source ℂ x
  have hi : x ∈ i.source := ha
  have hj : m x ∈ j.source := hb
  have hd : DirectAt (j ∘ m ∘ i.symm) ((i ∘ u.symm) (u x)) := by
    rw [Function.comp_apply,u.left_inv hu]
    exact h
  have he : DirectAt (v ∘ j.symm) (((j ∘ m ∘ i.symm) ∘ (i ∘ u.symm)) (u x)) := by
    simp only [Function.comp_apply,u.left_inv hu,i.left_inv hi]
    exact h₂
  apply (he.comp (hd.comp h₁)).congr
  have hr : ContinuousAt u.symm (u x) := u.continuousAt_symm (u.map_source hu)
  have hi' : u.symm (u x) ∈ i.source := by rw [u.left_inv hu]; exact hi
  have hj' : m (u.symm (u x)) ∈ j.source := by rw [u.left_inv hu]; exact hj
  filter_upwards [hr (i.open_source.mem_nhds hi'),
    (m.continuous.continuousAt.comp hr) (j.open_source.mem_nhds hj')] with z hz hz'
  change v (m (u.symm z)) = v (j.symm (j (m (i.symm (i (u.symm z))))))
  change m (u.symm z) ∈ j.source at hz'
  rw [i.left_inv hz,j.left_inv hz']

section
variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : Set (B × H)}
  {A : Set (Slice M)} {r : ℝ}

/-- Restrict ambient smoothness to the actual central fiber of a radial chart.
The ambient locus need not be open. -/
theorem smooth_slice (T : ProductChart A r) {b : B} (hb : b ∈ Metric.ball 0 r)
    (a : Slice M) {x : H} (hx : a.Rep 0 x) (hy : a.Rep b (T.F (b,x))) :
    ContDiffAt ℝ ∞ (fun z => a.k (T.F (b,a.g (0,z)))) (a.k x) := by
  let D := {z : Plane | ((0:B),z) ∈ a.U}
  have ho : IsOpen D := a.op.preimage (continuous_const.prodMk continuous_id)
  have hg : ContDiffOn ℝ ∞ (fun z : Plane => a.g (0,z)) D :=
    a.cg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => hz)
  have hs : ContDiffOn ℝ ∞ (fun z : Plane => T.F (b,a.g (0,z))) D :=
    T.smooth.comp (contDiffOn_const.prodMk hg)
      (fun z hz => ⟨hb,a.lands (0,z) hz⟩)
  have hk : ContDiffAt ℝ ∞ a.k (T.F (b,a.g (0,a.k x))) := by
    rw [hx.2,← hy.2]
    exact a.ck _ hy.1
  exact hk.comp (f := fun z : Plane => T.F (b,a.g (0,z))) (a.k x) (hs.contDiffAt (ho.mem_nhds hx.1))

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
