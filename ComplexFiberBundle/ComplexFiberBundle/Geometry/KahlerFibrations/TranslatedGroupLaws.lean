import ComplexFiberBundle.Geometry.KahlerFibrations.IdentityChartOverlap

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : OpenPartialHomeomorph G V) (h1 : 1 ∈ e.source) (h0 : e 1 = 0)

namespace IdentityCoordinates

def inverseCoord (z : V) := e (e.symm z)⁻¹
def conjugateCoord (a : G) (z : V) := e (a * e.symm z * a⁻¹)

include h1 h0 in
omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] [NormedSpace ℂ V] in
theorem origin : e.symm 0 = 1 ∧ Tendsto e.symm (𝓝 0) (𝓝 1) := by
  rw [← h0]
  have h := (e.continuousAt_symm (e.map_source h1)).tendsto
  rw [e.left_inv h1] at h
  exact ⟨e.left_inv h1,h⟩

include h1 h0 in
omit [FiniteDimensional ℂ V] in
/-- In left-translated coordinates, multiplication near (a,b) needs
only conjugation by b⁻¹ and the product at the identity. -/
theorem product_at (hm : AnalyticAt ℂ (productCoord e) (0,0))
    (hc : ∀ g, AnalyticAt ℂ (conjugateCoord e g) 0) (a b : G) :
    AnalyticAt ℂ (fun p : V × V =>
      e ((a * b)⁻¹ * (a * e.symm p.1 * (b * e.symm p.2)))) (0,0) := by
  obtain ⟨he,ht⟩ := origin e h1 h0
  let C := fun p : V × V => conjugateCoord e b⁻¹ p.1
  have hC : AnalyticAt ℂ C (0,0) := (hc b⁻¹).comp_of_eq (f := fun z : V × V => z.1) analyticAt_fst rfl
  have hC0 : C (0,0) = 0 := by simp only [C,conjugateCoord,he,mul_one,mul_inv_cancel,h0]
  have h : Tendsto (fun p : V × V => b⁻¹ * e.symm p.1 * b) (𝓝 (0,0)) (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := b⁻¹)).mul
      (ht.comp (continuous_fst.tendsto ((0,0) : V × V)))).mul (tendsto_const_nhds (x := b))
    simpa only [Function.comp_apply,mul_one,inv_mul_cancel] using h
  apply (hm.comp_of_eq (hC.prod analyticAt_snd) (Prod.ext hC0 rfl)).congr
  filter_upwards [h.eventually (e.eventually_left_inverse h1)] with p hp
  change e (e.symm (e (b⁻¹ * e.symm p.1 * (b⁻¹)⁻¹)) * e.symm p.2) = _
  rw [inv_inv,hp]
  simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

include h1 h0 in
omit [FiniteDimensional ℂ V] in
/-- The inverse based at a is conjugation by a after inversion at one. -/
theorem inverse_at (hi : AnalyticAt ℂ (inverseCoord e) 0)
    (hc : ∀ g, AnalyticAt ℂ (conjugateCoord e g) 0) (a : G) :
    AnalyticAt ℂ (fun z : V => e ((a⁻¹)⁻¹ * (a * e.symm z)⁻¹)) 0 := by
  obtain ⟨he,ht⟩ := origin e h1 h0
  have h0' : inverseCoord e 0 = 0 := by simp only [inverseCoord,he,inv_one,h0]
  have h : Tendsto (fun z : V => (e.symm z)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [inv_one] using ht.inv
  apply ((hc a).comp_of_eq hi h0').congr
  filter_upwards [h.eventually (e.eventually_left_inverse h1)] with z hz
  simp only [Function.comp_apply,conjugateCoord,inverseCoord,hz,mul_inv_rev,inv_inv,mul_assoc]

end IdentityCoordinates
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
