import ComplexFiberBundle.Geometry.HodgeVariation.ChernVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartan
import ComplexFiberBundle.Geometry.HarmonicMetrics.CompactCurveVelocities
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultGroupCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section
variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

omit [IsTopologicalGroup G] in
theorem centered_product_speed (hg : ComplexSemisimple H e) {f g : ℝ → G}
    {x y : Z} (hf : f 0 = 1) (hg₀ : g 0 = 1)
    (hfc : ContinuousAt f 0) (hgc : ContinuousAt g 0)
    (hfx : HasDerivAt (fun t => H.c e (f t)) x 0)
    (hgy : HasDerivAt (fun t => H.c e (g t)) y 0) :
    HasDerivAt (fun t => H.c e (f t * g t)) (x+y) 0 := by
  have h := (chartProduct_derivative hg).restrictScalars ℝ
  rw [← hf] at h
  have h' := hfx.prodMk hgy
  have h₀ : (H.c e (f 0),H.c e (g 0)) = (H.c e (f 0),H.c e (f 0)) := by rw [hf,hg₀]
  rw [← h₀] at h
  apply (h.comp_hasDerivAt (0:ℝ) h').congr_of_eventuallyEq
  filter_upwards [hfc.eventually ((H.c e).open_source.eventually_mem
    (show f 0 ∈ (H.c e).source by rw [hf]; exact hg.identityChart)),
    hgc.eventually ((H.c e).open_source.eventually_mem
    (show g 0 ∈ (H.c e).source by rw [hg₀]; exact hg.identityChart))] with t h₁ h₂
  simp only [Function.comp_apply,chartProduct,(H.c e).left_inv h₁,(H.c e).left_inv h₂]

theorem centered_inverse_speed (hg : ComplexSemisimple H e) {f : ℝ → G}
    {x : Z} (hf : f 0 = 1) (hfc : ContinuousAt f 0)
    (hfx : HasDerivAt (fun t => H.c e (f t)) x 0) :
    HasDerivAt (fun t => H.c e (f t)⁻¹) (-x) 0 := by
  have hu := hg.identityChart
  have h := (hg.inv e e _ ((H.c e).map_source hu) (by
    rw [(H.c e).left_inv hu,inv_one]; exact hu)).restrictScalars ℝ
  rw [← hf] at h
  have hi : DifferentiableAt ℝ (fun t => H.c e (f t)⁻¹) 0 := by
    apply (h.comp (f := fun t => H.c e (f t)) (0:ℝ) hfx.differentiableAt).congr_of_eventuallyEq
    filter_upwards [hfc.eventually ((H.c e).open_source.eventually_mem
      (show f 0 ∈ (H.c e).source by rw [hf]; exact hu))] with t ht
    simp only [Function.comp_apply,(H.c e).left_inv ht]
  let g := fun t => (f t)⁻¹
  have hj := centered_product_speed hg hf (g := g) (by simp [g,hf]) hfc hfc.inv hfx hi.hasDerivAt
  have h₀ := hj.unique (show HasDerivAt (fun t => H.c e (f t * g t)) 0 0 by
    simpa only [g,mul_inv_cancel] using hasDerivAt_const (0:ℝ) (H.c e 1))
  exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h₀)) ▸ hi.hasDerivAt

theorem centered_conjugate_speed (hg : ComplexSemisimple H e) (g : G) {f : ℝ → G}
    {x : Z} (hf : f 0 = 1) (hfc : ContinuousAt f 0)
    (hfx : HasDerivAt (fun t => H.c e (f t)) x 0) :
    HasDerivAt (fun t => H.c e (g * f t * g⁻¹)) (adjointAt H e g x) 0 := by
  have h := (hg.conjugate_derivative g).restrictScalars ℝ
  rw [← hf] at h
  apply (h.comp_hasDerivAt (0:ℝ) hfx).congr_of_eventuallyEq
  filter_upwards [hfc.eventually ((H.c e).open_source.eventually_mem
    (show f 0 ∈ (H.c e).source by rw [hf]; exact hg.identityChart))] with t ht
  simp only [Function.comp_apply,conjugateChart,(H.c e).left_inv ht]

theorem quotient_speed (hg : ComplexSemisimple H e) {f g : ℝ → G} {c : G}
    {x y : Z} (hf : f 0 = c) (hg₀ : g 0 = c)
    (hfc : ContinuousAt f 0) (hgc : ContinuousAt g 0)
    (hfx : HasDerivAt (fun t => H.c e (f t * c⁻¹)) x 0)
    (hgy : HasDerivAt (fun t => H.c e (g t * c⁻¹)) y 0) :
    HasDerivAt (fun t => H.c e ((g t)⁻¹ * f t)) (adjointAt H e c⁻¹ (x-y)) 0 := by
  let F := fun t => f t * c⁻¹
  let B := fun t => g t * c⁻¹
  have hF : ContinuousAt F 0 := hfc.mul continuousAt_const
  have hB : ContinuousAt B 0 := hgc.mul continuousAt_const
  have hBi := centered_inverse_speed hg (f := B) (by simp [B,hg₀]) hB hgy
  have hmeet := centered_product_speed hg (f := fun t => (B t)⁻¹) (g := F)
    (by simp [B,hg₀]) (by simp [F,hf]) hB.inv hF hBi hfx
  have ht := centered_conjugate_speed hg c⁻¹ (f := fun t => (B t)⁻¹ * F t)
    (by simp [B,F,hg₀,hf]) (hB.inv.mul hF) hmeet
  rw [add_comm (-y),← sub_eq_add_neg] at ht
  simpa only [B,F,mul_inv_rev,inv_inv,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,
    mul_one,one_mul] using ht

end

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

theorem velocity_skew (σ : Cartan L K) {f : ℝ → G} {x : Coord d}
    (hf : f 0 = 1) (hfc : ContinuousAt f 0) (hk : ∀ᶠ t in 𝓝 0, f t ∈ K)
    (hfx : HasDerivAt (fun t => (H₀).c 1 (f t)) x 0) :
    σ.adjoint x = -x := by
  classical
  let M := LieCharts.ofComplex e L
  let := M.charts
  let := M.analytic
  let := M.countable
  let := M.regular
  obtain ⟨W,hw,hv⟩ := NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.velocitySubspace
    M.manifold K σ.1
  let g : ℝ → G := fun t => if f t ∈ K then f t else 1
  have he : g =ᶠ[𝓝 0] f := hk.mono fun t ht => ite_eq_left ht
  have hx : Cartan.real L K x := by
    apply (hw x).mp
    apply hv g (he.self_of_nhds.trans hf) (hfc.congr he.symm) (by
      intro t
      unfold g
      split
      · assumption
      · exact K.one_mem)
    exact hfx.congr_of_eventuallyEq (he.fun_comp ((H₀).c 1))
  have hz : Cartan.real L K 0 := (hw 0).mp W.zero_mem
  simpa using σ.adjoint_apply hx hz

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
