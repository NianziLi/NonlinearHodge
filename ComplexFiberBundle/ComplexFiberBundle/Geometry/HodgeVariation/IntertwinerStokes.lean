import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

private theorem bar_value {f : ℂ → ℂ} {z d : ℂ} (h : ScalarBar f z d) :
    dbar f z = d := by
  obtain ⟨D,hD,hI⟩ := h
  simp only [dbar,smul_eq_mul,hD.fderiv,hI]
  rw [← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  ring

/-- The conjugates of the antiholomorphic derivatives of a scalar function
transform as coefficients of a canonical one-form. -/
theorem bar_glue (e u : ι → ℂ → ℂ)
    (he : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      e i (j.e i x) = e k (j.e k x))
    (hu : ∀ i z, z ∈ (j.e i).target → ScalarBar (e i) z (conj (u i z)))
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    u i (j.e i x) = j.jac i k x * u k (j.e k x) := by
  let g := overlap j i k
  have hz : j.e i x ∈ g.source :=
    ⟨(j.e i).map_source hi,by
      change (j.e i).symm (j.e i x) ∈ (j.e k).source
      rwa [(j.e i).left_inv hi]⟩
  have hg : g (j.e i x) = j.e k x := by
    change j.e k ((j.e i).symm (j.e i x)) = _
    rw [(j.e i).left_inv hi]
  have heq : e i =ᶠ[𝓝 (j.e i x)] e k ∘ g := by
    filter_upwards [g.open_source.mem_nhds hz] with w hw
    have h := he i k ((j.e i).symm w) ((j.e i).map_target hw.1) hw.2
    rw [(j.e i).right_inv hw.1] at h
    exact h
  have hd : DifferentiableAt ℝ (e k) (g (j.e i x)) := by
    rw [hg]
    obtain ⟨_,hf,_⟩ := hu k _ ((j.e k).map_source hk)
    exact hf.differentiableAt
  have h := dbar_congr heq
  rw [dbar_comp (overlap_diff j i k _ hz) hd,hg,
    bar_value (hu i _ ((j.e i).map_source hi)),
    bar_value (hu k _ ((j.e k).map_source hk))] at h
  change u i (j.e i x) = deriv g (j.e i x) * u k (j.e k x)
  apply (starRingEnd ℂ).injective
  rw [map_mul]
  exact h

/-- Nonnegative real divergence of the canonical one-form obtained from
a global scalar function vanishes on a compact complex curve. -/
theorem laplacian_zero [T2Space X] [CompactSpace X] (e u d : ι → ℂ → ℂ)
    (he : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      e i (j.e i x) = e k (j.e k x))
    (hu : ∀ i z, z ∈ (j.e i).target → ScalarBar (e i) z (conj (u i z)))
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (u i) z)
    (hd : ∀ i z, z ∈ (j.e i).target → ScalarBar (u i) z (d i z))
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ (d i z).re) :
    ∀ i z, z ∈ (j.e i).target → (d i z).re = 0 := by
  classical
  have hu' (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      (j.e i).target.indicator (u i) =ᶠ[𝓝 z] u i := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  let form : ScalarOneForm j := {
    coeff := fun i => (j.e i).target.indicator (u i)
    off := fun _ _ hz => indicator_of_notMem hz _
    smooth := fun i z hz => ((hs i z hz).of_le (by simp)).congr_of_eventuallyEq (hu' i z hz)
    glue := by
      intro i k x hi hk
      rw [indicator_of_mem ((j.e i).map_source hi),indicator_of_mem ((j.e k).map_source hk)]
      exact bar_glue e u he hu i k x hi hk }
  have hform (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : form.divergence i z = (d i z).re := by
    exact congrArg Complex.re ((dbar_congr (hu' i z hz)).trans (bar_value (hd i z hz)))
  intro i z hz
  rw [← hform i z hz]
  exact form.divergence_eq_zero (fun k w hw => (hform k w hw).symm ▸ hn k w hw) i z hz

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
