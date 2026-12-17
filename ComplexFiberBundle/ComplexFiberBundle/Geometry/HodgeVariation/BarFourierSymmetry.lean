import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarL2
import ComplexFiberBundle.Geometry.HodgeVariation.BarTest

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open FourierTransform
open scoped RealInnerProductSpace

private theorem conjugate_fourier (u : ℂ → ℂ) (w : ℂ) :
    𝓕 (fun z => conj (u z)) w = conj (𝓕 u (-w)) := by
  rw [fourier_wave,fourier_wave,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change wave w z * conj (u z) = conj (wave (-w) z * u z)
  rw [map_mul]
  congr 1
  simp [wave,Real.fourierChar_apply,← Complex.exp_conj,map_ofNat]
  congr 1
  ring

private theorem norm_conjugate {u : ℂ → ℂ} (h : MemLp u 2 volume) :
    lpNorm (fun z => conj (u z)) 2 volume = lpNorm u 2 volume := by
  have h' : AEStronglyMeasurable (fun z => conj (u z)) volume :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  rw [← lpNorm_norm h']
  simpa only [norm_conj] using lpNorm_norm h.aestronglyMeasurable 2

theorem BarTest.fourier_bar {u : ℂ → ℂ} (h : BarTest univ u) (w : ℂ) :
    𝓕 (dbar u) w = (Real.pi : ℂ) * I * w * 𝓕 u w := by
  exact (WeakBar.of_smooth h.smooth).fourier
    (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
    (h.bar.smooth.continuous.integrable_of_hasCompactSupport h.bar.compact)
    h.compact h.bar.compact w

/-- The two complex first derivatives have equal global L² norm on smooth
compactly supported functions on the plane. -/
theorem BarTest.norm_conjugate_bar {u : ℂ → ℂ} (h : BarTest univ u) :
    lpNorm (dbar (fun z => conj (u z))) 2 volume = lpNorm (dbar u) 2 volume := by
  suffices ∀ v : ℂ → ℂ, BarTest univ v →
      lpNorm (dbar (fun z => conj (v z))) 2 volume ≤ lpNorm (dbar v) 2 volume by
    exact le_antisymm (this u h) (by simpa using this _ h.conjugate)
  intro v hv
  have h₁ := hv.conjugate.bar
  have h₂ := hv.bar.conjugate
  have hm : MemLp (dbar v) 2 volume :=
    hv.bar.smooth.continuous.memLp_of_hasCompactSupport hv.bar.compact
  rw [← norm_conjugate hm]
  refine le_trans (lpNorm_le_of_fourier
    (h₁.smooth.continuous.memLp_of_hasCompactSupport h₁.compact)
    (h₂.smooth.continuous.memLp_of_hasCompactSupport h₂.compact)
    (h₁.smooth.continuous.integrable_of_hasCompactSupport h₁.compact)
    (h₂.smooth.continuous.integrable_of_hasCompactSupport h₂.compact) (C := 1) ?_) (one_mul _).le
  intro w
  rw [hv.conjugate.fourier_bar,conjugate_fourier,conjugate_fourier,hv.fourier_bar]
  simp only [norm_mul,norm_conj,norm_neg,one_mul,le_refl]

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
