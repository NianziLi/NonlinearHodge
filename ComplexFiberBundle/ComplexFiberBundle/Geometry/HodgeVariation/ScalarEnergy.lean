import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

private theorem dbar_conjugate {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dbar (fun w => conj (g w)) z = conj (deriv g z) := by
  have hd := Complex.conjCLE.hasFDerivAt.comp z
    (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change dbar (Complex.conjCLE ∘ g) z = _
  rw [dbar,hd.fderiv]
  change (2 : ℂ)⁻¹ * (conj (1 * deriv g z) + Complex.I *
    conj (Complex.I * deriv g z)) = _
  rw [one_mul,map_mul,Complex.conj_I,← mul_assoc,mul_neg,Complex.I_mul_I]
  ring

/-- The real divergence of the canonical coefficient of the local
potential is precisely the nonnegative square of its derivative. -/
theorem scalar_energy {g h : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h U) {z : ℂ} (hz : z ∈ U) :
    let a := fun w => conj (g w) * deriv g w - deriv h w
    ContDiffAt ℝ 1 a z ∧ (dbar a z).re = ‖deriv g z‖ ^ 2 := by
  have hg' := hg.deriv ho
  have hh' := hh.deriv ho
  have cg : ContDiffAt ℝ 1 g z := ((hg.analyticOnNhd ho z hz).contDiffAt).restrict_scalars ℝ
  have dg : ContDiffAt ℝ 1 (deriv g) z :=
    ((hg'.analyticOnNhd ho z hz).contDiffAt).restrict_scalars ℝ
  have dh : ContDiffAt ℝ 1 (deriv h) z :=
    ((hh'.analyticOnNhd ho z hz).contDiffAt).restrict_scalars ℝ
  have cc : ContDiffAt ℝ 1 (fun w => conj (g w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z cg
  refine ⟨(cc.mul dg).sub dh,?_⟩
  have gn := hg'.differentiableAt (ho.mem_nhds hz)
  have hn := hh'.differentiableAt (ho.mem_nhds hz)
  have cn := cc.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (fun w => conj (g w) * deriv g w) z := cn.mul (gn.restrictScalars ℝ)
  rw [dbar_sub hu (hn.restrictScalars ℝ),
    dbar_mul cn (gn.restrictScalars ℝ),dbar_hol gn,dbar_hol hn,
    dbar_conjugate (hg.differentiableAt (ho.mem_nhds hz)),mul_zero,add_zero,sub_zero,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
