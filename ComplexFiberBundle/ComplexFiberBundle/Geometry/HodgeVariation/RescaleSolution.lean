import ComplexFiberBundle.Geometry.HodgeVariation.InteriorCauchyCorrection

noncomputable section
open Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

/-- Undo a real change of scale in the inhomogeneous Dolbeault equation
and restore the prescribed value at the centre. -/
theorem rescaleSolution {d : ℕ}
    (F : ℂ × (Fin d → ℂ) → (Fin d → ℂ)) (p : ℂ) (y : Fin d → ℂ)
    (r : ℝ) (hr : r ≠ 0) (u : ℂ → Fin d → ℂ) (hu : u 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z ∧
      ∀ i, dbar (fun w => u w i) z 1 = r • F (p + r • z,y + u z) i) :
    ∃ f : ℂ → Fin d → ℂ, f p = y ∧ ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z ∧
      ∀ i, dbar (fun w => f w i) z 1 = F (z,f z) i := by
  let q : ℂ → ℂ := fun z => r⁻¹ • (z - p)
  have hs : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have ht : Tendsto q (𝓝 p) (𝓝 0) := by
    simpa only [show q p = 0 by simp [q]] using hs.continuous.tendsto p
  refine ⟨fun z => y + u (q z), by simp [q,hu], ?_⟩
  filter_upwards [ht.eventually he] with z hz
  refine ⟨contDiffAt_const.add (hz.1.comp z hs.contDiffAt), ?_⟩
  intro i
  let a := fun w => u w i
  have ha : DifferentiableAt ℝ a (q z) :=
    differentiableAt_pi.mp (hz.1.differentiableAt (by simp)) i
  have hq : HasDerivAt q ((r⁻¹ : ℝ) : ℂ) z := by
    simpa only [q,Complex.real_smul,mul_one] using
      (((hasDerivAt_id' z).sub_const p).const_mul ((r⁻¹ : ℝ) : ℂ))
  have hd : fderiv ℂ q z 1 = r⁻¹ • (1 : ℂ) := by
    rw [Complex.real_smul,mul_one]
    exact hq.deriv
  have hx : p + r • q z = z := by
    dsimp only [q]
    rw [smul_inv_smul₀ hr,add_sub_cancel]
  have hu' : dbar a (q z) 1 = r • F (z,y + u (q z)) i := by
    have hit := hz.2 i
    rw [hx] at hit
    exact hit
  change dbar (fun w => y i + (a ∘ q) w) z 1 = F (z,y + u (q z)) i
  rw [dbar,fderiv_const_add]
  change dbar (a ∘ q) z 1 = _
  rw [dbar_comp_holomorphic ha hq.differentiableAt,hd,map_smul,hu',inv_smul_smul₀ hr]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
