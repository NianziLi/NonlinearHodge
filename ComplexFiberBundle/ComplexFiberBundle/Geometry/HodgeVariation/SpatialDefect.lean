import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalChartSobolev

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

variable {f g : ℂ → ℂ} {z : ℂ}

theorem spatial_smooth (hf : ContDiffAt ℝ ∞ f z) (l : List ℂ) :
    ContDiffAt ℝ ∞ (spatial l f) z := by
  induction l with
  | nil => exact hf
  | cons u l ih =>
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (spatial l f)) z := ih.fderiv_right (by simp)
    exact hd.clm_apply contDiffAt_const

theorem spatial_defect (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (hg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ g w) (l : List ℂ) (c : ℂ) :
    spatial l (fun w => c • f w - g w) z = c • spatial l f z - spatial l g z := by
  induction l generalizing z with
  | nil => rfl
  | cons u l ih =>
    have he : spatial l (fun w => c • f w - g w) =ᶠ[𝓝 z]
        (c • spatial l f - spatial l g) := by
      filter_upwards [hf.eventually_nhds,hg.eventually_nhds] with w hw hw'
      exact ih hw hw'
    have df := (spatial_smooth hf.self_of_nhds l).differentiableAt (by simp)
    have dg := (spatial_smooth hg.self_of_nhds l).differentiableAt (by simp)
    dsimp only [spatial]
    rw [he.fderiv_eq,fderiv_sub (df.const_smul c) dg,fderiv_const_smul df c]
    rfl

theorem spatial_zero (l : List ℂ) : spatial l (fun _ => (0 : ℂ)) z = 0 := by
  induction l generalizing z with
  | nil => rfl
  | cons u l ih =>
    have he : spatial l (fun _ => (0 : ℂ)) = fun _ => 0 := funext (fun _ => ih)
    simp [spatial,he]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
