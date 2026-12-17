import ComplexFiberBundle.Geometry.HodgeVariation.CompactParameterDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × ℂ → W} {b : B} {z : ℂ}


def spatial : List ℂ → (ℂ → W) → ℂ → W
  | [], g => g
  | u :: l, g => fun z => fderiv ℝ (spatial l g) z u

def row : List ℂ → (B × ℂ → W) → B × ℂ → W
  | [], g => g
  | u :: l, g => fun p => fderiv ℝ (row l g) p (0,u)

theorem spatial_congr {f g : ℂ → W} (he : f =ᶠ[𝓝 z] g) (l : List ℂ) :
    spatial l f z = spatial l g z := by
  induction l generalizing z with
  | nil => exact he.self_of_nhds
  | cons u l ih =>
    have hh : spatial l f =ᶠ[𝓝 z] spatial l g :=
      he.eventually_nhds.mono fun _ hw => ih hw
    dsimp only [spatial]
    rw [hh.fderiv_eq]

theorem row_smooth (hf : ContDiffAt ℝ ∞ f (b,z)) (l : List ℂ) :
    ContDiffAt ℝ ∞ (row l f) (b,z) := by
  induction l with
  | nil => exact hf
  | cons u l ih =>
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (row l f)) (b,z) := ih.fderiv_right (by simp)
    exact hd.clm_apply contDiffAt_const

theorem slice_deriv (hf : DifferentiableAt ℝ f (b,z)) (u : ℂ) :
    fderiv ℝ (fun w => f (b,w)) z u = fderiv ℝ f (b,z) (0,u) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) b z).prodMk (hasFDerivAt_id z)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp (f := fun w => (b,w)) z ha).fderiv u

theorem row_eq (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f (b,w)) (l : List ℂ) :
    row l f (b,z) = spatial l (fun w => f (b,w)) z := by
  induction l generalizing z with
  | nil => rfl
  | cons u l ih =>
    have hs := row_smooth hf.self_of_nhds l
    have he : (fun w => row l f (b,w)) =ᶠ[𝓝 z] spatial l (fun w => f (b,w)) :=
      hf.eventually_nhds.mono fun _ hw => ih hw
    dsimp only [row,spatial]
    rw [← he.fderiv_eq,slice_deriv (hs.differentiableAt (by simp))]

theorem second_eval (hf : ContDiffAt ℝ ∞ f (b,z)) (u v : B × ℂ) :
    fderiv ℝ (fun p => fderiv ℝ f p u) (b,z) v =
      fderiv ℝ (fderiv ℝ f) (b,z) v u := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (b,z) := hf.fderiv_right (by simp)
  have he := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u (b,z))
  rw [he.fderiv]
  simp

theorem commute (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f (b,w)) (l : List ℂ) (v : B) :
    parameter (row l f) b v z = spatial l (parameter f b v) z := by
  induction l generalizing z with
  | nil => rfl
  | cons u l ih =>
    have hs := row_smooth hf.self_of_nhds l
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (row l f)) (b,z) := hs.fderiv_right (by simp)
    have hq : DifferentiableAt ℝ (fun p => fderiv ℝ (row l f) p (v,0)) (b,z) :=
      (hd.clm_apply contDiffAt_const).differentiableAt (by simp)
    have he : parameter (row l f) b v =ᶠ[𝓝 z] spatial l (parameter f b v) :=
      hf.eventually_nhds.mono fun _ hw => ih hw
    dsimp only [spatial]
    rw [← he.fderiv_eq]
    change fderiv ℝ (fun p => fderiv ℝ (row l f) p (0,u)) (b,z) (v,0) =
      fderiv ℝ (fun w => fderiv ℝ (row l f) (b,w) (v,0)) z u
    rw [slice_deriv hq,second_eval hs,second_eval hs]
    exact (hs.isSymmSndFDerivAt (by simp)).eq _ _

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
