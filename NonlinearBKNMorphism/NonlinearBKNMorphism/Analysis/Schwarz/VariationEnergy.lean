import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# The energy of a holomorphic variation

For a holomorphic disc and a holomorphic tangent vector above it,
the real Laplacian of the squared length is computed in a normal
holomorphic frame. No second derivative of the variation enters
the answer.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter
open scoped Topology ContDiff

def complexLaplacian (f : ℂ → ℝ) : ℝ :=
  deriv (deriv (fun s : ℝ => f (s : ℂ))) 0 +
  deriv (deriv (fun s : ℝ => f ((s : ℂ) * I))) 0

theorem complexLaplacian_congr {f g : ℂ → ℝ} (h : f =ᶠ[𝓝 0] g) :
    complexLaplacian f = complexLaplacian g := by
  have hr : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ))
  have hi : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝 0) (𝓝 0) := by
    simpa using hr.mul_const I
  exact congrArg₂ (· + ·) ((h.comp_tendsto hr).deriv.deriv_eq)
    ((h.comp_tendsto hi).deriv.deriv_eq)

private theorem second_axis {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (a : ℂ) :
    deriv (deriv (fun s : ℝ => f ((s : ℂ) * a))) 0 = second f 0 a := by
  let l := fun s : ℝ => (s : ℂ) * a
  have h (s : ℝ) : HasDerivAt l a s := by
    simpa [l] using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const a
  have h0 : l 0 = 0 := by simp [l]
  have he : deriv (fun s : ℝ => f (l s)) =ᶠ[𝓝 0] dir f a ∘ l := by
    have ht : Tendsto l (𝓝 0) (𝓝 0) := h0 ▸ (h 0).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht'
    exact ((ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (h t)).deriv
  have hd : DifferentiableAt ℝ (dir f a) (l 0) := by
    rw [h0]
    exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  change deriv (deriv (fun s : ℝ => f (l s))) 0 = _
  rw [he.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt 0 (h 0)).deriv, h0]
  rfl

theorem complexLaplacian_eq {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    complexLaplacian f = second f 0 1 + second f 0 I := by
  rw [complexLaplacian, second_axis hf I, ← second_axis hf 1]
  simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem dir_one {u : ℂ → V} (hu : DifferentiableAt ℂ u 0) :
    dir u 1 0 = deriv u 0 := by
  rw [dir, (hu.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem complexLaplacian_energy {u a : ℂ → V} {G : V → V →L[ℝ] V}
    (hu : ContDiffAt ℂ 2 u 0) (ha : ContDiffAt ℂ 2 a 0) (hg : NormalAt G (u 0)) :
    complexLaplacian (fun z => (inner ℂ (G (u z) (a z)) (a z)).re) =
      4 * ‖deriv a 0‖ ^ 2 + 2 * fiberTerm G (u 0) (deriv u 0) (a 0) := by
  let m : Metric Unit V (0 : ℂ) :=
    { u := u
      a := fun _ => a
      G := G
      H := fun _ _ _ => 1
      hol := hu
      sectionHol := fun _ => ha
      smooth := fun _ _ => contDiffAt_const
      value := fun _ => rfl
      orthogonal := fun j k h => (h (Subsingleton.elim j k)).elim
      flat := by intros; simp
      normal := hg }
  have he : (fun z => (inner ℂ (G (u z) (a z)) (a z)).re) = m.size := by
    funext z
    simp [Metric.size, m, entry]
  rw [he, complexLaplacian_eq m.smooth_size]
  have ht := m.trace_size 1
  have hz (a : ℂ) : second (fun _ : ℂ => (1 : ℂ)) 0 a = 0 := by
    have he : dir (fun _ : ℂ => (1 : ℂ)) a = fun _ => 0 := by funext x; simp [dir]
    rw [second, he]; simp [dir]
  have hp : plane (fun _ : ℂ => 1) 0 1 = 0 := by rw [plane, hz, hz]; simp
  change (second m.size 0 1 + second m.size 0 (I • (1 : ℂ))) / 2 =
      (∑ _ : Unit, ∑ _ : Unit, (plane (fun _ => 1) 0 1 * inner ℂ (a 0) (a 0)).re) +
      (∑ _ : Unit, (2 * ‖dir a 1 0‖ ^ 2 + fiberTerm G (u 0) (dir u 1 0) (a 0))) at ht
  simp only [smul_eq_mul, mul_one, hp, zero_mul, zero_re, Fintype.sum_unique,
    zero_add, dir_one (ha.differentiableAt (by simp)),
    dir_one (hu.differentiableAt (by simp))] at ht
  linarith

end NonlinearBKNMorphism.ChernLu.Normal
