import NonlinearBKNMorphism.Examples.Morphisms.NoncompactTarget

/-!
# Two Hamiltonian rotations of the projective line

In the two affine coordinates the vector field with parameter a is
a + conjugate(a) z² and its inverted parameter is -conjugate(a).
The Hamiltonians match exactly on the overlap.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open scoped Topology Manifold ContDiff ComplexConjugate NonlinearBKNMorphism.Subexamples.Conic.Elliptic

local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)

set_option maxHeartbeats 1000000

def velocity (a z : ℂ) : ℂ := a + conj a * z^2

def moment (a z : ℂ) : ℝ := (a.im * z.re - a.re * z.im) / (1 + ‖z‖^2)

theorem moment_smooth (a : ℂ) : ContDiff ℝ ∞ (moment a) := by
  exact ((contDiff_const.mul reCLM.contDiff).sub
    (contDiff_const.mul imCLM.contDiff)).div (contDiff_const.add (contDiff_norm_sq ℂ))
      (fun z => by positivity)

theorem moment_derivative (a z v : ℂ) :
    fderiv ℝ (moment a) z v = -localFS z ![velocity a z,v] := by
  let q (t : ℝ) := z + t • v
  have hq : HasDerivAt q v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have h₁ : HasDerivAt (fun t => (q t).re) v.re 0 := reCLM.hasFDerivAt.comp_hasDerivAt _ hq
  have h₂ : HasDerivAt (fun t => (q t).im) v.im 0 := imCLM.hasFDerivAt.comp_hasDerivAt _ hq
  have hn : HasDerivAt (fun t => ‖q t‖^2) (2 * inner ℝ z v) 0 := by simpa [q] using hq.norm_sq
  have hd := ((h₁.const_mul a.im).sub (h₂.const_mul a.re)).div
    (hn.const_add 1) (by dsimp; positivity)
  have hq₀ : q 0 = z := by simp [q]
  have hf : HasFDerivAt (moment a) (fderiv ℝ (moment a) z) (q 0) :=
    hq₀.symm ▸ ((moment_smooth a).differentiable (by simp) z).hasFDerivAt
  rw [(hf.comp_hasDerivAt _ hq).unique hd, localFS_apply]
  have hin : inner ℝ z v = z.re * v.re + z.im * v.im := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    change (conj z * v).re = _
    simp
  simp only [hq₀,Pi.sub_apply,hin,velocity,fs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    sq z,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring_nf

theorem moment_inverse (a z : ℂ) (hz : z ≠ 0) :
    moment (-conj a) z⁻¹ = moment a z := by
  have h : normSq z ≠ 0 := normSq_eq_zero.not.mpr hz
  have hc : 1 + normSq z ≠ 0 := ne_of_gt (by have := normSq_nonneg z; linarith)
  simp only [moment,inv_re,inv_im,neg_re,neg_im,conj_re,conj_im,neg_neg,
    ← Complex.normSq_eq_norm_sq, map_inv₀]
  rw [show 1 + (normSq z)⁻¹ = (1 + normSq z) / normSq z by field_simp;ring]
  field_simp

def parameter (a : ℂ) : Sphere → ℂ :=
  OnePoint.rec (C := fun _ => ℂ) (-conj a) (fun _ => a)

def potential (a : ℂ) (y : Sphere) := moment (parameter a y) (chartAt ℂ y y)

theorem potential_chart (a : ℂ) (x y : Sphere) (hy : y ∈ (chartAt ℂ x).source) :
    potential a y = moment (parameter a x) (chartAt ℂ x y) := by
  induction y using OnePoint.rec with
  | infty =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact (show (OnePoint.infty : Sphere) ≠ OnePoint.infty from hy).elim rfl
  | coe z =>
    induction x using OnePoint.rec with
    | coe w => rfl
    | infty =>
      have hz : z ≠ 0 := by
        intro h
        have h' : switchChart ↑z ≠ OnePoint.infty := hy.2
        exact h' ((congrArg (fun t : ℂ => switchChart ↑t) h).trans switch_zero)
      change moment a z = moment (-conj a) (affineChart (switchChart ↑z))
      rw [affine_switch]
      exact (moment_inverse a z hz).symm

theorem potential_smooth (a : ℂ) : ContMDiff R₁ 𝓘(ℝ,ℝ) ∞ (potential a) := by
  intro x
  let c := chartAt ℂ x
  have hc : ContMDiffAt R₁ R₁ ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  apply (((moment_smooth (parameter a x)).contMDiff _).comp x hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem (mem_chart_source _ _)] with y hy
  exact potential_chart a x y hy

theorem potential_derivative (a : ℂ) (x : Sphere) (v : ℂ) :
    mfderiv R₁ 𝓘(ℝ,ℝ) (potential a) x v =
      -sphereFS x ![velocity (parameter a x) (chartAt ℂ x x),v] := by
  unfold mfderiv
  rw [ite_eq_left ((potential_smooth a x).mdifferentiableAt (by simp))]
  let c := chartAt ℂ x
  have he : potential a ∘ c.symm =ᶠ[𝓝 (c x)] moment (parameter a x) := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with z hz
    exact (potential_chart a x _ (c.map_target hz)).trans
      (congrArg (moment (parameter a x)) (c.right_inv hz))
  change fderivWithin ℝ (potential a ∘ c.symm) (Set.range (id : ℂ → ℂ)) (c x) v = _
  rw [Set.range_id, fderivWithin_univ, he.fderiv_eq]
  exact moment_derivative (parameter a x) (c x) v

/-- The upper and lower off-diagonal root fields of the projective
action, expressed in a designated affine chart. -/
def root (x : Sphere) : ℂ → ℂ :=
  OnePoint.rec (C := fun _ => ℂ → ℂ) (fun z => -(z^2)) (fun _ _ => 1) x

def opposite (x : Sphere) : ℂ → ℂ :=
  OnePoint.rec (C := fun _ => ℂ → ℂ) (fun _ => 1) (fun _ z => -(z^2)) x

theorem root_smooth (x : Sphere) : ContDiff ℂ ∞ (root x) ∧ ContDiff ℂ ∞ (opposite x) := by
  induction x using OnePoint.rec with
  | infty => exact ⟨(contDiff_id.pow 2).neg,contDiff_const⟩
  | coe z => exact ⟨contDiff_const,(contDiff_id.pow 2).neg⟩

theorem root_chart (x y : Sphere) (hy : y ∈ (chartAt ℂ x).source)
    (a b : ℂ) :
    mfderiv R₁ R₁ (chartAt ℂ x) y
      (a * root y (chartAt ℂ y y) + b * opposite y (chartAt ℂ y y)) =
      a * root x (chartAt ℂ x y) + b * opposite x (chartAt ℂ x y) := by
  have hc := ((contMDiffOn_chart (I := R₁) (n := ∞) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ (chartAt ℂ x) y) =
      fderiv ℝ (chartAt ℂ x ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := by
    unfold mfderiv
    rw [ite_eq_left hc]
    change fderivWithin ℝ (chartAt ℂ x ∘ (chartAt ℂ y).symm)
      (Set.range (id : ℂ → ℂ)) (chartAt ℂ y y) = _
    rw [Set.range_id, fderivWithin_univ]
  refine (DFunLike.congr_fun he _).trans ?_
  induction y using OnePoint.rec with
  | infty =>
    induction x using OnePoint.rec with
    | infty =>
      let c := inftyChart
      have h : c ∘ c.symm =ᶠ[𝓝 (c OnePoint.infty)] id := by
        filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source ℂ
          (OnePoint.infty : Sphere)))] with z hz using c.right_inv hz
      exact DFunLike.congr_fun (h.fderiv_eq.trans fderiv_id) _
    | coe z => exact (show (OnePoint.infty : Sphere) ≠ OnePoint.infty from hy).elim rfl
  | coe z =>
    induction x using OnePoint.rec with
    | coe w =>
      exact DFunLike.congr_fun (fderiv_id (𝕜 := ℝ) (x := z)) (a * 1 + b * -(z^2))
    | infty =>
      have hz : z ≠ 0 := by
        intro h
        have h' : switchChart ↑z ≠ OnePoint.infty := hy.2
        exact h' ((congrArg (fun t : ℂ => switchChart ↑t) h).trans switch_zero)
      change fderiv ℝ (fun t : ℂ => affineChart (switchChart ↑t)) z
        (a * 1 + b * -(z^2)) = a * -((affineChart (switchChart ↑z))^2) + b * 1
      have ht : (fun t : ℂ => affineChart (switchChart ↑t)) = fun t => t⁻¹ :=
        funext fun t => affine_switch ↑t
      rw [ht, affine_switch]
      have hd := ((hasDerivAt_id' z).inv hz).hasFDerivAt.restrictScalars ℝ
      erw [hd.fderiv]
      change (a * 1 + b * -(z^2)) * (-1 / z^2) = a * -(z⁻¹ ^ 2) + b * 1
      field_simp
      ring

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
