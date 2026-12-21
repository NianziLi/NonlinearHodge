import NonlinearBKNMorphism.Cohomology.Sections.LinePrimitive

/-!
# Independence of the local Chern curvature

On the overlap of two holomorphic frames the logarithmic derivative
of the scalar transition function changes the connection form. Its
exterior differential vanishes on every smooth real plot.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Filter Topology Coupling.Global
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]

local notation "R" => 𝓘(ℝ,B)

private theorem difference_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → ℂ} {A B : E → E →L[ℝ] ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0)
    (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x)
    (h : ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ f y z + f y * A y z = f y * B y z) (v w : E) :
    fderiv ℝ A x v w - fderiv ℝ A x w v = fderiv ℝ B x v w - fderiv ℝ B x w v := by
  let C := fun y => A y - B y
  have hc : ContDiffAt ℝ ∞ C x := ha.sub hb
  have hz : covariant f C =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ f y z + f y * (A y z - B y z) = 0
    rw [mul_sub,← add_sub_assoc,hy,sub_self]
  have hd (a b : E) : fderiv ℝ (fderiv ℝ f) x a b +
      f x * (fderiv ℝ A x a b - fderiv ℝ B x a b) +
      (f x * B x a - f x * A x a) * (A x b - B x b) = 0 := by
    have q := covariant_deriv hf hc a b
    rw [hz.fderiv_eq, fderiv_fun_const,
      show fderiv ℝ C x = fderiv ℝ A x - fderiv ℝ B x from
        fderiv_fun_sub (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
      eq_sub_of_add_eq (h.self_of_nhds a)] at q
    exact q.symm
  have hv := hd v w
  rw [hf.isSymmSndFDerivAt (by simp) v w] at hv
  apply mul_left_cancel₀ hne
  linear_combination hv - hd w v

/-- The scalar curvature two-form agrees on overlaps after pullback
along an arbitrary real plot. -/
theorem Atlas.pull_overlap [IsManifold R 1 S] (L : Atlas B S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → S} {x : E} {i j : S}
    (hi : p x ∈ L.U i) (hj : p x ∈ L.U j) (hp : ContMDiffAt 𝓘(ℝ,E) R ∞ p x)
    (ha : ContDiffAt ℝ ∞ (L.pull i p) x) (hb : ContDiffAt ℝ ∞ (L.pull j p) x) (v w : E) :
    fderiv ℝ (L.pull i p) x v w - fderiv ℝ (L.pull i p) x w v =
    fderiv ℝ (L.pull j p) x v w - fderiv ℝ (L.pull j p) x w v := by
  have hf := ((L.reg i j _ hi hj).1.comp x hp).contDiffAt
  refine difference_closed hf (L.g_ne hi hj) ha hb ?_ v w
  have h₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) R 1 p y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hp.of_le (by simp))
  filter_upwards [h₁, hp.continuousAt.preimage_mem_nhds ((L.opened i).mem_nhds hi),
    hp.continuousAt.preimage_mem_nhds ((L.opened j).mem_nhds hj)] with y hy hiy hjy
  intro z
  have hd := mfderiv_comp y ((L.reg i j _ hiy hjy).1.mdifferentiableAt (by simp))
    (hy.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have he : fderiv ℝ (L.g i j ∘ p) y z = D B ℂ (L.g i j) (p y) (D E B p y z) :=
    DFunLike.congr_fun hd z
  rw [he]
  exact L.transition hiy hjy _

end NonlinearBKNMorphism.Bochner.Line
