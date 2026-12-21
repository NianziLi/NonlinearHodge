import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiFrame

/-!
# The Chern formula for the squared radius of a holomorphic vector bundle

The first derivative is the Hermitian pairing with the covariant
velocity. The complex Hessian is its squared norm minus the Chern
curvature. No choice of a normal frame at the point is needed.
-/

noncomputable section
open Set Filter Complex
open scoped ContDiff Topology ComplexConjugate

namespace NonlinearBKNMorphism.Subfibrations.Calabi

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 230000

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [FiniteDimensional ℂ V]

local instance completeFiber : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

section Differential

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

private theorem along {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) 0 := by
  have hv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)

private theorem deriv_star (M : B → V →L[ℂ] V) (x : B) (h : DifferentiableAt ℝ M x)
    (ha : ∀ᶠ y in 𝓝 x, star (M y) = M y) (ξ : B) :
    star (fderiv ℝ M x ξ) = fderiv ℝ M x ξ := by
  let S := (starL' ℝ : (V →L[ℂ] V) ≃L[ℝ] (V →L[ℂ] V))
  have e : S ∘ M =ᶠ[𝓝 x] M := ha
  have e' := (S.hasFDerivAt.comp x h.hasFDerivAt).unique
    (h.hasFDerivAt.congr_of_eventuallyEq e)
  exact DFunLike.congr_fun e' ξ

private theorem swap {A : V →L[ℂ] V} (ha : star A = A) (v w : V) :
    inner ℂ (A v) w = conj (inner ℂ (A w) v) := by
  rw [inner_conj_symm]
  have h := ContinuousLinearMap.adjoint_inner_left A w v
  rw [← ContinuousLinearMap.star_eq_adjoint,ha] at h
  exact h

private theorem real_diag {A : V →L[ℂ] V} (ha : star A = A) (v : V) :
    (inner ℂ (A v) v).im = 0 := by
  have h := congrArg Complex.im (swap ha v v)
  rw [conj_im] at h
  linarith

omit [FiniteDimensional ℂ V] in
private theorem applied {A : ℝ → V →L[ℂ] V} {A' : V →L[ℂ] V} {v : ℝ → V} {v' : V}
    (ha : HasDerivAt A A' 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun s => A s (v s)) (A' (v 0) + A 0 v') 0 := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply hv

private theorem deriv_radius (M : B → V →L[ℂ] V) (x : B) (h : DifferentiableAt ℝ M x)
    (ha : star (M x) = M x) (ξ : B) (v w : V) :
    fderiv ℝ (radius M) (x,v) (ξ,w) =
      (inner ℂ (fderiv ℝ M x ξ v) v).re + 2 * (inner ℂ (M x v) w).re := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have h₁ : DifferentiableAt ℝ (fun p : B × V => L (M p.1)) (x,v) :=
    L.differentiableAt.comp (x,v) (h.comp (x,v) differentiableAt_fst)
  have h₂ := (h₁.clm_apply differentiableAt_snd).inner ℂ differentiableAt_snd
  have hd : DifferentiableAt ℝ (radius M) (x,v) :=
    Complex.reCLM.differentiableAt.comp (x,v) h₂
  have hv : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have he := (applied (along h ξ) hv).inner ℂ hv
  rw [(along hd (ξ,w)).unique (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 he)]
  simp only [Complex.reCLM_apply,zero_smul,add_zero,inner_add_left,add_re,swap ha w v,conj_re]
  ring

private theorem radius_second (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (ha : ∀ᶠ y in 𝓝 x, star (M y) = M y) (ξ : B) (v w : V) :
    fderiv ℝ (fderiv ℝ (radius M)) (x,v) (ξ,w) (ξ,w) =
      (inner ℂ (fderiv ℝ (fderiv ℝ M) x ξ ξ v) v).re +
      4 * (inner ℂ (fderiv ℝ M x ξ v) w).re + 2 * (inner ℂ (M x w) w).re := by
  have h₀ := h.differentiableAt (by simp)
  have h₁ := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₂ := ((radius_smooth M x h v).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hv : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hg := (along h₁ ξ).clm_apply (hasDerivAt_const (0:ℝ) ξ)
  have e₁ := (applied hg hv).inner ℂ hv
  have e₂ := (applied (along h₀ ξ) hv).inner ℂ (hasDerivAt_const (0:ℝ) w)
  have he := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 e₁).add
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 e₂).const_mul 2)
  have hr := (along h₂ (ξ,w)).clm_apply (hasDerivAt_const (0:ℝ) (ξ,w))
  have hd := (h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hc : ContinuousAt (fun s : ℝ => x + s • ξ) 0 := by fun_prop
  have ht : Tendsto (fun s : ℝ => x+s • ξ) (𝓝 0) (𝓝 x) := by simpa using hc.tendsto
  have eq := hr.unique (he.congr_of_eventuallyEq (by
    filter_upwards [ht.eventually hd,ht.eventually ha] with s hs hh
    exact deriv_radius M _ (hs.differentiableAt (by simp)) hh ξ (v + s • w) w))
  simp only [Complex.reCLM_apply,zero_smul,add_zero,inner_zero_right,zero_add,
    map_zero,inner_add_left,add_re,swap (deriv_star M x h₀ ha ξ) w v,conj_re] at eq
  rw [eq]
  ring

end Differential

section Algebra

private theorem positive_inverse {A : V →L[ℂ] V}
    (h : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (A u) u).re) (v : V) :
    A (A.inverse v) = v := by
  have hi : Function.Injective A.toLinearMap := by
    intro u w e
    change A u = A w at e
    by_contra hn
    have hp := h (u-w) (sub_ne_zero.mpr hn)
    rw [map_sub,e,sub_self,inner_zero_left,zero_re] at hp
    exact (lt_irrefl _) hp
  have hs : Function.Surjective A.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  change e ((e : V →L[ℂ] V).inverse v) = v
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

private theorem schwarz {A : V →L[ℂ] V} (ha : star A = A)
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (A u) u).re) (v w : V) :
    (inner ℂ (A v) w).re ^ 2 + (inner ℂ (A v) w).im ^ 2 ≤
      (inner ℂ (A v) v).re * (inner ℂ (A w) w).re := by
  by_cases hv : v = 0
  · simp [hv]
  let r := (inner ℂ (A v) v).re
  let z := inner ℂ (A v) w
  let l := (r:ℂ) • w - z • v
  have hl : 0 ≤ (inner ℂ (A l) l).re := by
    by_cases h : l = 0
    · simp [h]
    · exact (hp l h).le
  have he : (inner ℂ (A l) l).re =
      r * (r * (inner ℂ (A w) w).re - (z.re^2 + z.im^2)) := by
    unfold l z r
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,swap ha w v,conj_ofReal,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im,
      ofReal_re,ofReal_im]
    ring
  rw [he] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (hp v hv))

omit [FiniteDimensional ℂ V] in
private theorem scalar_left (r : ℝ) (v w : V) :
    inner ℂ (r • v) w = (r : ℂ) * inner ℂ v w := by
  rw [← Complex.coe_smul,inner_smul_left,conj_ofReal]

omit [IsScalarTower ℝ ℂ B] in
private theorem dz_diag (M : B → V →L[ℂ] V) (x : B) (h : DifferentiableAt ℝ M x)
    (ha : ∀ᶠ y in 𝓝 x, star (M y) = M y) (ξ : B) (v : V) :
    2 * (inner ℂ (dz M x ξ v) v).re = (inner ℂ (fderiv ℝ M x ξ v) v).re ∧
    2 * (inner ℂ (dz M x ξ v) v).im = (inner ℂ (fderiv ℝ M x (I • ξ) v) v).re := by
  simp only [dz,smul_apply,sub_apply,inner_smul_left,inner_sub_left,conj_I,
    scalar_left,sub_re,sub_im,mul_re,mul_im,neg_re,neg_im,
    I_re,I_im,ofReal_re,ofReal_im,real_diag (deriv_star M x h ha ξ) v,
    real_diag (deriv_star M x h ha (I • ξ)) v]
  constructor <;> ring

omit [IsScalarTower ℝ ℂ B] in
private theorem velocity_eq (M : B → V →L[ℂ] V) (x : B) (ξ : B)
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M x u) u).re) (v : V) :
    M x (coefficient M x ξ v) = dz M x ξ v := positive_inverse hp _

omit [IsScalarTower ℝ ℂ B] in
private theorem pairing (M : B → V →L[ℂ] V) (x : B) (h : DifferentiableAt ℝ M x)
    (ha : ∀ᶠ y in 𝓝 x, star (M y) = M y)
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M x u) u).re) (ξ : B) (v w : V) :
    fderiv ℝ (radius M) (x,v) (ξ,w) =
        2 * (inner ℂ (M x v) (w + coefficient M x ξ v)).re ∧
    fderiv ℝ (radius M) (x,v) (I • (ξ,w)) =
        -2 * (inner ℂ (M x v) (w + coefficient M x ξ v)).im := by
  obtain ⟨hr,hi⟩ := dz_diag M x h ha ξ v
  have h₀ := ha.self_of_nhds
  rw [inner_add_right,swap h₀ v (coefficient M x ξ v),velocity_eq _ _ _ hp,Complex.add_re,
    Complex.add_im,conj_re,conj_im,deriv_radius M x h h₀]
  change _ ∧ fderiv ℝ (radius M) (x,v) (I • ξ,I • w) = _
  rw [deriv_radius M x h h₀,inner_smul_right,I_mul_re]
  constructor <;> linarith

private theorem levi_eq (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (ha : ∀ᶠ y in 𝓝 x, star (M y) = M y)
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M x u) u).re) (ξ : B) (v w : V) :
    levi (radius M) (x,v) ![(ξ,w),I • (ξ,w)] =
      4 * ((inner ℂ (M x (w + coefficient M x ξ v)) (w + coefficient M x ξ v)).re -
        curvature M x ξ v) := by
  rw [levi_diag (radius_smooth M x h v),radius_second M x h ha]
  change _ + fderiv ℝ (fderiv ℝ (radius M)) (x,v) (I • ξ,I • w) (I • ξ,I • w) = _
  rw [radius_second M x h ha,map_smul (M x) I,inner_smul_left,inner_smul_right,conj_I,
    inner_smul_right]
  rw [curvature,map_add,inner_add_left,inner_add_right,inner_add_right,
    swap ha.self_of_nhds w (coefficient M x ξ v),velocity_eq M x ξ hp]
  simp only [mixed,dz,smul_apply,sub_apply,add_apply,inner_sub_left,scalar_left,
    inner_add_left,inner_smul_left,conj_I,neg_mul,
    add_re,sub_re,neg_re,mul_re,mul_im,I_re,I_im,conj_re,ofReal_re,ofReal_im]
  ring

end Algebra

theorem chern (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (hp : ∀ᶠ z in 𝓝 x, star (M z) = M z ∧
      ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M z v) v).re)
    (ξ : B) (v w : V) :
    ∃ q : ℝ, 0 ≤ q ∧ (ξ = 0 → w ≠ 0 → 0 < q) ∧
      levi (radius M) (x,v) ![(ξ,w),I • (ξ,w)] = 4 * (q - curvature M x ξ v) ∧
      (fderiv ℝ (radius M) (x,v) (ξ,w))^2 +
        (fderiv ℝ (radius M) (x,v) (I • (ξ,w)))^2 ≤ 4 * radius M (x,v) * q := by
  obtain ⟨ha,h₀⟩ := hp.self_of_nhds
  have hm := hp.mono fun _ h => h.1
  let y := w + coefficient M x ξ v
  refine ⟨(inner ℂ (M x y) y).re,radius_nonneg M x h₀ y,?_,levi_eq M x h hm h₀ ξ v w,?_⟩
  · intro hξ hw
    apply h₀
    simp [y,hξ,coefficient,dz,hw]
  · obtain ⟨hr,hi⟩ := pairing M x (h.differentiableAt (by simp)) hm h₀ ξ v w
    rw [hr,hi,radius]
    change (2 * (inner ℂ (M x v) y).re)^2 + (-2 * (inner ℂ (M x v) y).im)^2 ≤ _
    nlinarith [schwarz ha h₀ v y]

end NonlinearBKNMorphism.Subfibrations.Calabi

