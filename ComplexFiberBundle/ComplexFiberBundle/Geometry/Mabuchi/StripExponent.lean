import ComplexFiberBundle.Geometry.Mabuchi.StripExponentValue

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

open MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

private theorem spatial_exponent_jets {f g : Coord n → ℝ} {z : Coord n}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (b k : ℝ) :
    let S := fun x => b + f x + k * g x
    ContDiffAt ℝ ∞ S z ∧
    fderiv ℝ S z = fderiv ℝ f z + k • fderiv ℝ g z ∧
    fderiv ℝ (fderiv ℝ S) z =
      fderiv ℝ (fderiv ℝ f) z + k • fderiv ℝ (fderiv ℝ g) z := by
  intro S
  have he : fderiv ℝ S =ᶠ[𝓝 z] fun x => fderiv ℝ f x + k • fderiv ℝ g x := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x hx hy
    exact ((((hx.differentiableAt (by simp)).hasFDerivAt).const_add b).add
      (((hy.differentiableAt (by simp)).hasFDerivAt).const_smul k)).fderiv
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
  refine ⟨(contDiffAt_const.add hf).add (contDiffAt_const.mul hg),he.eq_of_nhds,?_⟩
  rw [he.fderiv_eq]
  exact ((h₁.differentiableAt (by simp)).hasFDerivAt.add
    ((h₂.differentiableAt (by simp)).hasFDerivAt.const_smul k)).fderiv

/-- The negative time square contributes its exact second derivative. -/
private theorem time_square_jets {S : Coord n → ℝ} {y : ℝ × Coord n}
    (hs : ContDiffAt ℝ ∞ S y.2) :
    let F := fun x : ℝ × Coord n => S x.2 - x.1 ^ 2
    ContDiffAt ℝ ∞ F y ∧
    ‖fderiv ℝ F y‖ ≤ ‖fderiv ℝ S y.2‖ + ‖2 * y.1‖ ∧
    ∀ (r : ℝ) (w : Coord n), fderiv ℝ (fderiv ℝ F) y (r,w) (r,w) =
      fderiv ℝ (fderiv ℝ S) y.2 w w - 2 * r^2 := by
  intro F
  let P := ContinuousLinearMap.fst ℝ ℝ (Coord n)
  let Q := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  let G := S ∘ Q
  let T := fun x : ℝ × Coord n => P x ^ 2
  have hg : ContDiffAt ℝ ∞ G y := hs.comp y Q.contDiff.contDiffAt
  have ht : ContDiff ℝ ∞ T := P.contDiff.pow 2
  have he : fderiv ℝ F =ᶠ[𝓝 y] fun x => fderiv ℝ G x - fderiv ℝ T x := by
    filter_upwards [(hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x hx
    exact fderiv_fun_sub (hx.differentiableAt (by simp)) (ht.differentiable (by simp) x)
  let A := P.smulRight ((2:ℝ) • P)
  have hA : fderiv ℝ T = A := by
    funext x
    rw [show T = fun v => P v ^ 2 from rfl,((P.hasFDerivAt (x := x)).pow 2).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [A,ContinuousLinearMap.smulRight_apply]
    ring
  refine ⟨hg.sub ht.contDiffAt,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [he.eq_of_nhds,hA,show fderiv ℝ G y = (fderiv ℝ S y.2).comp Q from
      ((hs.differentiableAt (by simp)).hasFDerivAt.comp y Q.hasFDerivAt).fderiv,sub_apply]
    have hAv : A y v = (2 * y.1) * v.1 := by
      change y.1 * (2 * v.1) = _
      ring
    rw [hAv,ContinuousLinearMap.comp_apply,add_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (((fderiv ℝ S y.2).le_opNorm v.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  · intro r w
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ G) y := hg.fderiv_right (by simp)
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ T) y := ht.contDiffAt.fderiv_right (by simp)
    have hQ : fderiv ℝ Q = fun _ => Q := funext fun _ => Q.hasFDerivAt.fderiv
    rw [he.fderiv_eq,fderiv_fun_sub (h₁.differentiableAt (by simp))
      (h₂.differentiableAt (by simp)),sub_apply,sub_apply,hA,A.hasFDerivAt.fderiv]
    unfold G
    rw [secondChain S Q y hs Q.contDiff.contDiffAt,hQ,fderiv_fun_const]
    change fderiv ℝ S y.2 0 + fderiv ℝ (fderiv ℝ S) y.2 w w - r * (2 * r) = _
    rw [map_zero]
    ring




private theorem scalar_quad_bound {D : Coord n →L[ℝ] Coord n →L[ℝ] ℝ}
    {A : ℝ} (h : ‖D‖ ≤ A) (v : Coord n) : |D v v| ≤ A * ‖v‖^2 := by
  rw [pow_two,← mul_assoc,← Real.norm_eq_abs]
  exact (D.le_opNorm₂ v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (norm_nonneg _))

private theorem add_scalar_bound {x y A C k v : ℝ}
    (hx : |x| ≤ A * v^2) (hy : |y| ≤ C * v^2) :
    x + k*y ≤ (A + ‖k‖*C)*v^2 := by
  have h : k*y ≤ ‖k‖ * (C * v^2) := by
    rw [Real.norm_eq_abs]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  rw [add_mul,mul_assoc]
  exact add_le_add ((le_abs_self _).trans hx) h

private theorem compact_gradient_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Coord n)} (hk : IsCompact K) {f : Coord n → E}
    (hf : ContDiff ℝ ∞ f) : ∃ A : ℝ, ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ A := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hk.exists_bound_of_continuousOn h.continuous.continuousOn

private theorem cutoff_bounds {K : Set (Coord n)} (hk : IsCompact K) {β : Coord n → ℝ}
    (hβ : ContDiff ℝ ∞ β) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K,
      ‖fderiv ℝ β z‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ β) z‖ ≤ A := by
  obtain ⟨a,ha⟩ := compact_gradient_bound hk hβ
  have hD : ContDiff ℝ ∞ (fderiv ℝ β) := hβ.fderiv_right (by simp)
  obtain ⟨b,hb⟩ := compact_gradient_bound (E := Coord n →L[ℝ] ℝ) (f := fderiv ℝ β) hk hD
  refine ⟨max 0 (max a b),le_max_left _ _,?_⟩
  intro z hz
  exact ⟨(ha z hz).trans ((le_max_left a b).trans (le_max_right _ _)),
    (hb z hz).trans ((le_max_right a b).trans (le_max_right _ _))⟩

private theorem time_square_bounds {S : Coord n → ℝ} {y : ℝ × Coord n}
    {N : ℝ} (hy : y.1 ∈ Icc (0:ℝ) 1) (hs : ContDiffAt ℝ ∞ S y.2)
    (hf : ‖fderiv ℝ S y.2‖ ≤ N) (hq : ∀ v : Coord n, fderiv ℝ (fderiv ℝ S) y.2 v v ≤ N * ‖v‖^2) :
    let F := fun x : ℝ × Coord n => S x.2 - x.1^2
    ContDiffAt ℝ ∞ F y ∧ ‖fderiv ℝ F y‖ ≤ 2*N + 2 ∧ ∀ (r s : ℝ) (w : Coord n),
      fderiv ℝ (fderiv ℝ F) y (r,w) (r,w) +
        fderiv ℝ (fderiv ℝ F) y (s,Complex.I • w) (s,Complex.I • w) ≤
        (2*N+2) * ‖w‖^2 - 2*(r^2 + s^2) := by
  obtain ⟨hF,hD,hH⟩ := time_square_jets (S := S) (y := y) hs
  refine ⟨hF,hD.trans ?_,?_⟩
  · have ht : ‖2 * y.1‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hy.1)]
      linarith only [hy.2]
    have hn := (norm_nonneg _).trans hf
    exact add_le_add (hf.trans (by linarith only [hn])) ht
  intro r s w
  rw [hH,hH]
  have hi := hq (Complex.I • w)
  rw [norm_smul,Complex.norm_I,one_mul] at hi
  linarith only [hq w,hi,sq_nonneg ‖w‖]


private theorem apply_exponent_bound {β g : Coord n → ℝ} {y : ℝ × Coord n}
    {A C : ℝ} (hy : y.1 ∈ Icc (0:ℝ) 1) (hf : ContDiffAt ℝ ∞ β y.2)
    (hg : ContDiffAt ℝ ∞ g y.2)
    (h₁ : ‖fderiv ℝ β y.2‖ ≤ A) (h₂ : ‖fderiv ℝ (fderiv ℝ β) y.2‖ ≤ A)
    (h₃ : ‖fderiv ℝ g y.2‖ ≤ C) (h₄ : ‖fderiv ℝ (fderiv ℝ g) y.2‖ ≤ C)
    (u k : ℝ) :
    let B := fun x : ℝ × Coord n => u + β x.2 - x.1^2 + k*g x.2
    let M := 2*(A + ‖k‖*C)+2
    ContDiffAt ℝ ∞ B y ∧ ‖fderiv ℝ B y‖ ≤ M ∧ ∀ (r s : ℝ) (w : Coord n),
      fderiv ℝ (fderiv ℝ B) y (r,w) (r,w) +
        fderiv ℝ (fderiv ℝ B) y (s,Complex.I • w) (s,Complex.I • w) ≤
        M * ‖w‖^2 - 2*(r^2 + s^2) := by
  intro B M
  let S := fun z => u + β z + k*g z
  obtain ⟨hS,e₁,e₂⟩ := spatial_exponent_jets hf hg u k
  have hF : ‖fderiv ℝ S y.2‖ ≤ A + ‖k‖*C :=
    by
      unfold S
      rw [e₁]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ (norm_nonneg k))
  have hH (v : Coord n) : fderiv ℝ (fderiv ℝ S) y.2 v v ≤ (A + ‖k‖*C) * ‖v‖^2 := by
    have hv := congrArg (fun T : Coord n →L[ℝ] Coord n →L[ℝ] ℝ => T v v) e₂
    change fderiv ℝ (fderiv ℝ S) y.2 v v = fderiv ℝ (fderiv ℝ β) y.2 v v +
      k*fderiv ℝ (fderiv ℝ g) y.2 v v at hv
    rw [hv]
    exact add_scalar_bound (scalar_quad_bound h₂ v) (scalar_quad_bound h₄ v)
  have e : B = fun x : ℝ × Coord n => S x.2 - x.1^2 := by
    funext x
    unfold B S
    ring
  rw [e]
  exact time_square_bounds (S := S) (y := y) hy hS hF hH

/-- A bound independent of the positive scale L and of the direction d.
Only the smoothness statement and the derivatives of the exponent are
used here, so the same bound even holds with the totalized logarithm. -/
theorem stripExponent_bounds (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hs : K ⊆ c.dom) {β : Coord n → ℝ} (hβ : ContDiff ℝ ∞ β) (p : ℝ) :
    ∃ M : ℝ, 1 < M ∧ ∀ (L : ℝ) (y : ℝ × Coord n), y ∈ Icc (0:ℝ) 1 ×ˢ K →
      ∀ d : ℝ × Coord n, d ≠ 0 →
      let B := fun x => stripExponent Ω c β p L x d
      ContDiffAt ℝ ∞ B y ∧ ‖fderiv ℝ B y‖ ≤ M ∧ ∀ (r s : ℝ) (w : Coord n),
        fderiv ℝ (fderiv ℝ B) y (r,w) (r,w) +
          fderiv ℝ (fderiv ℝ B) y (s,Complex.I • w) (s,Complex.I • w) ≤
          M * ‖w‖^2 - 2 * (r^2 + s^2) := by
  obtain ⟨C,hC,hc⟩ := stripMetric_bounds hΩ c hk hs
  obtain ⟨A,hA,ha⟩ := cutoff_bounds hk hβ
  have hn := add_nonneg hA (mul_nonneg (norm_nonneg (p/2)) (zero_lt_one.trans hC).le)
  refine ⟨2*(A + ‖p/2‖*C)+2,by linarith only [hn],?_⟩
  intro L y hy d hd
  let g := fun z => Real.log (stripMetric Ω c z d.1 d.2)
  have hg : ContDiffAt ℝ ∞ g y.2 := stripMetric_log_smooth hΩ c (hs hy.2) hd
  have hfa := ha y.2 hy.2
  have hgb := (hc y.2 hy.2 d.1 d.2).2.2 hd
  exact apply_exponent_bound (β := β) (g := g) (y := y) (A := A) (C := C)
    hy.1 hβ.contDiffAt hg hfa.1 hfa.2 hgb.1 hgb.2 (Real.log L) (p/2)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
