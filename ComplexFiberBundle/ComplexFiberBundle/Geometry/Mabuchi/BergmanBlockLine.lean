import ComplexFiberBundle.Geometry.Mabuchi.BergmanPolarization
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

namespace Levi
variable {χ : ℂ → Coord n → ℝ}

/-- A real derivative of the joint function, restricted to the time-zero slice. -/
def dir (χ : ℂ → Coord n → ℝ) (v : E n) (z : Coord n) : ℂ :=
  (fderiv ℝ χ.uncurry (0,z) v : ℂ)

def slope (χ : ℂ → Coord n → ℝ) (v : E n) (z : Coord n) : ℂ :=
  (dir χ v z - Complex.I * dir χ (Complex.I • v) z) / 2

def H (χ : ℂ → Coord n → ℝ) (z : Coord n) : Hess n :=
  fderiv ℝ (fderiv ℝ χ.uncurry) (0,z)

theorem smooth_dir (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) (v : E n) :
    ContDiff ℝ ∞ (dir χ v) := by
  apply smooth_real
  rw [contDiff_iff_contDiffAt]
  intro z
  exact ((hχ z).fderiv_right (m := ∞) (by simp) |>.clm_apply contDiffAt_const).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth_slope (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) (v : E n) :
    ContDiff ℝ ∞ (slope χ v) :=
  ((smooth_dir hχ v).sub (contDiff_const.mul (smooth_dir hχ (Complex.I • v)))).div_const _

theorem dir_deriv (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (v : E n) (z a : Coord n) :
    fderiv ℝ (dir χ v) z a = (H χ z (0,a) v : ℂ) := by
  let P := fun x : Coord n => ((0,x) : E n)
  have hP : HasFDerivAt P (ContinuousLinearMap.inr ℝ ℂ (Coord n)) z := by
    exact (ContinuousLinearMap.inr ℝ ℂ (Coord n)).hasFDerivAt
  have h := ((hχ z).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hv : HasFDerivAt (fun _ : Coord n => v) (0 : Coord n →L[ℝ] E n) z := hasFDerivAt_const _ _
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    ((h.hasFDerivAt.comp z hP).clm_apply hv)
  rw [show fderiv ℝ (dir χ v) z = _ from hd.fderiv]
  simp [H]

theorem slope_deriv (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (v : E n) (z a : Coord n) :
    fderiv ℝ (slope χ v) z a =
      ((H χ z (0,a) v : ℂ) - Complex.I * (H χ z (0,a) (Complex.I • v) : ℂ)) / 2 := by
  have h₁ := (smooth_dir hχ v).differentiable (by simp) z
  have h₂ := (smooth_dir hχ (Complex.I • v)).differentiable (by simp) z
  have hd : DifferentiableAt ℝ (fun w => dir χ v w - Complex.I * dir χ (Complex.I • v) w) z :=
    h₁.sub (h₂.const_mul Complex.I)
  unfold slope
  simp only [div_eq_inv_mul]
  rw [fderiv_const_mul hd, fderiv_fun_sub h₁ (h₂.const_mul Complex.I), fderiv_const_mul h₂]
  simp only [sub_apply, smul_apply, smul_eq_mul, dir_deriv hχ]

theorem mixed_entry (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (v : E n) (j : Fin n) (z : Coord n) :
    bar j (slope χ v) z = B (H χ z) v (space j) := by
  have hs : ∀ a b, H χ z a b = H χ z b a :=
    (hχ z).isSymmSndFDerivAt (by simp)
  have hI : ((0,Complex.I • axis j) : E n) = Complex.I • space j := by
    simp [space,Prod.smul_mk]
  rw [bar, slope_deriv hχ, slope_deriv hχ, hI]
  change (((H χ z (space j) v : ℂ) - Complex.I * (H χ z (space j) (Complex.I • v) : ℂ)) / 2 +
    Complex.I * (((H χ z (Complex.I • space j) v : ℂ) -
      Complex.I * (H χ z (Complex.I • space j) (Complex.I • v) : ℂ)) / 2)) / 2 = _
  rw [B, hs (space j) v, hs (space j) (Complex.I • v), hs (Complex.I • space j) v,
    hs (Complex.I • space j) (Complex.I • v), ← mul_div_assoc, mul_sub,
    ← mul_assoc, Complex.I_mul_I]
  ring

theorem time_slope (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) :
    (fun z => dt (fun t => χ t z) 0) = slope χ (time n) := by
  funext z
  have hp : HasFDerivAt (fun t : ℂ => (t,z)) (ContinuousLinearMap.inl ℝ ℂ (Coord n)) 0 := by
    simpa using ((ContinuousLinearMap.inl ℝ ℂ (Coord n)).hasFDerivAt
      (x := 0)).add_const ((0,z) : E n)
  have hh := (((hχ z).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℂ) hp).fderiv
  change fderiv ℝ (fun t => χ t z) 0 = _ at hh
  simp [dt, hh, slope, dir, time, Prod.smul_mk]

theorem spatial_slope (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) (j : Fin n) :
    dz j (fun z => (χ 0 z : ℂ)) = slope χ (space j) := by
  funext z
  have hp : HasFDerivAt (fun x => ((0,x) : E n))
      (ContinuousLinearMap.inr ℝ ℂ (Coord n)) z := (ContinuousLinearMap.inr ℝ ℂ (Coord n)).hasFDerivAt
  have hh := (Complex.ofRealCLM.hasFDerivAt.comp z
    (((hχ z).differentiableAt (by simp)).hasFDerivAt.comp z hp)).fderiv
  change fderiv ℝ (fun x => (χ 0 x : ℂ)) z = _ at hh
  simp [dz, hh, slope, dir, space, Prod.smul_mk]

theorem smooth_spatial (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) : ContDiff ℝ ∞ (χ 0) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (hχ z).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem spatial_entry (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (j l : Fin n) (z : Coord n) :
    hessian (χ 0) j l z = B (H χ z) (space j) (space l) := by
  rw [hessian, ← bar_dz_comm l j (smooth_real (smooth_spatial hχ)),
    spatial_slope hχ, mixed_entry hχ]

theorem affine_second (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (z : Coord n) (a : ℂ) (y : Coord n) (b : ℂ) :
    fderiv ℝ (fderiv ℝ (fun t : ℂ => χ (t * a) (z + t • y))) 0 b b =
      H χ z (b • (a,y)) (b • (a,y)) := by
  let P := fun t : ℂ => ((t * a,z + t • y) : E n)
  let L := ((1 : ℂ →L[ℂ] ℂ).smulRight ((a,y) : E n)).restrictScalars ℝ
  have hp0 : P 0 = (0,z) := by simp [P]
  have hp (t) : HasFDerivAt P L t := by
    have he : P = fun s => ((0,z) : E n) + L s := by
      funext s
      change (s * a,z + s • y) = ((0,z) : E n) + s • (a,y)
      simp [Prod.smul_mk]
    rw [he]
    exact L.hasFDerivAt.const_add _
  have h0 : ContDiffAt ℝ 2 χ.uncurry (P 0) := by
    rw [hp0]
    exact (hχ z).of_le (by simp)
  let G := χ.uncurry ∘ P
  have hg : ContDiffAt ℝ 2 G 0 := by
    apply h0.comp
    have he : P = fun s => ((0,z) : E n) + L s := by
      funext s
      change (s * a,z + s • y) = ((0,z) : E n) + s • (a,y)
      simp [Prod.smul_mk]
    rw [he]
    exact contDiffAt_const.add L.contDiff.contDiffAt
  have he : (fun t => fderiv ℝ G t b) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => fderiv ℝ χ.uncurry (P t) (L b)) := by
    filter_upwards [(hp 0).continuousAt.eventually (h0.eventually (by simp))] with t ht
    rw [show fderiv ℝ G t = _ from
      ((ht.differentiableAt (by simp)).hasFDerivAt.comp t (hp t)).fderiv]
    rfl
  have h₁ := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₂ := (h0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hv (p : E n) : HasFDerivAt (fun _ : ℂ => p) (0 : ℂ →L[ℝ] E n) 0 := hasFDerivAt_const _ _
  have hd := (h₂.hasFDerivAt.comp 0 (hp 0)).clm_apply (hv (L b))
  have e := congrArg (fun A : ℂ →L[ℝ] ℝ => A b) he.fderiv_eq
  rw [fderiv_clm_apply h₁ (differentiableAt_const b),
    show fderiv ℝ (fun t => fderiv ℝ χ.uncurry (P t) (L b)) 0 = _ from hd.fderiv] at e
  have hb : fderiv ℝ (fun _ : ℂ => b) 0 = 0 := (hasFDerivAt_const b (0 : ℂ)).fderiv
  simp only [hb, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    hp0] at e
  exact e

theorem affine_levi (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (z : Coord n) (a : ℂ) (y : Coord n) :
    leviT (fun t => χ (t * a) (z + t • y)) 0 =
      (B (H χ z) (a,y) (a,y)).re := by
  rw [leviT, affine_second hχ, affine_second hχ, one_smul, B]
  simp

theorem time_levi (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) (z : Coord n) :
    leviT (fun t => χ t z) 0 = (B (H χ z) (time n) (time n)).re := by
  simpa [time] using affine_levi hχ z 1 0

end Levi

theorem smooth_dt_slice {χ : ℂ → Coord n → ℝ}
    (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) :
    ContDiff ℝ ∞ (fun z => dt (fun t => χ t z) 0) := by
  rw [Levi.time_slope hχ]
  exact Levi.smooth_slope hχ _

theorem block_of_line {χ : ℂ → Coord n → ℝ}
    (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (h : ∀ (z : Coord n) (a : ℂ) (y : Coord n), 0 ≤ leviT (fun t => χ (t * a) (z + t • y)) 0) :
    BlockLevi (χ 0) (fun z => dt (fun t => χ t z) 0)
      (fun z => leviT (fun t => χ t z) 0) := by
  intro z a y
  have hs : ∀ v w, Levi.H χ z v w = Levi.H χ z w v :=
    (hχ z).isSymmSndFDerivAt (by simp)
  have hp := h z a y
  rw [Levi.affine_levi hχ, Levi.expansion hs] at hp
  simp_rw [Levi.time_levi hχ, Levi.time_slope hχ, Levi.mixed_entry hχ, Levi.spatial_entry hχ]
  exact hp

theorem block_line_distance {χ : ℂ → Coord n → ℝ}
    (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (h : ∀ (z : Coord n) (a : ℂ) (y : Coord n), 0 ≤ leviT (fun t => χ (t * a) (z + t • y)) 0)
    {f : Coord n → ℂ} (hf : Differentiable ℂ f)
    (hb : Integrable (fun z => leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2) (wVol (χ 0)))
    (u : Lp ℂ 2 (wVol (χ 0)))
    (hu : u =ᵐ[wVol (χ 0)] (fun z => dt (fun t => χ t z) 0 * f z)) :
    ∃ v ∈ bergman (χ 0),
      ‖u - v‖ ^ 2 ≤ ∫ z, leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2 ∂wVol (χ 0) := by
  have hφ := Levi.smooth_spatial hχ
  have hm : Measurable (weight (χ 0)) := (smooth_weight hφ).continuous.measurable
  rw [wVol_integral hφ.continuous]
  refine block_levi_distance hφ (smooth_dt_slice hχ) (block_of_line hχ h) hf ?_ u hu
  unfold wVol at hb
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hb
  simpa only [ENNReal.toReal_ofReal (weight_pos (χ 0) _).le, smul_eq_mul, mul_comm] using hb

theorem smooth_levi_slice {χ : ℂ → Coord n → ℝ}
    (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z)) :
    ContDiff ℝ ∞ (fun z => leviT (fun t => χ t z) 0) := by
  have hs (v : Levi.E n) : ContDiff ℝ ∞ (fun z => Levi.H χ z v v) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hh := ((hχ z).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    exact ((hh.clm_apply contDiffAt_const).clm_apply contDiffAt_const).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have he (z : Coord n) : leviT (fun t => χ t z) 0 =
      (Levi.H χ z (Levi.time n) (Levi.time n) +
        Levi.H χ z (Complex.I • Levi.time n) (Complex.I • Levi.time n)) / 4 := by
    rw [Levi.time_levi hχ, Levi.B]
    simp
  simp_rw [he]
  exact ((hs _).add (hs _)).div_const _

variable {K : Set (Coord n)} {χ : ℂ → Coord n → ℝ} {f : Coord n → ℂ}

theorem zero_derivatives_off
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, χ t x = χ 0 x) {z : Coord n} (hz : z ∉ K) :
    dt (fun t => χ t z) 0 = 0 ∧ leviT (fun t => χ t z) 0 = 0 := by
  have he : (fun t => χ t z) =ᶠ[𝓝 (0 : ℂ)] (fun _ => χ 0 z) :=
    hc.mono fun _ h => h z hz
  rw [dt, leviT, he.fderiv_eq, he.fderiv.fderiv_eq]
  simp

theorem integrable_weighted_on_compact {φ u : Coord n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hu : Continuous u) (hz : ∀ z ∉ K, u z = 0) (hk : IsCompact K) :
    Integrable u (wVol φ) := by
  have hm : Measurable (weight φ) := (smooth_weight hφ).continuous.measurable
  unfold wVol
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_pos φ _).le, smul_eq_mul]
  apply ((smooth_weight hφ).continuous.mul hu).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro z h
  by_contra hn
  exact h (by simp [hz z hn])

theorem memLp_dt_slice (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, χ t x = χ 0 x)
    (hk : IsCompact K) (hf : Continuous f) :
    MemLp (fun z => dt (fun t => χ t z) 0 * f z) 2 (wVol (χ 0)) := by
  have hs : Continuous (fun z => dt (fun t => χ t z) 0 * f z) :=
    (smooth_dt_slice hχ).continuous.mul hf
  apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
  apply integrable_weighted_on_compact (Levi.smooth_spatial hχ) (hs.norm.pow 2) _ hk
  intro z hz
  simp [(zero_derivatives_off hc hz).1]

theorem integrable_levi_slice (hχ : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, χ t x = χ 0 x)
    (hk : IsCompact K) (hf : Continuous f) :
    Integrable (fun z => leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2) (wVol (χ 0)) := by
  apply integrable_weighted_on_compact (Levi.smooth_spatial hχ)
    ((smooth_levi_slice hχ).continuous.mul (hf.norm.pow 2)) _ hk
  intro z hz
  simp [(zero_derivatives_off hc hz).2]


end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
