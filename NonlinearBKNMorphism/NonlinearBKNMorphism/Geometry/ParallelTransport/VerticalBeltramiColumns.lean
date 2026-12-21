import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalStandardCoordinates
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberDolbeaultLocalJets

/-! # Coordinate directions, derivatives and the Beltrami curl -/

noncomputable section

open Complex Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff ComplexConjugate
open NzLean.HolomorphicConnections.FiberHomotopy

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {r b M : ℝ}

def axis (i : Fin m) : Coord m := Pi.single i 1

def box (n m : ℕ) : Box (Fin m) (TotalModel n m) where
  axis i := (0,axis i)
  proj i := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℂ (Coord n) (Coord m))
  own i := by change (axis i) i = 1; simp [axis]
  other i j hij := by change (axis j) i = 0; simp [axis, hij]

theorem proj_box (x : TotalModel n m) (i : Fin m) : (box n m).proj i x = x.2 i := rfl

theorem axis_norm (i : Fin m) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases eq : j = i
  · simp [axis,eq]
  · simp [axis,eq]

theorem proj_bound (n m : ℕ) (i : Fin m) : ‖(box n m).proj i‖ ≤ 1 := by
  refine ((box n m).proj i).opNorm_le_bound zero_le_one ?_
  intro x
  rw [one_mul,proj_box]
  exact (norm_le_pi_norm x.2 i).trans (norm_snd_le x)

theorem box_inner {x : TotalModel n m} (hx : ‖x‖ ≤ r) :
    Inner (box n m) r (List.finRange m) x := by
  intro i _
  exact (norm_le_pi_norm x.2 i).trans ((norm_snd_le x).trans hx)

theorem box_stable (hb : 0 ≤ b) :
    Stable (box n m) b (closedBall 0 b) := by
  intro i x hx z hz
  rw [mem_closedBall, dist_zero_right] at hx ⊢
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖x.1 + z • (0:Coord n)‖ ≤ b
    rw [smul_zero,add_zero]
    exact (norm_fst_le x).trans hx
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro j
  by_cases h : j = i
  · subst j
    exact hz
  change ‖(box n m).proj j (x + z • (box n m).axis i)‖ ≤ b
  rw [map_add,map_smul,(box n m).other j i h, smul_zero,add_zero]
  exact (norm_le_pi_norm x.2 j).trans ((norm_snd_le x).trans hx)

def evalC (j : Fin m) : Coord m →L[ℝ] ℂ := ContinuousLinearMap.proj j

theorem evalC_bound (j : Fin m) : ‖evalC j‖ ≤ 1 := by
  refine (evalC j).opNorm_le_bound zero_le_one ?_
  intro v
  rw [one_mul]
  exact norm_le_pi_norm v j

/-- Entry (l,j) of a field of real endomorphisms on the vertical axes. -/
def entry (A : Field n m) (l j : Fin m) (x : TotalModel n m) : ℂ := A x (axis j) l

variable {A : Field n m} {U : Set (TotalModel n m)} {x : TotalModel n m}

theorem smooth_entry (ha : ContDiffOn ℝ ∞ A U) (l j : Fin m) :
    ContDiffOn ℝ ∞ (entry A l j) U :=
  (evalC l).contDiff.comp_contDiffOn (ha.clm_apply contDiffOn_const)

theorem norm_entry (ha : ContDiffAt ℝ ∞ A x) (l j : Fin m) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (entry A l j) x‖ ≤ ‖iteratedFDeriv ℝ k A x‖ := by
  have he : ContDiffAt ℝ ∞ (fun z => A z (axis j)) x := ha.clm_apply contDiffAt_const
  refine ((evalC l).norm_iteratedFDeriv_comp_left he (n := k) (by simp)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (evalC_bound l)).trans ?_
  exact (norm_iteratedFDeriv_clm_apply_const ha (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (axis_norm j))

theorem component_bound {f : TotalModel n m → Coord m} (hf : ContDiffAt ℝ ∞ f x)
    (hM : 0 ≤ M) {k : ℕ}
    (h : ∀ l, ‖iteratedFDeriv ℝ k (fun z => f z l) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM ?_
  intro w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro l
  have hl := h l
  change ‖iteratedFDeriv ℝ k (evalC l ∘ f) x‖ ≤ M at hl
  rw [(evalC l).iteratedFDeriv_comp_left hf (by simp)] at hl
  exact (((evalC l).compContinuousMultilinearMap (iteratedFDeriv ℝ k f x)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))

theorem d_entry (ha : DifferentiableAt ℝ A x) (l j : Fin m) (w : TotalModel n m) :
    fderiv ℝ (entry A l j) x w = fderiv ℝ A x w (axis j) l := by
  have hf := ha.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) x (𝕜 := ℝ))
  have d := (evalC l).hasFDerivAt.comp x hf
  change fderiv ℝ (evalC l ∘ (fun z => A z (axis j))) x w = _
  rw [d.fderiv]
  simp [evalC]

theorem d_component {f : TotalModel n m → Coord m} (hf : DifferentiableAt ℝ f x)
    (l : Fin m) (w : TotalModel n m) :
    fderiv ℝ (fun z => f z l) x w = fderiv ℝ f x w l := by
  change fderiv ℝ (evalC l ∘ f) x w = _
  rw [((evalC l).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem curl_entry (ha : DifferentiableAt ℝ A x) (l i j : Fin m) :
    curl (box n m) (entry A l) i j x =
      (2:ℂ)⁻¹ * I * (minus (standard m) A x (axis i) (axis j) -
        minus (standard m) A x (axis j) (axis i)) l := by
  have eq (u : Fin m) :
      (box n m).axis u = ((0,axis u) : TotalModel n m) := rfl
  have ie (u : Fin m) :
      I • (box n m).axis u = ((0,I • axis u) : TotalModel n m) := by
    rw [eq,Prod.smul_mk,smul_zero]
  unfold curl bar
  simp only [NonlinearHodge.PaperGeometry.LocalDolbeault.dbar,
    NonlinearHodge.PaperGeometry.LocalDolbeault.antiPart_apply,
    d_entry ha,ie]
  simp only [eq,minus,standard_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp only [I_sq]
  ring

theorem standard_norm (m : ℕ) : ‖standard m‖ ≤ 1 := by
  refine (standard m).opNorm_le_bound zero_le_one ?_
  intro v
  rw [standard_apply,norm_smul,norm_I]

theorem curl_entry_bound (ha : DifferentiableAt ℝ A x)
    (hc : Compatible (standard m) A x) (l i j : Fin m) :
    ‖curl (box n m) (entry A l) i j x‖ ≤ 2 * ‖fderiv ℝ A x‖ * ‖A x‖ := by
  have he := hc.bound (axis i) (axis j)
  rw [curl_entry ha,norm_mul,norm_mul,norm_inv,Complex.norm_two,norm_I,mul_one]
  refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ l).trans he) (by positivity)).trans ?_
  calc
    _ ≤ (2:ℝ)⁻¹ * (4 * 1 * ‖fderiv ℝ A x‖ * ‖A x‖ * 1 * 1) := by
      gcongr
      · exact standard_norm m
      · exact axis_norm i
      · exact axis_norm j
    _ = _ := by ring

theorem bar_component {f : TotalModel n m → Coord m} (hf : DifferentiableAt ℝ f x)
    (l i : Fin m) :
    bar ((box n m).axis i) (fun z => f z l) x =
      antiPart (standard m) (verticalD f x) (axis i) l := by
  have he : I • (box n m).axis i = ((0,I • axis i) : TotalModel n m) := by
    change I • ((0,axis i) : TotalModel n m) = _
    rw [Prod.smul_mk,smul_zero]
  unfold bar
  simp only [NonlinearHodge.PaperGeometry.LocalDolbeault.dbar,
    NonlinearHodge.PaperGeometry.LocalDolbeault.antiPart_apply,d_component hf,he]
  rw [show (box n m).axis i = ((0,axis i) : TotalModel n m) from rfl]
  simp only [antiPart, smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,Pi.smul_apply,Pi.add_apply,
    standard_apply,verticalD_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,
    smul_eq_mul]

theorem anti_standard (D : EndR m) (v : Coord m) :
    antiPart (standard m) D (I • v) = -(I • antiPart (standard m) D v) := by
  change antiPart (standard m) D (standard m v) = -(standard m (antiPart (standard m) D v))
  simp only [antiPart,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,standard_square,map_neg,map_smul,map_add]
  rw [← smul_neg,neg_add_rev,neg_neg,add_comm]

theorem anti_scalar {D : EndR m} (hD : ∀ v, D (I • v) = -(I • D v))
    (z : ℂ) (v : Coord m) : D (z • v) = conj z • D v := by
  have h (w : ℂ) (x : Coord m) :
      w • x = w.re • x + w.im • (I • x) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul,← add_smul,Complex.re_add_im]
  rw [h,h (conj z),map_add,map_smul,map_smul,hD,conj_re,conj_im,neg_smul,smul_neg]

theorem anti_bound {D : EndR m} (hD : ∀ v, D (I • v) = -(I • D v)) (hM : 0 ≤ M)
    (h : ∀ i, ‖D (axis i)‖ ≤ M) : ‖D‖ ≤ m*M := by
  refine D.opNorm_le_bound (by positivity) ?_
  intro v
  have hv : ∑ i, v i • axis i = v := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  calc
    ‖D v‖ = ‖∑ i, conj (v i) • D (axis i)‖ := by
      conv_lhs => rw [← hv,map_sum]
      simp_rw [anti_scalar hD]
    _ ≤ ∑ _i : Fin m, ‖v‖ * M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [norm_smul,Complex.norm_conj]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem curl_smooth (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ A U)
    (l i j : Fin m) : ContDiffOn ℝ ∞ (curl (box n m) (entry A l) i j) U := by
  have h (w : TotalModel n m) (k : Fin m) : ContDiffOn ℝ ∞ (bar w (entry A l k)) U := by
    have hs := (smooth_entry ha l k).fderiv_of_isOpen (m := ∞) ho (by simp)
    have hd (v : TotalModel n m) :
        ContDiffOn ℝ ∞ (fun y => fderiv ℝ (entry A l k) y v) U :=
      hs.clm_apply contDiffOn_const
    exact contDiffOn_const.mul ((hd w).add (contDiffOn_const.mul (hd (I • w))))
  exact (h _ j).sub (h _ i)

theorem norm_verticalD (f : TotalModel n m → Coord m) (x : TotalModel n m) :
    ‖verticalD f x‖ ≤ ‖fderiv ℝ f x‖ := by
  refine (verticalD f x).opNorm_le_bound (norm_nonneg _) ?_
  intro v
  rw [verticalD_apply]
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (fderiv ℝ f x).le_opNorm (0, v)

theorem vertical_minus {f : TotalModel n m → Coord m} (h : DifferentiableAt ℝ f x) :
    verticalD (fun z => z.2 - f z) x = shift (-verticalD f x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [verticalD_apply,fderiv_fun_sub differentiableAt_snd h,shift_apply,
    fderiv_snd,sub_apply,neg_apply,verticalD_apply]
  rfl

theorem anti_minus (D : EndR m) :
    antiPart (standard m) (-D) = -antiPart (standard m) D := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [antiPart,smul_apply,add_apply,comp_apply,neg_apply,map_neg,smul_neg,
    ← neg_add]


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
