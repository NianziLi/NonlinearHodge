import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiGraph
import Mathlib.Tactic.Linarith

/-! # One coordinate correction of a Beltrami graph

All operators are vertical differentials in a real product chart. If
D is the derivative of a correction u, its K-linear and K-antilinear
parts are denoted C and W. The new graph is computed for the actual
conjugated vertical tensor, with the base parameter left fixed. -/

noncomputable section
open ContinuousLinearMap
open scoped Topology ContDiff Manifold

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {m : ℕ}

def holPart (K D : EndR m) : EndR m :=
  (2 : ℝ)⁻¹ • (D - K.comp (D.comp K))

def antiPart (K D : EndR m) : EndR m :=
  (2 : ℝ)⁻¹ • (D + K.comp (D.comp K))

def shift (D : EndR m) : EndR m := ContinuousLinearMap.id ℝ _ + D

def push (D J : EndR m) : EndR m := (shift D).comp (J.comp (shift D).inverse)

def error (K A D : EndR m) : EndR m := holPart K D + (antiPart K D).comp A

def residue (K A D : EndR m) : EndR m := A + antiPart K D + (holPart K D).comp A

variable {K J A D : EndR m}

theorem shift_apply (D : EndR m) (v : Coord m) : shift D v = v + D v := rfl

theorem sum_parts (K D : EndR m) : holPart K D + antiPart K D = D := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [holPart,antiPart,smul_apply,sub_apply,add_apply]
  rw [← smul_add]
  have h (w : Coord m) : D v - w + (D v + w) = D v + D v := by abel
  rw [h,← two_smul ℝ (D v),smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]

theorem holPart_linear (hK : ∀ v, K (K v) = -v) (D : EndR m) (v : Coord m) :
    holPart K D (K v) = K (holPart K D v) := by
  simp only [holPart,smul_apply,sub_apply,comp_apply,map_smul,map_sub,hK,map_neg]
  abel_nf

theorem antiPart_antilinear (hK : ∀ v, K (K v) = -v) (D : EndR m) (v : Coord m) :
    antiPart K D (K v) = -K (antiPart K D v) := by
  simp only [antiPart,smul_apply,add_apply,comp_apply,map_smul,map_add,hK,map_neg]
  rw [← smul_neg]
  congr 1
  abel

theorem error_linear (hK : ∀ v, K (K v) = -v)
    (ha : ∀ v, A (K v) = -K (A v)) (D : EndR m) (v : Coord m) :
    shift (error K A D) (K v) = K (shift (error K A D) v) := by
  simp only [shift_apply,error,add_apply,comp_apply,holPart_linear hK,ha,map_neg,
    antiPart_antilinear hK,neg_neg,map_add]

theorem residue_antilinear (hK : ∀ v, K (K v) = -v)
    (ha : ∀ v, A (K v) = -K (A v)) (D : EndR m) (v : Coord m) :
    residue K A D (K v) = -K (residue K A D v) := by
  simp only [residue,add_apply,comp_apply,holPart_linear hK,ha,map_neg,
    antiPart_antilinear hK,map_add,neg_add]

theorem shift_split (K A D : EndR m) (v : Coord m) :
    shift D (v + A v) = shift (error K A D) v + residue K A D v := by
  have hv (x : Coord m) : D x = holPart K D x + antiPart K D x :=
    congrArg (fun L : EndR m => L x) (sum_parts K D).symm
  rw [shift_apply,map_add,hv v,hv (A v)]
  simp only [shift_apply,error,residue,add_apply,comp_apply]
  abel

private theorem invertible_of_surjective (L : EndR m) (hs : Function.Surjective L) :
    L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := LinearMap.injective_iff_surjective.mpr hs
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem shift_inverse (hl : ‖D‖ ≤ 1 / 2) :
    (shift D).IsInvertible ∧ ‖(shift D).inverse‖ ≤ 2 := by
  have h (v : Coord m) : ‖v‖ ≤ 2 * ‖shift D v‖ := by
    have b := (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg v))
    have k := norm_sub_le (shift D v) (D v)
    rw [shift_apply,add_sub_cancel_right] at k
    rw [shift_apply]
    linarith
  have inj : Function.Injective (shift D).toLinearMap := by
    intro v w e
    change shift D v = shift D w at e
    have b := h (v-w)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  have hi := invertible_of_surjective (shift D) (LinearMap.injective_iff_surjective.mp inj)
  refine ⟨hi,(shift D).inverse.opNorm_le_bound zero_le_two ?_⟩
  intro v
  simpa only [hi.self_apply_inverse] using h ((shift D).inverse v)

theorem parts_bound (K D : EndR m) :
    ‖holPart K D‖ + ‖antiPart K D‖ ≤ (1 + ‖K‖ ^ 2) * ‖D‖ := by
  have e := (K.opNorm_comp_le (D.comp K)).trans
    (mul_le_mul_of_nonneg_left (D.opNorm_comp_le K) (norm_nonneg K))
  rw [holPart,antiPart,norm_smul,norm_smul,norm_inv, Real.norm_of_nonneg zero_le_two]
  linarith [norm_sub_le D (K.comp (D.comp K)),norm_add_le D (K.comp (D.comp K))]

theorem push_shift (hi : (shift D).IsInvertible) (J : EndR m) (v : Coord m) :
    push D J (shift D v) = shift D (J v) := by
  rw [push,comp_apply,comp_apply,hi.inverse_apply_self]

theorem push_square (hi : (shift D).IsInvertible) (hJ : ∀ v, J (J v) = -v) (v : Coord m) :
    push D J (push D J v) = -v := by
  obtain ⟨w,rfl⟩ := hi.surjective v
  rw [push_shift hi, push_shift hi, hJ, map_neg]

/-- Projection onto the K-linear part of the transformed frame. -/
theorem frame_push (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hf : (frame K J).IsInvertible) (hd : (shift D).IsInvertible) (v : Coord m) :
    let A := graph K J
    frame K (push D J) (shift D (v + A v)) = shift (error K A D) v := by
  intro A
  have ha := graph_antilinear hK hJ hf
  rw [frame_apply,push_shift hd,graph_intertwines hK hJ hf,
    shift_split K _ D v,shift_split K _ D (K v),error_linear hK ha,
    residue_antilinear hK ha,map_add,map_neg,hK,hK]
  have calc1 (a b : Coord m) : (2 : ℝ)⁻¹ • (a + b - (-a + - -b)) = a := by
    rw [show a + b - (-a + - -b) = a + a by abel,← two_smul ℝ a,
      smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]
  exact calc1 _ _

theorem graph_push (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hf : (frame K J).IsInvertible) (hd : (shift D).IsInvertible)
    (he : (shift (error K (graph K J) D)).IsInvertible) :
    (frame K (push D J)).IsInvertible ∧
    graph K (push D J) =
      (residue K (graph K J) D).comp (shift (error K (graph K J) D)).inverse := by
  have hi : (frame K (push D J)).IsInvertible := by
    apply invertible_of_surjective
    intro w
    obtain ⟨v,rfl⟩ := he.surjective w
    exact ⟨_, frame_push hK hJ hf hd v⟩
  refine ⟨hi, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := he.surjective w
  have h := congrArg (frame K (push D J)).inverse (frame_push hK hJ hf hd v)
  rw [hi.inverse_apply_self, shift_split K _ D] at h
  rw [graph_apply,comp_apply,he.inverse_apply_self,← h,add_sub_cancel_left]

theorem error_bound (ha : ‖A‖ ≤ 1) (K D : EndR m) :
    ‖error K A D‖ ≤ ‖holPart K D‖ + ‖antiPart K D‖ := by
  rw [error]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (((antiPart K D).opNorm_comp_le A).trans (mul_le_of_le_one_right
      (norm_nonneg _) ha)))

theorem residue_bound (K A D : EndR m) :
    ‖residue K A D‖ ≤ ‖A + antiPart K D‖ + ‖holPart K D‖ * ‖A‖ := by
  rw [residue]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((holPart K D).opNorm_comp_le A))

/-- If the antiholomorphic derivative approximately cancels the old
coefficient, the new coefficient is bounded by twice the linear
residual plus twice the product of the two first-order errors. -/
theorem verticalBeltramiCorrection (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hf : (frame K J).IsInvertible) (ha : ‖graph K J‖ ≤ 1)
    (hd : (1 + ‖K‖ ^ 2) * ‖D‖ ≤ 1 / 2) :
    let A := graph K J
    let H := shift (error K A D)
    let T := push D J
    (shift D).IsInvertible ∧ ‖(shift D).inverse‖ ≤ 2 ∧
    (∀ v, T (T v) = -v) ∧ (frame K T).IsInvertible ∧
    H.IsInvertible ∧ ‖H.inverse‖ ≤ 2 ∧
    graph K T = (residue K A D).comp H.inverse ∧
    ‖graph K T‖ ≤ 2 * (‖A + antiPart K D‖ + ‖holPart K D‖ * ‖A‖) := by
  have h := (parts_bound K D).trans hd
  have b : ‖D‖ ≤ 1 / 2 := by
    calc
      ‖D‖ = ‖holPart K D + antiPart K D‖ := congrArg norm (sum_parts K D).symm
      _ ≤ _ := (norm_add_le _ _).trans h
  obtain ⟨h₁,b₁⟩ := shift_inverse b
  obtain ⟨h₂,b₂⟩ := shift_inverse ((error_bound ha K D).trans h)
  obtain ⟨h₃,e₃⟩ := graph_push hK hJ hf h₁ h₂
  refine ⟨h₁,b₁,push_square h₁ hJ,h₃,h₂,b₂,e₃,?_⟩
  rw [e₃,mul_comm]
  exact ((residue K (graph K J) D).opNorm_comp_le _).trans
    (mul_le_mul (residue_bound K _ D) b₂ (norm_nonneg _) (by positivity))

section Naturality

variable {n : ℕ} {J₀ J₁ : Field n m}
  {φ : TotalModel n m → Coord m} {p : TotalModel n m}

/-- A base-preserving change of coordinates. -/
def over (φ : TotalModel n m → Coord m) (p : TotalModel n m) : TotalModel n m :=
  (p.1, φ p)

def verticalD (φ : TotalModel n m → Coord m) (p : TotalModel n m) : EndR m :=
  (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ _ _)

private def verticalH (φ : TotalModel n m → Coord m) (p : TotalModel n m)
    (u v : Coord m) : Coord m := fderiv ℝ (fderiv ℝ φ) p (0,u) (0,v)

theorem verticalD_apply (φ : TotalModel n m → Coord m) (p : TotalModel n m)
    (v : Coord m) : verticalD φ p v = fderiv ℝ φ p (0,v) := rfl

private theorem derivative_change (hφ : ContDiffAt ℝ ∞ φ p)
    (h₀ : DifferentiableAt ℝ J₀ p) (h₁ : DifferentiableAt ℝ J₁ (over φ p))
    (he : ∀ᶠ q in 𝓝 p, ∀ v, J₁ (over φ q) (verticalD φ q v) = verticalD φ q (J₀ q v))
    (v w : Coord m) :
    fderiv ℝ J₁ (over φ p) (0,verticalD φ p v) (verticalD φ p w) =
      verticalD φ p (fderiv ℝ J₀ p (0,v) w) +
      verticalH φ p v (J₀ p w) - J₁ (over φ p) (verticalH φ p v w) := by
  have dφ := (hφ.differentiableAt (by simp)).hasFDerivAt
  have d₂ := ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have dp := (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.prodMk dφ
  have dJ := h₁.hasFDerivAt.comp p dp
  have dv := d₂.clm_apply
    (hasFDerivAt_const ((0,w) : TotalModel n m) p (𝕜 := ℝ))
  have l := dJ.clm_apply dv
  have r := d₂.clm_apply ((hasFDerivAt_const (0 : Coord n) p (𝕜 := ℝ)).prodMk
    (h₀.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))))
  have ee : (fun q => fderiv ℝ φ q (0,J₀ q w)) =ᶠ[𝓝 p]
      fun q => J₁ (over φ q) (fderiv ℝ φ q (0,w)) :=
    he.mono fun _ ht => (ht w).symm
  have eq := (l.congr_of_eventuallyEq ee).unique r
  have eq' := congrArg (fun L : TotalModel n m →L[ℝ] Coord m => L (0,v)) eq
  simp only [Function.comp_apply,comp_apply,ContinuousLinearMap.prod_apply,
    flip_apply,add_apply,zero_apply,map_zero,zero_add] at eq'
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm _ (J₁ _ _)]
  exact eq'

/-- Naturality uses symmetry of the real second derivative only in the
vertical slots. There is no holomorphic dependence on the base. -/
theorem verticalNijenhuis_natural (hφ : ContDiffAt ℝ ∞ φ p)
    (h₀ : DifferentiableAt ℝ J₀ p) (h₁ : DifferentiableAt ℝ J₁ (over φ p))
    (he : ∀ᶠ q in 𝓝 p, ∀ v, J₁ (over φ q) (verticalD φ q v) = verticalD φ q (J₀ q v))
    (v w : Coord m) :
    verticalNijenhuis J₁ (over φ p) (verticalD φ p v) (verticalD φ p w) =
      verticalD φ p (verticalNijenhuis J₀ p v w) := by
  have sym (a b : Coord m) : verticalH φ p a b = verticalH φ p b a :=
    hφ.isSymmSndFDerivAt (by simp) (0,a) (0,b)
  have h := Filter.Eventually.self_of_nhds he
  have d := derivative_change hφ h₀ h₁ he
  dsimp only [verticalNijenhuis]
  rw [h,h,d,d,d,d]
  rw [sym (J₀ p v) (J₀ p w),sym (J₀ p v) w,sym (J₀ p w) v,sym v w]
  simp only [map_add,map_sub,h]
  abel


private theorem blockDerivative (hφ : ContDiffAt ℝ ∞ φ p)
    (hinj : (verticalD φ p).IsInvertible) :
    ∃ d : TotalModel n m ≃L[ℝ] TotalModel n m,
      HasFDerivAt (over φ) (d : TotalModel n m →L[ℝ] TotalModel n m) p := by
  let D := fderiv ℝ φ p
  let B : TotalModel n m →L[ℝ] TotalModel n m :=
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).prod D
  have hb : Function.Injective B := by
    intro x y h
    have h₁ : x.1 = y.1 := by exact (show (B x).1 = (B y).1 from congrArg Prod.fst h)
    have h₂ : D x = D y := by exact (show (B x).2 = (B y).2 from congrArg Prod.snd h)
    apply Prod.ext h₁
    apply hinj.injective
    change D (0,x.2) = D (0,y.2)
    rw [← sub_eq_zero,← map_sub]
    have s : ((0 : Coord n),x.2) - (0,y.2) = x - y := by
      apply Prod.ext
      · change (0 : Coord n) - 0 = x.1 - y.1
        rw [h₁,sub_self,sub_self]
      · rfl
    rw [s,map_sub,h₂,sub_self]
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hb
  let d := (LinearEquiv.ofBijective B.toLinearMap ⟨hb,hs⟩).toContinuousLinearEquiv
  exact ⟨d,(ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.prodMk
    (hφ.differentiableAt (by simp)).hasFDerivAt⟩

theorem local_push (hφ : ContDiffAt ℝ ∞ φ p)
    (hinj : (verticalD φ p).IsInvertible) (hJ : ContDiffAt ℝ ∞ J₀ p) :
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m),
      p ∈ e.source ∧ (⇑e = over φ) ∧ ContDiffAt ℝ ∞ e.symm (over φ p) ∧
      ∃ J' : Field n m, ContDiffAt ℝ ∞ J' (over φ p) ∧
        ∀ᶠ q in 𝓝 p, ∀ v, J' (over φ q) (verticalD φ q v) =
          verticalD φ q (J₀ q v) := by
  obtain ⟨d,hd⟩ := blockDerivative hφ hinj
  have hf : ContDiffAt ℝ ∞ (over φ) p := contDiffAt_fst.prodMk hφ
  let e := hf.toOpenPartialHomeomorph (over φ) hd (by simp)
  have hp : p ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hs : ContDiffAt ℝ ∞ e.symm (over φ p) := hf.to_localInverse hd (by simp)
  let B := verticalD φ
  let F := fun q => (B q).comp ((J₀ q).comp (B q).inverse)
  have hb : ContDiffAt ℝ ∞ B p :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hc : ContDiffAt ℝ ∞ F p :=
    hb.clm_comp (hJ.clm_comp (hinj.contDiffAt_map_inverse.comp p hb))
  have hcf : ContDiffAt ℝ ∞ F (e.symm (over φ p)) := by
    change ContDiffAt ℝ ∞ F (e.symm (e p))
    rw [e.left_inv hp]
    exact hc
  refine ⟨e,hp,rfl,hs,F ∘ e.symm,hcf.comp (over φ p) hs,?_⟩
  have hi : ∀ᶠ q in 𝓝 p, (B q).IsInvertible :=
    hb.continuousAt.eventually hinj.eventually_nhds
  filter_upwards [hi,e.open_source.mem_nhds hp] with q hq hq' v
  change F (e.symm (e q)) (B q v) = B q (J₀ q v)
  rw [e.left_inv hq']
  unfold F
  rw [comp_apply,comp_apply,hq.inverse_apply_self]

end Naturality

/-- One step in parameterized vertical coordinates. The shifted chart is
a genuine local change of variables over the base, with an actual inverse.
The estimate and the compatibility equation apply to its new tensor. -/
theorem verticalBeltramiStep {n : ℕ} {J₀ : Field n m}
    {φ : TotalModel n m → Coord m} {p : TotalModel n m} (hK : ∀ v, K (K v) = -v)
    (hJ : ContDiffAt ℝ ∞ J₀ p) (hs : ∀ v, J₀ p (J₀ p v) = -v)
    (hn : ∀ v w, verticalNijenhuis J₀ p v w = 0)
    (hf : (frame K (J₀ p)).IsInvertible) (ha : ‖graph K (J₀ p)‖ ≤ 1)
    (hφ : ContDiffAt ℝ ∞ φ p) (ht : verticalD φ p = shift D)
    (hd : (1 + ‖K‖ ^ 2) * ‖D‖ ≤ 1 / 2) :
    let A := graph K (J₀ p)
    let H := shift (error K A D)
    let y := over φ p
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m),
      p ∈ e.source ∧ (⇑e = over φ) ∧ ContDiffAt ℝ ∞ e.symm y ∧
      ∃ J' : Field n m, ContDiffAt ℝ ∞ J' y ∧
        (∀ᶠ q in 𝓝 p, ∀ v, J' (over φ q) (verticalD φ q v) =
          verticalD φ q (J₀ q v)) ∧
        (∀ v, J' y (J' y v) = -v) ∧ (∀ v w, verticalNijenhuis J' y v w = 0) ∧
        (frame K (J' y)).IsInvertible ∧
        Compatible K (fun q => graph K (J' q)) y ∧
        H.IsInvertible ∧ ‖H.inverse‖ ≤ 2 ∧
        graph K (J' y) = (residue K A D).comp H.inverse ∧
        ‖graph K (J' y)‖ ≤ 2 * (‖A + antiPart K D‖ + ‖holPart K D‖ * ‖A‖) := by
  obtain ⟨ht',_,hs',hf',hi,hb,heq,bound⟩ := verticalBeltramiCorrection hK hs hf ha hd
  have hinj : (verticalD φ p).IsInvertible := ht.symm ▸ ht'
  obtain ⟨e,hp,ef,sinv,J',sm,changeJ⟩ := local_push hφ hinj hJ
  have center : J' (over φ p) = push D (J₀ p) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := ht'.surjective v
    have h := Filter.Eventually.self_of_nhds changeJ u
    rw [ht] at h
    rw [push_shift ht']
    exact h
  have nz : ∀ v w, verticalNijenhuis J' (over φ p) v w = 0 := by
    intro v w
    obtain ⟨v',rfl⟩ := hinj.surjective v
    obtain ⟨w',rfl⟩ := hinj.surjective w
    rw [verticalNijenhuis_natural hφ (hJ.differentiableAt (by simp))
      (sm.differentiableAt (by simp)) changeJ, hn, map_zero]
  rw [← center] at hs' hf' heq bound
  exact ⟨e,hp,ef,sinv,J',sm,changeJ,hs',nz,hf',
    (compatible_iff hK sm hs' hf').mpr nz,hi,hb,heq,bound⟩

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
end
