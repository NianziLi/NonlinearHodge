import NonlinearBKNMorphism.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel

/-! # The graph equation for an integrable vertical tensor

We work with the real product charts of the prescribed-time lifting theorem.
K is the fixed vertical complex structure at the center. Write B = 1 + A
for the inverse of (1 − KJ)/2. Then J B = B K and A is K-antilinear.
The Nijenhuis tensor is equivalent to a first-order compatibility equation
for A. Base parameters occur in the full real smoothness assumptions. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open ContinuousLinearMap

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ}

abbrev EndR (m : ℕ) := Coord m →L[ℝ] Coord m
abbrev Field (n m : ℕ) := TotalModel n m → EndR m

def frame (K J : EndR m) : EndR m :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ - K.comp J)

def graph (K J : EndR m) : EndR m :=
  (frame K J).inverse - ContinuousLinearMap.id ℝ _

theorem frame_apply (K J : EndR m) (v : Coord m) :
    frame K J v = (2 : ℝ)⁻¹ • (v - K (J v)) := rfl

theorem graph_apply (K J : EndR m) (v : Coord m) :
    graph K J v = (frame K J).inverse v - v := rfl

private theorem mid (v : Coord m) : (2 : ℝ)⁻¹ • (v + v) = v := by
  rw [← two_smul ℝ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem frame_center {K : EndR m} (hK : ∀ v, K (K v) = -v) :
    frame K K = ContinuousLinearMap.id ℝ _ := by
  ext v
  rw [frame_apply, hK, sub_neg_eq_add, mid, id_apply]

theorem graph_center {K : EndR m} (hK : ∀ v, K (K v) = -v) : graph K K = 0 := by
  rw [graph, frame_center hK, inverse_id, sub_self]

theorem frame_intertwines {K J : EndR m}
    (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v) (v : Coord m) :
    frame K J (J v) = K (frame K J v) := by
  rw [frame_apply, frame_apply, hJ, map_neg, map_smul, map_sub, hK]
  abel_nf

theorem graph_inverse (K J : EndR m) (v : Coord m) :
    v + graph K J v = (frame K J).inverse v := by
  rw [graph_apply]
  abel

theorem graph_intertwines {K J : EndR m}
    (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hi : (frame K J).IsInvertible) (v : Coord m) :
    J (v + graph K J v) = K v + graph K J (K v) := by
  rw [graph_inverse, graph_inverse]
  apply hi.injective
  rw [frame_intertwines hK hJ, hi.self_apply_inverse, hi.self_apply_inverse]

theorem graph_identity {K J : EndR m} (hK : ∀ v, K (K v) = -v)
    (hi : (frame K J).IsInvertible) (v : Coord m) :
    J (v + graph K J v) + K (graph K J v) = K v := by
  have e := hi.self_apply_inverse v
  rw [frame_apply] at e
  have h := congrArg (fun z : Coord m => (2 : ℝ) • K z) e
  rw [map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, map_sub,
    hK, sub_neg_eq_add, two_smul] at h
  rw [graph_inverse, graph_apply, map_sub]
  rw [← add_sub_assoc, add_comm (J _), h]
  abel

theorem graph_antilinear {K J : EndR m}
    (hK : ∀ v, K (K v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hi : (frame K J).IsInvertible) (v : Coord m) :
    graph K J (K v) = -K (graph K J v) := by
  have e := graph_identity hK hi v
  rw [graph_intertwines hK hJ hi, add_assoc] at e
  exact eq_neg_of_add_eq_zero_left (add_left_cancel (e.trans (add_zero _).symm))

theorem sum_injective {K J : EndR m} (hK : ∀ v, K (K v) = -v)
    (hi : (frame K J).IsInvertible) : Function.Injective (K + J) := by
  intro v w he
  have h := congrArg K he
  rw [add_apply,add_apply,map_add,map_add,hK,hK] at h
  apply hi.injective
  rw [frame_apply,frame_apply]
  congr 1
  exact (show v - K (J v) = -(-v + K (J v)) by abel).trans
    ((congrArg Neg.neg h).trans (by abel))

variable {K : EndR m} {J : Field n m} {U : Set (TotalModel n m)}
    {p : TotalModel n m}

theorem smoothFrame (K : EndR m) (hJ : ContDiffAt ℝ ∞ J p) :
    ContDiffAt ℝ ∞ (fun x => frame K (J x)) p := by
  have hc : ContDiffAt ℝ ∞ (fun x => K.comp (J x)) p :=
    contDiffAt_const.clm_comp hJ
  have hd : ContDiffAt ℝ ∞ (fun x => ContinuousLinearMap.id ℝ (Coord m) - K.comp (J x)) p :=
    contDiffAt_const.sub hc
  exact (show ContDiffAt ℝ ∞ (fun _ => (2 : ℝ)⁻¹) p from contDiffAt_const).smul hd

theorem smoothGraph (K : EndR m) (hJ : ContDiffAt ℝ ∞ J p)
    (hi : (frame K (J p)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun x => graph K (J x)) p :=
  (hi.contDiffAt_map_inverse.comp p (smoothFrame K hJ)).sub contDiffAt_const

/-- Differentiate the graph identity in an arbitrary total direction. -/
theorem derivative_graph_identity (hK : ∀ v, K (K v) = -v)
    (hJ : ContDiffAt ℝ ∞ J p) (hi : (frame K (J p)).IsInvertible)
    (u : TotalModel n m) (w : Coord m) :
    fderiv ℝ J p u (w + graph K (J p) w) =
      - (K + J p) (fderiv ℝ (fun x => graph K (J x)) p u w) := by
  let A := fun x => graph K (J x)
  have dj := (hJ.differentiableAt (by simp)).hasFDerivAt
  have da : HasFDerivAt A (fderiv ℝ A p) p :=
    ((smoothGraph K hJ hi).differentiableAt (by simp)).hasFDerivAt
  have cw := hasFDerivAt_const w p (𝕜 := ℝ)
  have ev : ∀ᶠ x in 𝓝 p, (frame K (J x)).IsInvertible :=
    (smoothFrame K hJ).continuousAt.eventually hi.eventually_nhds
  have eq : (fun _ => K w) =ᶠ[𝓝 p] fun x => J x (w + A x w) + K (A x w) := by
    filter_upwards [ev] with x hx
    exact (graph_identity hK hx w).symm
  have dav := da.clm_apply cw
  have d := (dj.clm_apply (cw.add dav)).add ((hasFDerivAt_const K p (𝕜 := ℝ)).clm_apply dav)
  have h := (d.congr_of_eventuallyEq eq).unique (hasFDerivAt_const (K w) p (𝕜 := ℝ))
  have z := congrArg (fun L : TotalModel n m →L[ℝ] Coord m => L u) h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    add_apply,zero_apply,map_zero,zero_add,add_zero] at z
  apply eq_neg_of_add_eq_zero_left
  rw [add_apply]
  change fderiv ℝ J p u (w + A p w) + (K (fderiv ℝ A p u w) +
    J p (fderiv ℝ A p u w)) = 0
  rw [add_comm (K _), ← add_assoc, add_comm _ (J p _)]
  exact z

/-- The unnormalized deformed antiholomorphic derivative, with values in the
center complex structure K. -/
def twist (K : EndR m) (A : Field n m) (p : TotalModel n m) (v w : Coord m) :
    Coord m :=
  fderiv ℝ A p (0, K v + A p (K v)) w -
    K (fderiv ℝ A p (0, v + A p v) w)

theorem nijenhuis_graph (hK : ∀ v, K (K v) = -v)
    (hJ : ContDiffAt ℝ ∞ J p) (hs : ∀ v, J p (J p v) = -v)
    (hi : (frame K (J p)).IsInvertible) (v w : Coord m) :
    let A := fun x => graph K (J x)
    verticalNijenhuis J p (v + A p v) (w + A p w) =
      (K + J p) (twist K A p w v - twist K A p v w) := by
  dsimp only [verticalNijenhuis,twist]
  simp only [graph_intertwines hK hs hi, derivative_graph_identity hK hJ hi,
    add_apply, map_add, map_sub, map_neg, hK, hs]
  abel

theorem integrable_iff_symmetric (hK : ∀ v, K (K v) = -v)
    (hJ : ContDiffAt ℝ ∞ J p) (hs : ∀ v, J p (J p v) = -v)
    (hi : (frame K (J p)).IsInvertible) :
    (∀ v w, verticalNijenhuis J p v w = 0) ↔
      ∀ v w, twist K (fun x => graph K (J x)) p v w =
        twist K (fun x => graph K (J x)) p w v := by
  constructor
  · intro hn v w
    apply sub_eq_zero.mp
    apply sum_injective hK hi
    rw [map_zero, ← nijenhuis_graph hK hJ hs hi w v, hn]
  · intro hm v w
    obtain ⟨v',rfl⟩ := hi.inverse.surjective v
    obtain ⟨w',rfl⟩ := hi.inverse.surjective w
    rw [← graph_inverse, ← graph_inverse, nijenhuis_graph hK hJ hs hi, hm, sub_self, map_zero]

/-- Unnormalized vertical Wirtinger derivatives of the tensor. -/
def plus (K : EndR m) (A : Field n m) (p : TotalModel n m) (v w : Coord m) :
    Coord m :=
  fderiv ℝ A p (0, K v) w + K (fderiv ℝ A p (0, v) w)

def minus (K : EndR m) (A : Field n m) (p : TotalModel n m) (v w : Coord m) :
    Coord m :=
  fderiv ℝ A p (0, K v) w - K (fderiv ℝ A p (0, v) w)

theorem twist_eq {A : Field n m} (ha : ∀ v, A p (K v) = -K (A p v))
    (v w : Coord m) :
    twist K A p v w = minus K A p v w - plus K A p (A p v) w := by
  unfold twist minus plus
  rw [ha, ← sub_eq_add_neg,
    show ((0, K v - K (A p v)) : TotalModel n m) = (0, K v) - (0, K (A p v))
      by simp,
    show ((0, v + A p v) : TotalModel n m) = (0, v) + (0, A p v) by simp]
  simp only [map_sub, map_add, sub_apply, add_apply]
  abel

/-- Maurer–Cartan equation for the vertical graph coefficient. -/
def Compatible (K : EndR m) (A : Field n m) (p : TotalModel n m) : Prop :=
  ∀ v w, minus K A p v w - minus K A p w v =
    plus K A p (A p v) w - plus K A p (A p w) v

theorem compatible_iff (hK : ∀ v, K (K v) = -v)
    (hJ : ContDiffAt ℝ ∞ J p) (hs : ∀ v, J p (J p v) = -v)
    (hi : (frame K (J p)).IsInvertible) :
    Compatible K (fun x => graph K (J x)) p ↔
      ∀ v w, verticalNijenhuis J p v w = 0 := by
  rw [integrable_iff_symmetric hK hJ hs hi]
  have h := graph_antilinear hK hs hi
  unfold Compatible
  refine forall_congr' fun v => forall_congr' fun w => ?_
  rw [twist_eq h, twist_eq h]
  exact sub_eq_sub_iff_sub_eq_sub

/-- Twice the standard Beltrami expression on a real-linear differential D. -/
def equation (K A D : EndR m) (v : Coord m) : Coord m :=
  D v + Complex.I • D (K v) + (D (A v) - Complex.I • D (K (A v)))

theorem equation_iff {K J : EndR m}
    (hK : ∀ v, K (K v) = -v) (hs : ∀ v, J (J v) = -v)
    (hi : (frame K J).IsInvertible) (D : EndR m) :
    (∀ v, equation K (graph K J) D v = 0) ↔
      ∀ v, D (J v) = Complex.I • D v := by
  have eq (v : Coord m) :
      equation K (graph K J) D v =
        D ((frame K J).inverse v) + Complex.I • D (J ((frame K J).inverse v)) := by
    rw [equation, ← graph_inverse, graph_intertwines hK hs hi,
      graph_antilinear hK hs hi]
    simp only [map_add,map_neg,smul_add,smul_neg]
    abel
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := hi.inverse.surjective v
    have e := h u
    rw [eq] at e
    have l := congrArg (fun x : Coord m => Complex.I • x) e
    simp only [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero] at l
    exact (sub_eq_zero.mp ((sub_eq_add_neg _ _).trans l)).symm
  · intro h v
    rw [eq,h,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]

private theorem derivative_bound (A : Field n m) (p : TotalModel n m)
    (v w : Coord m) :
    ‖fderiv ℝ A p (0,v) w‖ ≤ ‖fderiv ℝ A p‖ * ‖v‖ * ‖w‖ := by
  have h := (fderiv ℝ A p).le_opNorm (0,v)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
  exact ((fderiv ℝ A p (0,v)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem plus_bound (K : EndR m) (A : Field n m) (p : TotalModel n m)
    (v w : Coord m) :
    ‖plus K A p (A p v) w‖ ≤
      2 * ‖K‖ * ‖fderiv ℝ A p‖ * ‖A p‖ * ‖v‖ * ‖w‖ := by
  have h := (A p).le_opNorm v
  have k := (K.le_opNorm (A p v)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  unfold plus
  refine (norm_add_le _ _).trans ?_
  have h₁ := (derivative_bound A p _ w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (norm_nonneg (fderiv ℝ A p))) (norm_nonneg _))
  have h₂ := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((derivative_bound A p _ w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg (fderiv ℝ A p))) (norm_nonneg w)))
    (norm_nonneg K))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The standard antiholomorphic curl is at most quadratic in the
coefficient and its first derivative, uniformly in the base parameter. -/
theorem Compatible.bound {A : Field n m} (h : Compatible K A p) (v w : Coord m) :
    ‖minus K A p v w - minus K A p w v‖ ≤
      4 * ‖K‖ * ‖fderiv ℝ A p‖ * ‖A p‖ * ‖v‖ * ‖w‖ := by
  rw [h v w]
  exact (norm_sub_le _ _).trans
    ((add_le_add (plus_bound K A p v w) (plus_bound K A p w v)).trans_eq (by ring))

/-- In any parameterized family, the graph can be made uniformly small
near a center. The neighborhood is open in base and fiber together. -/
theorem local_graph (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let K := J p
    let A := fun x => graph K (J x)
    A p = 0 ∧ ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ A V ∧
      ∀ q ∈ V, ‖A q‖ < ε ∧ (frame K (J q)).IsInvertible ∧
        (∀ v, A q (K v) = -K (A q v)) ∧
        (∀ v, J q (v + A q v) = K v + A q (K v)) ∧
        Compatible K A q ∧
        ∀ D, (∀ v, equation K (A q) D v = 0) ↔
          ∀ v, D (J q v) = Complex.I • D v := by
  intro K A
  have hK : ∀ v, K (K v) = -v := hs p hp
  have center : A p = 0 := graph_center hK
  have jj : ∀ q ∈ U, ContDiffAt ℝ ∞ J q := ho.contDiffOn_iff.mp hJ
  have hF : (frame K (J p)).IsInvertible := by
    change (frame K K).IsInvertible
    rw [frame_center hK]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have ev : ∀ᶠ q in 𝓝 p, q ∈ U ∧ (frame K (J q)).IsInvertible ∧ ‖A q‖ < ε := by
    have low : ‖A p‖ < ε := by rw [center,norm_zero]; exact hε
    exact inter_mem (ho.mem_nhds hp) (inter_mem
      ((smoothFrame K (jj p hp)).continuousAt.eventually hF.eventually_nhds)
      ((smoothGraph K (jj p hp) hF).continuousAt.norm.eventually (gt_mem_nhds low)))
  obtain ⟨V, sub, ov, pv⟩ := mem_nhds_iff.mp ev
  have ix : ∀ q ∈ V, q ∈ U ∧ (frame K (J q)).IsInvertible ∧ ‖A q‖ < ε :=
    fun _ hv => sub hv
  refine ⟨center,V,fun q hq => (ix q hq).1,ov,pv,?_,?_⟩
  · exact ov.contDiffOn_iff.mpr fun q hq =>
      smoothGraph K (jj q (ix q hq).1) (ix q hq).2.1
  · intro q hq
    obtain ⟨hu,hi,hsmall⟩ := ix q hq
    exact ⟨hsmall,hi,graph_antilinear hK (hs q hu) hi,
      graph_intertwines hK (hs q hu) hi,
      (compatible_iff hK (jj q hu) (hs q hu) hi).mpr (hn q hu),
      equation_iff hK (hs q hu) hi⟩

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
end
