import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSmoothFrames
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameTrace
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenTranslation
import Mathlib

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic LocalCompactness CompactRealFormMetricDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Bounds needed by the frozen heat operator in Euclidean space.
The frame and all its derivatives are constant or zero off a compact set. -/
structure BoundedFrame (A : E → E ≃L[ℝ] E) (L : ℝ) : Prop where
  one : 1 ≤ L
  size : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L
  inverse : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L
  jacobian : ∀ x, FirstBound (weight A) x L
  lip : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖
  smooth : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap)
  smoothInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap)
  smoothJac : ContDiff ℝ ∞ (weight A)
  eventual : ∃ c T, ∀ x, T ≤ ‖x‖ → A x = c

omit [FiniteDimensional ℝ E] in
lemma BoundedFrame.enlarge {A : E → E ≃L[ℝ] E} {L L' : ℝ} (h : BoundedFrame A L)
    (hl : L ≤ L') : BoundedFrame A L' where
  one := h.one.trans hl
  size x := (h.size x).trans hl
  inverse x := ⟨(h.inverse x).diff,(h.inverse x).val.trans hl,(h.inverse x).der.trans hl⟩
  jacobian x := ⟨(h.jacobian x).diff,(h.jacobian x).val.trans hl,(h.jacobian x).der.trans hl⟩
  lip x y := (h.lip x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  smooth := h.smooth
  smoothInv := h.smoothInv
  smoothJac := h.smoothJac
  eventual := h.eventual

theorem smoothConstantOutside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f)
    {c : F} {T : ℝ} (h : ∀ x, T ≤ ‖x‖ → f x = c) :
    ∃ M, ∀ L, M ≤ L → ∀ x, FirstBound f x L := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) T).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0:E) T).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max (max M N) ‖c‖,?_⟩
  intro L hL x
  have hc := (max_le_iff.mp hL).2
  rcases le_or_gt ‖x‖ T with hx | hx
  · have hm : x ∈ closedBall (0:E) T := by simpa using hx
    exact ⟨hf.differentiable (by simp) x,(hM x hm).trans (le_max_left _ _ |>.trans
      (max_le_iff.mp hL).1),(hN x hm).trans (le_max_right _ _ |>.trans (max_le_iff.mp hL).1)⟩
  · have he : f =ᶠ[𝓝 x] fun _ => c :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => h y hy.le
    refine ⟨hf.differentiable (by simp) x,by rwa [h x hx.le],?_⟩
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact (norm_nonneg _).trans hc

private lemma smoothWeight {A : E → E ≃L[ℝ] E}
    (h : ContDiff ℝ ∞ (fun y => (A y).symm.toContinuousLinearMap)) :
    ContDiff ℝ ∞ (weight A) := by
  let b := Module.finBasis ℝ E
  have e (x : E) : (A x).symm.toContinuousLinearMap.det =
      (LinearMap.toMatrix b b (A x).symm.toLinearEquiv.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  unfold weight
  apply ContDiff.abs
  · simp_rw [e,Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro i _
    exact (b.coord _).toContinuousLinearMap.contDiff.comp (h.clm_apply contDiff_const)
  · intro x
    rw [e]
    exact ((A x).symm.toLinearEquiv.isUnit_det b b).ne_zero

theorem boundedFrame_of_eventual {A : E → E ≃L[ℝ] E}
    (ha : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hi : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    {c : E ≃L[ℝ] E} {T : ℝ} (hc : ∀ x, T ≤ ‖x‖ → A x = c) :
    ∃ L, BoundedFrame A L := by
  have hw := smoothWeight hi
  obtain ⟨a,ha'⟩ := smoothConstantOutside ha (c := c.toContinuousLinearMap) (T := T)
    (fun x hx => by rw [hc x hx])
  obtain ⟨b,hb'⟩ := smoothConstantOutside hi (c := c.symm.toContinuousLinearMap) (T := T)
    (fun x hx => by rw [hc x hx])
  obtain ⟨d,hd'⟩ := smoothConstantOutside hw (c := |c.symm.toContinuousLinearMap.det|) (T := T)
    (fun x hx => by rw [weight,hc x hx])
  let L := max (max (1:ℝ) a) (max b d)
  have haL := ha' L (le_max_of_le_left (le_max_right _ _))
  refine ⟨L,le_max_of_le_left (le_max_left _ _),fun x => (haL x).val,
    hb' _ (le_max_of_le_right (le_max_left _ _)),hd' _ (le_max_of_le_right (le_max_right _ _)),
    ?_,ha,hi,hw,c,T,hc⟩
  intro x y
  exact (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (haL z).diff) (fun z _ => (haL z).der) (mem_univ y) (mem_univ x)

/-- A radial cutoff equal to the identity in a smaller ball and to
the center outside a larger ball. Its entire image lies in the larger
closed ball, so it can be used for coefficients in an open cone. -/
theorem smoothRadialCut (c : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ q : E → E, ContDiff ℝ ∞ q ∧ (∀ x, q x ∈ closedBall c R) ∧
      (∀ x ∈ closedBall c r, q x = x) ∧ ∀ x, R + ‖c‖ ≤ ‖x‖ → q x = c := by
  let b : ContDiffBump c := ⟨r,R,hr,hR⟩
  let q := fun x : E => c + b x • (x-c)
  have hz (x) (hx : R ≤ dist x c) : q x = c := by
    unfold q
    rw [b.zero_of_le_dist hx,zero_smul,add_zero]
  refine ⟨q,contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)),?_,?_,?_⟩
  · intro x
    rcases le_or_gt R (dist x c) with hx | hx
    · rw [hz x hx]
      exact mem_closedBall_self (hr.trans hR).le
    rw [mem_closedBall,dist_eq_norm]
    unfold q
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
      (by rw [← dist_eq_norm]; exact hx.le)
  · intro x hx
    unfold q
    rw [b.one_of_mem_closedBall hx,one_smul,add_sub_cancel]
  · intro x hx
    apply hz
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le x c]

/-- Extension of an arbitrary smooth coefficient, with a single
bound for its value and first derivative on the entire model space. -/
theorem extendCoefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (c : E) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hf : ∀ x ∈ closedBall c R, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f (closedBall c r) ∧
      (∀ x, R + ‖c‖ ≤ ‖x‖ → g x = f c) ∧ ∃ L, ∀ x, FirstBound g x L := by
  obtain ⟨q,hq,hb,he,hz⟩ := smoothRadialCut c hr hR
  have hg : ContDiff ℝ ∞ (f ∘ q) := contDiff_iff_contDiffAt.mpr fun x =>
    (hf _ (hb x)).comp x hq.contDiffAt
  have ht : ∀ x, R + ‖c‖ ≤ ‖x‖ → (f ∘ q) x = f c := fun _ hx => congrArg f (hz _ hx)
  obtain ⟨L,hL⟩ := smoothConstantOutside hg ht
  exact ⟨_,hg,fun _ hx => congrArg f (he _ hx),ht,L,hL _ le_rfl⟩

local notation "N" => Fin (Module.finrank ℝ E)

private theorem assemble_frame (e : OrthonormalBasis N ℝ E)
    {U : Set E} (M : MovingFrame E N U) (hM : SmoothOrthonormal M)
    {q : E → E} (hq : ContDiff ℝ ∞ q) (hu : ∀ x, q x ∈ U) :
    ∃ A : E → E ≃L[ℝ] E, (∀ x i, A x (e i) = M.vec (q x) i) ∧
      (∀ x y, q x = q y → A x = A y) ∧
      ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap) ∧
      ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap) := by
  let T : E → E →ₗ[ℝ] E := fun x => e.toBasis.constr ℝ (M.vec (q x))
  let R : E → E →ₗ[ℝ] E := fun x =>
    ∑ i, (M.co (q x) i).toLinearMap.smulRight (e i)
  have ht (x : E) (i : N) : T x (e i) = M.vec (q x) i := e.toBasis.constr_basis _ _ _
  have hr (x v : E) : R x v = ∑ i, M.co (q x) i v • e i := by
    simp only [R,LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe]
  have tr (x : E) : (T x).comp (R x) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply,hr,map_sum,map_smul,ht,LinearMap.id_apply]
    exact M.expand _ (hu x) v
  have rt (x : E) : (R x).comp (T x) = LinearMap.id := by
    apply e.toBasis.ext
    intro i
    change R x (T x (e i)) = e i
    simp [ht,hr,M.dual _ (hu x)]
  let A := fun x => (LinearEquiv.ofLinearMap (T x) (R x) (tr x) (rt x)).toContinuousLinearEquiv
  refine ⟨A,ht,?_,?_,?_⟩
  · intro x y he
    apply ContinuousLinearEquiv.ext
    funext v
    change T x v = T y v
    unfold T
    rw [he]
  · apply contDiff_clm_apply_iff.mpr
    intro v
    have h (x : E) : T x v = ∑ i, (e.toBasis.repr v) i • M.vec (q x) i := by
      conv_lhs => rw [← e.toBasis.sum_repr v]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun i _ => congrArg ((e.toBasis.repr v) i • ·) (ht x i)
    change ContDiff ℝ ∞ (fun x => T x v)
    simp_rw [h]
    apply ContDiff.sum
    intro i _
    apply ContDiff.smul contDiff_const
    exact contDiff_iff_contDiffAt.mpr fun x => (hM _ (hu x) i).1.comp x hq.contDiffAt
  · apply contDiff_clm_apply_iff.mpr
    intro v
    change ContDiff ℝ ∞ (fun x => R x v)
    simp_rw [hr]
    apply ContDiff.sum
    intro i _
    refine ContDiff.smul ?_ contDiff_const
    exact contDiff_iff_contDiffAt.mpr fun x =>
      ((hM _ (hu x) i).2.comp x hq.contDiffAt).clm_apply contDiffAt_const

/-- Extend an orthonormal frame on a smaller chart ball to an invertible
smooth frame on all of E. The Jacobian is the absolute determinant of
the inverse frame used by the frozen kernel. -/
theorem extendMetricFrame (e : OrthonormalBasis N ℝ E) (c : E)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) {U : Set E} (hu : IsOpen U)
    (hb : closedBall c R ⊆ U) (g : E → Bil E)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (hs : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) :
    ∃ A : E → E ≃L[ℝ] E, (∃ L, BoundedFrame A L) ∧
      ∀ x ∈ closedBall c r, SpatialFrame g x (fun i => A x (e i)) := by
  obtain ⟨M,hM,_,hm⟩ := smoothFramesExist hu g hd hs hp
  obtain ⟨q,hq,hB,he,hz⟩ := smoothRadialCut c hr hR
  obtain ⟨A,ha,hcomp,hs',hi⟩ := assemble_frame e M hM hq (fun x => hb (hB x))
  refine ⟨A,boundedFrame_of_eventual hs' hi (c := A c) (T := R + ‖c‖)
    (fun x hx => hcomp x c ((hz x hx).trans (he _ (mem_closedBall_self hr.le)).symm)),?_⟩
  intro x hx
  have hy := hb (hB x)
  rw [he x hx] at hy
  simp_rw [ha,he x hx]
  exact frame_orthonormal M hm hy

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
