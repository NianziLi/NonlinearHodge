import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set Filter ContinuousMap
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2700000

variable {X Y Z E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A continuous family of differentials defines one operator with values
in the uniform norm. -/
private def assemble (A : C(Y, X →L[ℝ] E)) : X →L[ℝ] C(Y,E) :=
  let L : X →ₗ[ℝ] C(Y,E) :=
    { toFun := fun v => ⟨fun y => A y v,A.continuous.clm_apply continuous_const⟩
      map_add' := by
        intro v w
        ext y
        exact (A y).map_add v w
      map_smul' := by
        intro r v
        ext y
        exact (A y).map_smul r v }
  L.mkContinuous ‖A‖ fun v => by
    apply (ContinuousMap.norm_le (L v) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
    intro y
    exact ((A y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm y) (norm_nonneg _))

/-- Uniform differentiability in a compact parameter. The derivative error
is bounded by the same ε on a ball independent of the parameter. -/
theorem hasFDerivAt_on_compact_parameter {W : Set X} (hW : IsOpen W)
    {F : X → C(Y,E)} {d : X → Y → X →L[ℝ] E}
    (hd : ContinuousOn (Function.uncurry d) (W ×ˢ univ))
    (h : ∀ x ∈ W, ∀ y : Y, HasFDerivAt (fun t => F t y) (d x y) x)
    {x : X} (hx : x ∈ W) :
    ∃ L : X →L[ℝ] C(Y,E), HasFDerivAt F L x ∧ ∀ v y, L v y = d x y v := by
  let A : X → C(Y,X →L[ℝ] E) := fun t => ContinuousMap.mkD (d t) 0
  have ha : ContinuousOn A W := ContinuousMap.continuousOn_mkD_of_uncurry d 0 hd
  have he {t : X} (ht : t ∈ W) (y : Y) : A t y = d t y :=
    ContinuousMap.mkD_apply_of_continuous (continuousOn_univ.mp (hd.uncurry_left t ht))
  refine ⟨assemble (A x),?_,fun v y => congrArg (fun l : X →L[ℝ] E => l v) (he hx y)⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have near : ∀ᶠ t in 𝓝 x, t ∈ W ∧ ‖A t - A x‖ < ε := by
    have hv := ha.continuousAt (hW.mem_nhds hx)
    filter_upwards [hW.mem_nhds hx,hv (Metric.ball_mem_nhds (A x) hε)] with t ht hδ
    exact ⟨ht,by rw [← dist_eq_norm (A t) (A x)]; exact hδ⟩
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff_ball.mp near
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro y
  have hdf (w) (hw : w ∈ Metric.ball x r) :
      HasFDerivWithinAt (fun s => F s y) (A w y) (Metric.ball x r) w := by
    have hw' := (ball w hw).1
    rw [he hw']
    exact (h w hw' y).hasFDerivWithinAt
  have hb (w) (hw : w ∈ Metric.ball x r) : ‖A w y - A x y‖ ≤ ε :=
    ((A w - A x).norm_coe_le_norm y).trans (ball w hw).2.le
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le' hdf hb
    (Metric.mem_ball_self hr) ht

variable [FiniteDimensional ℝ X]

/-- A family over a compact topological space is smooth in the uniform norm
if the family and all parameter differentials are jointly continuous.
Here P is a class of functions closed under each directional derivative. -/
theorem smoothMapsOnCompact_of_derivatives {W : Set X} (hW : IsOpen W)
    (P : (X → Y → E) → Prop)
    (step : ∀ g, P g → ContinuousOn (Function.uncurry g) (W ×ˢ univ) ∧
      ∃ d : X → Y → X →L[ℝ] E, ContinuousOn (Function.uncurry d) (W ×ˢ univ) ∧
        (∀ x ∈ W, ∀ y, HasFDerivAt (fun t => g t y) (d x y) x) ∧
        ∀ v, P (fun x y => d x y v))
    {f : X → Y → E} (hf : P f)
    {F : X → C(Y,E)} (hF : ∀ x ∈ W, ∀ y, F x y = f x y) :
    ContDiffOn ℝ ∞ F W := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact ContinuousMap.continuousOn_of_continuousOn_uncurry F
      ((step f hf).1.congr fun p hp => hF _ hp.1 _)
  | succ n ih =>
    obtain ⟨d,hd,h,hv⟩ := (step f hf).2
    have he (x) (hx : x ∈ W) (y : Y) :
        HasFDerivAt (fun t => F t y) (d x y) x := by
      apply (h x hx y).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds hx] with t ht
      exact hF t ht y
    have hu (x) (hx : x ∈ W) := hasFDerivAt_on_compact_parameter hW hd he hx
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_apply hW.uniqueDiffOn]
    refine ⟨fun x hx => ?_,by simp,fun v => ih (hv v) ?_⟩
    · obtain ⟨L,hL,_⟩ := hu x hx
      exact hL.differentiableAt.differentiableWithinAt
    · intro x hx y
      obtain ⟨L,hL,hLy⟩ := hu x hx
      rw [fderivWithin_of_isOpen hW hx,hL.fderiv]
      exact hLy v y


/-- Jointly smooth functions on an open neighbourhood of a compact set
define smooth maps to its space of continuous functions, in the sup norm. -/
theorem smoothMapsOnCompact {W : Set X} {U K : Set Z} [CompactSpace ↥K]
    (hW : IsOpen W) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : X → Z → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (W ×ˢ U))
    {F : X → C(↥K,ℝ)} (hF : ∀ x ∈ W, ∀ z : ↥K, F x z = f x z) :
    ContDiffOn ℝ ∞ F W := by
  let P : (X → ↥K → ℝ) → Prop := fun g =>
    ∃ G : X × Z → ℝ, ContDiffOn ℝ ∞ G (W ×ˢ U) ∧
      ∀ x ∈ W, ∀ y : ↥K, g x y = G (x,y.val)
  have ho := hW.prod hU
  let A : X →L[ℝ] (X × Z) := ContinuousLinearMap.inl ℝ X Z
  have hs : Continuous (fun p : X × ↥K => (p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmap : MapsTo (fun p : X × ↥K => (p.1,p.2.val)) (W ×ˢ univ) (W ×ˢ U) :=
    fun p hp => ⟨hp.1,hKU p.2.property⟩
  refine smoothMapsOnCompact_of_derivatives hW P ?_ (f := fun x y => f x y.val)
    ⟨Function.uncurry f,hf,fun _ _ _ => rfl⟩ hF
  rintro g ⟨G,hG,hg⟩
  have hgd : ContDiffOn ℝ ∞ (fderiv ℝ G) (W ×ˢ U) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hG).2
  let d : X → ↥K → X →L[ℝ] ℝ := fun x y => (fderiv ℝ G (x,y.val)).comp A
  refine ⟨(hG.continuousOn.comp hs.continuousOn hmap).congr fun p hp => hg _ hp.1 _,
    d,?_,?_,?_⟩
  · exact ((hgd.clm_comp (contDiffOn_const (c := A))).continuousOn.comp hs.continuousOn hmap)
  · intro x hx y
    have hd := (hG.contDiffAt (ho.mem_nhds
      (show (x,y.val) ∈ W ×ˢ U from ⟨hx,hKU y.property⟩))).differentiableAt (by simp)
    have ha : HasFDerivAt (fun t : X => (t,y.val)) A x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const _ _)
    apply (hd.hasFDerivAt.comp x ha).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hx] with t ht
    exact hg t ht y
  · intro v
    exact ⟨fun p => fderiv ℝ G p (A v),hgd.clm_apply contDiffOn_const,fun _ _ _ => rfl⟩

end ComplexFiberBundle.Geometry.Mabuchi
end
