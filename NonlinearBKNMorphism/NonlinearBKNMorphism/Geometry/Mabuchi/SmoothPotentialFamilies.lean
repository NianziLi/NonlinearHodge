import NonlinearBKNMorphism.Geometry.Mabuchi.LocalPotentialRegularity
import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothMapsOnCompact
import NonlinearBKNMorphism.Geometry.Mabuchi.AnchoredPotentialEstimate
import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothLaplacianFamilies
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitEnergy
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.LinearIsometry

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology NNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open Orbit InducedOrbit IntegralTransport PotentialConnection GeodesicTrace

section ClosedRange
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Set X} {K : ℝ≥0}

private lemma diffThrough (L : U →L[ℝ] V) [CompleteSpace U]
    (hL : AntilipschitzWith K L) {f : X → U} {x : X}
    (h : DifferentiableAt ℝ (L ∘ f) x) : DifferentiableAt ℝ f x := by
  let D := fderiv ℝ (L ∘ f) x
  have hc : IsClosed (Set.range L) :=
    (hL.isClosedEmbedding L.uniformContinuous).isClosed_range
  have hmem (v : X) : D v ∈ LinearMap.range L.toLinearMap := by
    let a := fun t : ℝ => x + t • v
    have ha : HasDerivAt a v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hd : HasFDerivAt (L ∘ f) D (a 0) := by
      simpa only [a,zero_smul,add_zero] using h.hasFDerivAt
    have ht := (hd.comp_hasDerivAt 0 ha).tendsto_slope_zero
    apply hc.mem_of_tendsto ht
    exact Eventually.of_forall fun t =>
      ⟨t⁻¹ • (f (a (0+t)) - f (a 0)),by simp only [map_smul,map_sub,Function.comp_apply]⟩
  let B := LinearEquiv.ofInjective L.toLinearMap hL.injective
  let R := D.codRestrict (LinearMap.range L.toLinearMap) hmem
  let A := (B.symm.toLinearMap.comp R.toLinearMap).toContinuousLinearMap
  have he : L.comp A = D := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg Subtype.val (B.apply_symm_apply (R v))
  have hi := hL.isEmbedding L.continuous
  have hfc : ContinuousAt f x := hi.isInducing.tendsto_nhds_iff.mpr h.continuousAt
  have hh : HasFDerivAt (L ∘ f) (L.comp A) x := by rw [he]; exact h.hasFDerivAt
  exact (HasFDerivAt.of_comp_of_isEmbedding hfc L.hasFDerivAt hi hh
    EventuallyEq.rfl).differentiableAt

private lemma smoothThrough (hw : IsOpen W) (L : U →L[ℝ] V) [CompleteSpace U]
    (hL : AntilipschitzWith K L) (f : X → U)
    (hf : ContDiffOn ℝ ∞ (L ∘ f) W) (k : ℕ) : ContDiffOn ℝ k f W := by
  induction k generalizing U V with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro x hx
    exact ((hL.isEmbedding L.continuous).isInducing.tendsto_nhds_iff.mpr
      (hf.continuousOn x hx))
  | succ k ih =>
    have hd (x : X) (hx : x ∈ W) : DifferentiableAt ℝ f x :=
      diffThrough L hL ((hf.contDiffAt (hw.mem_nhds hx)).differentiableAt (by simp))
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hw]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt,by simp,?_⟩
    let T : (X →L[ℝ] U) →L[ℝ] (X →L[ℝ] V) := ContinuousLinearMap.compL ℝ X U V L
    have ht : AntilipschitzWith K T := by
      apply T.antilipschitz_of_bound
      intro A
      refine A.opNorm_le_bound (by positivity) ?_
      intro x
      have ha : ‖A x‖ ≤ (K:ℝ) * ‖T A x‖ := by
        change ‖A x‖ ≤ (K:ℝ) * ‖L (A x)‖
        simpa only [dist_zero_right,map_zero] using hL.le_mul_dist (A x) 0
      rw [mul_assoc]
      exact ha.trans (mul_le_mul_of_nonneg_left ((T A).le_opNorm x) K.coe_nonneg)
    apply ih T ht
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (L ∘ f)) W := by
      intro x hx
      exact ((hf.contDiffAt (hw.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
    apply hD.congr
    intro x hx
    exact (L.hasFDerivAt.comp x (hd x hx).hasFDerivAt).fderiv.symm

/-- A bounded linear graph transfers smoothness to its second component.
The initial graph may be incomplete. Its closure is used only to control
the derivatives, with the estimate inherited by continuity. -/
theorem smoothOfGraph [CompleteSpace U] [CompleteSpace V] (hw : IsOpen W)
    (G : Submodule ℝ (U × V)) {C : ℝ}
    (hb : ∀ p ∈ G, ‖p.2‖ ≤ C * ‖p.1‖)
    (f : X → U) (g : X → V) (h : ∀ x ∈ W, (f x,g x) ∈ G)
    (hf : ContDiffOn ℝ ∞ f W) : ContDiffOn ℝ ∞ g W := by
  classical
  let H := G.topologicalClosure
  have hclosed : IsClosed (H : Set (U × V)) := G.isClosed_topologicalClosure
  let : CompleteSpace ↥H := hclosed.isComplete.completeSpace_coe
  let L := (ContinuousLinearMap.fst ℝ U V).comp H.subtypeL
  let R := (ContinuousLinearMap.snd ℝ U V).comp H.subtypeL
  let J : ℝ≥0 := ⟨max 1 C,by positivity⟩
  have hl : AntilipschitzWith J L := by
    apply L.antilipschitz_of_bound
    intro p
    have hle : (H : Set (U × V)) ⊆ {v | ‖v.2‖ ≤ C * ‖v.1‖} :=
      closure_minimal (fun x hx => hb x hx)
        (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm))
    change ‖p.val‖ ≤ max 1 C * ‖p.val.1‖
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      ((show ‖p.val.2‖ ≤ C * ‖p.val.1‖ from hle p.property).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let r := fun x => if hx : x ∈ W then (⟨(f x,g x),G.le_topologicalClosure (h x hx)⟩ : ↥H) else 0
  have hr : ContDiffOn ℝ ∞ (L ∘ r) W := by
    apply hf.congr
    intro x hx
    simp only [Function.comp_apply,r,dite_eq_left hx]
    rfl
  have hs : ContDiffOn ℝ ∞ r W := contDiffOn_infty.mpr (smoothThrough hw L hl r hr)
  apply (R.contDiff.comp_contDiffOn hs).congr
  intro x hx
  simp only [Function.comp_apply,r,dite_eq_left hx]
  rfl

end ClosedRange

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {W : Set X}

private lemma ddc_smul (r : ℝ) {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ddc (r • u) c z a b = r * ddc u c z a b := by
  have hs := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) z := hs.fderiv_right (by simp)
  have he : fderiv ℝ (fderiv ℝ ((r • u) ∘ c.param)) z =
      r • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.const_smul r).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact ((patchDiff hu c x hx).hasFDerivAt.const_smul r).fderiv
  simp only [ddc,he,smul_apply,smul_eq_mul]
  ring

/-- The graph pairs the finitely many observed restrictions of Δu with
the continuous function u. Only the function, not its derivatives, is
measured in the target norm. -/
private def poissonGraph (b : Y) (F : Finset (Patch n Y × Set (Coord n)))
    (hF : ∀ i ∈ F, IsCompact i.2 ∧ i.2 ⊆ i.1.dom) :
    Submodule ℝ (((i : ↥F) → C(↥i.val.2,ℝ)) × C(Y,ℝ)) where
  carrier := {p | SmoothPotential (n := n) p.2 ∧ p.2 b = 0 ∧
    ∀ i : ↥F, ∀ z : ↥i.val.2, p.1 i z = flatLaplace (p.2 ∘ i.val.1.param) z}
  zero_mem' := by
    have hs : SmoothPotential (n := n) (0 : Y → ℝ) := ⟨continuous_const,fun _ => contDiffOn_const⟩
    refine ⟨hs,rfl,?_⟩
    intro i z
    change 0 = flatLaplace ((0 : Y → ℝ) ∘ i.val.1.param) z
    rw [flatLaplace_eq_trace_ddc hs _ ((hF i.val i.property).2 z.property)]
    simp [ddc]
  add_mem' := by
    rintro p q ⟨hp,hpb,ep⟩ ⟨hq,hqb,eq⟩
    have hs : SmoothPotential (n := n) ((p.2 : Y → ℝ) + (q.2 : Y → ℝ)) :=
      ⟨hp.1.add hq.1,fun c => (hp.2 c).add (hq.2 c)⟩
    refine ⟨hs,by change p.2 b + q.2 b = 0; rw [hpb,hqb,add_zero],?_⟩
    intro i z
    have hz := (hF i.val i.property).2 z.property
    change p.1 i z + q.1 i z =
      flatLaplace (((p.2 : Y → ℝ) + (q.2 : Y → ℝ)) ∘ i.val.1.param) z
    rw [ep,eq,flatLaplace_eq_trace_ddc hp _ hz,flatLaplace_eq_trace_ddc hq _ hz,
      flatLaplace_eq_trace_ddc hs _ hz,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := realDDC_sub hs hq _ _ hz (realFrame n (j,false)) (realFrame n (j,true))
    rw [add_sub_cancel_right] at h
    linarith only [h]
  smul_mem' := by
    rintro r p ⟨hp,hpb,ep⟩
    have hs : SmoothPotential (n := n) (r • (p.2 : Y → ℝ)) :=
      ⟨continuous_const.smul hp.1,fun c => contDiffOn_const.smul (hp.2 c)⟩
    refine ⟨hs,by change r * p.2 b = 0; rw [hpb,mul_zero],?_⟩
    intro i z
    have hz := (hF i.val i.property).2 z.property
    change r * p.1 i z = flatLaplace ((r • (p.2 : Y → ℝ)) ∘ i.val.1.param) z
    rw [ep,flatLaplace_eq_trace_ddc hp _ hz,flatLaplace_eq_trace_ddc hs _ hz,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ddc_smul r hp _ _ hz]
    ring

variable [ConnectedSpace Y]

/-- The normalized potentials depend smoothly on the parameter in the
sup norm, even with no continuity in the parameter assumed in advance. -/
theorem smooth_anchored_continuous_map {u : X → C(Y,ℝ)} (b : Y)
    (ho : IsOpen W) (hs : ∀ x ∈ W, SmoothPotential (n := n) (u x))
    (hb : ∀ x ∈ W, u x b = 0)
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : X × Coord n => flatLaplace (u p.1 ∘ c.param) p.2) (W ×ˢ c.dom)) :
    ContDiffOn ℝ ∞ u W := by
  classical
  obtain ⟨F,hF,C,hC,h⟩ := anchored_potential_estimate (n := n) b
  let : ∀ i : ↥F, CompactSpace ↥i.val.2 := fun i =>
    isCompact_iff_compactSpace.mp (hF i.val i.property).1
  let G := poissonGraph b F hF
  have hbound : ∀ p ∈ G, ‖p.2‖ ≤ C * ‖p.1‖ := by
    rintro p ⟨hp,hpb,ep⟩
    apply (p.2.norm_le (by positivity)).mpr
    intro y
    rw [Real.norm_eq_abs]
    refine h p.2 hp hpb ‖p.1‖ (norm_nonneg _) ?_ y
    intro i hi z hz
    let j : ↥F := ⟨i,hi⟩
    let w : ↥j.val.2 := ⟨z,hz⟩
    change |flatLaplace (p.2 ∘ j.val.1.param) w| ≤ ‖p.1‖
    rw [← ep j w,← Real.norm_eq_abs]
    exact ((p.1 j).norm_coe_le_norm w).trans (norm_le_pi_norm p.1 j)
  let f : X → ((i : ↥F) → C(↥i.val.2,ℝ)) := fun x i =>
    if hx : x ∈ W then
      ⟨fun z => flatLaplace (u x ∘ i.val.1.param) z,
        (hf i.val.1).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val)
          (fun z => ⟨hx,(hF i.val i.property).2 z.property⟩)⟩
    else 0
  have he : ∀ x ∈ W, ∀ i : ↥F, ∀ z : ↥i.val.2,
      f x i z = flatLaplace (u x ∘ i.val.1.param) z := by
    intro x hx i z
    simp only [f,dite_eq_left hx]
    rfl
  apply smoothOfGraph ho G hbound f u (fun x hx => ⟨hs x hx,hb x hx,he x hx⟩)
  apply contDiffOn_pi.mpr
  intro i
  exact smoothMapsOnCompact ho i.val.1.openDom (hF i.val i.property).2
    (f := fun x z => flatLaplace (u x ∘ i.val.1.param) z)
    (hf i.val.1) (F := fun x => f x i) (fun x hx => he x hx i)

omit [ConnectedSpace Y] in
private lemma anchor_identity {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (b : Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (v w : Coord n) :
    ddc u c z v w = 2 * ddc (fun y => (u y - u b) / 2) c z v w := by
  let k := fun _ : Y => u b
  let r := fun y => (u y - u b) / 2
  have hk : SmoothPotential (n := n) k := ⟨continuous_const, fun _ => contDiffOn_const⟩
  have hr : SmoothPotential (n := n) r :=
    ⟨(hu.1.sub continuous_const).div_const _,fun d =>
      ((hu.2 d).sub contDiffOn_const).div_const _⟩
  have he : (2:ℝ) • r = u-k := by
    funext y
    change 2 * ((u y - u b) / 2) = u y - u b
    ring
  have hz' : ddc k c z v w = 0 := by
    have h0 : fderiv ℝ (k ∘ c.param) = 0 := by
      funext x
      exact (hasFDerivAt_const (𝕜 := ℝ) (u b) x).fderiv
    simp [ddc,h0]
  have ht := twice_ddc hr c z hz v w
  rw [he] at ht
  have hd := realDDC_sub hu hk c z hz v w
  rw [hz'] at hd
  change ddc u c z v w = 2 * ddc r c z v w
  linarith

omit [ConnectedSpace Y] in
private lemma pointwise_anchored {Ω η : Forms n Y} (b : Y)
    (h : PotentialClass Ω η) :
    ∃ u : C(Y,ℝ), SmoothPotential (n := n) u ∧ u b = 0 ∧
      ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ v w,
        η c z v w = Ω c z v w + 2 * ddc u c z v w := by
  obtain ⟨v,hv,he⟩ := h.2.2
  let u : C(Y,ℝ) :=
    ⟨fun y => (v y - v b) / 2,(hv.1.sub continuous_const).div_const _⟩
  have hu : SmoothPotential (n := n) u :=
    ⟨u.continuous,fun c => ((hv.2 c).sub contDiffOn_const).div_const _⟩
  refine ⟨u,hu,by simp [u],?_⟩
  intro c z hz a d
  rw [he c z hz a d,anchor_identity hv b c z hz a d]
  rfl

/-- A jointly smooth family of forms in a fixed Kähler class admits
jointly smooth, globally defined potentials, normalized at the prescribed
point b. Membership in the class is pointwise in the parameter. There is
no assumed regularity of any initial choice of potential. -/
theorem smooth_potential_families {Ω : Forms n Y} {F : X → Forms n Y}
    (b : Y) (ho : IsOpen W) (hΩ : Kahler Ω)
    (hm : ∀ x ∈ W, PotentialClass Ω (F x))
    (hf : ∀ (c : Patch n Y) v w, ContDiffOn ℝ ∞
      (fun p : X × Coord n => F p.1 c p.2 v w) (W ×ˢ c.dom)) :
    ∃ φ : X → Y → ℝ, (∀ x ∈ W, φ x b = 0) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun p : X × Coord n => φ p.1 (c.param p.2)) (W ×ˢ c.dom)) ∧
      (∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ v w,
        F x c z v w = Ω c z v w + 2 * ddc (φ x) c z v w) := by
  classical
  let u : X → C(Y,ℝ) := fun x =>
    if hx : x ∈ W then Classical.choose (pointwise_anchored b (hm x hx)) else 0
  have hu (x : X) (hx : x ∈ W) :
      SmoothPotential (n := n) (u x) ∧ u x b = 0 ∧
        ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ v w,
          F x c z v w = Ω c z v w + 2 * ddc (u x) c z v w := by
    simp only [u,dite_eq_left hx]
    exact Classical.choose_spec (pointwise_anchored b (hm x hx))
  have hs : ∀ x ∈ W, SmoothPotential (n := n) (u x) := fun x hx => (hu x hx).1
  have hb : ∀ x ∈ W, u x b = 0 := fun x hx => (hu x hx).2.1
  have he := fun x hx => (hu x hx).2.2
  have hl := smooth_laplacian_families ho hΩ hf (φ := fun x => u x) hs he
  have hc := smooth_anchored_continuous_map b ho hs hb hl
  exact ⟨fun x => u x,hb,local_potential_regularity ho hc hs hl,he⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
