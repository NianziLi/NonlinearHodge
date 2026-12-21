import NonlinearBKNMorphism.Geometry.HiggsBundles.AdjointCovariantVariationType
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Definition 5.3.
Coordinate calculus for real forms underlying the principal Dolbeault
operator. The exterior derivative is the project's exteriorOne.
Symmetry of the second derivative gives its change of frame law.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

lemma continuous_after {M N Q : Type} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Q] {f : M → N} {g : N → Q} {x : M}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun y => g (f y)) x :=
  hg.comp hf

section Charts

variable {𝕜 E F G X Y : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]

lemma smooth_after {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt 𝕜 ∞ f x) (hg : ContDiffAt 𝕜 ∞ g (f x)) :
    ContDiffAt 𝕜 ∞ (fun y => g (f y)) x :=
  hg.comp x hf

lemma manifold_after {Z : Type} [TopologicalSpace Z] [ChartedSpace G Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f x)
    (hg : ContMDiffAt 𝓘(𝕜,F) 𝓘(𝕜,G) ∞ g (f x)) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G) ∞ (fun y => g (f y)) x :=
  hg.comp x hf

lemma tangent_after {Z : Type} [TopologicalSpace Z] [ChartedSpace G Z]
    {f : X → Y} {g : Y → Z} {x : X}
    {A : E →L[𝕜] F} {C : F →L[𝕜] G}
    (hf : HasMFDerivAt 𝓘(𝕜,E) 𝓘(𝕜,F) f x A)
    (hg : HasMFDerivAt 𝓘(𝕜,F) 𝓘(𝕜,G) g (f x) C) :
    HasMFDerivAt 𝓘(𝕜,E) 𝓘(𝕜,G) (fun y => g (f y)) x (C.comp A) :=
  hg.comp x hf

lemma model_smooth {f : E → F} {x : E} (h : ContDiffAt 𝕜 ∞ f x) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f x :=
  contMDiffAt_iff.mpr ⟨h.continuousAt, h.contDiffWithinAt⟩

lemma preferred {f : X → Y} {x : X} {D : E →L[𝕜] F}
    (h : HasMFDerivAt 𝓘(𝕜,E) 𝓘(𝕜,F) f x D) :
    HasFDerivAt (fun z => chartAt F (f x) (f ((chartAt E x).symm z)))
      D (chartAt E x x) := by
  have d := h.2
  change HasFDerivWithinAt
    (fun z => chartAt F (f x) (f ((chartAt E x).symm z))) D
    (Set.range (@id E)) (chartAt E x x) at d
  rwa [Set.range_id, hasFDerivWithinAt_univ] at d

lemma tangent_has {f : X → Y} {x : X}
    (h : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,F) f x) :
    HasMFDerivAt 𝓘(𝕜,E) 𝓘(𝕜,F) f x (tangentD 𝕜 E F f x) :=
  h.hasMFDerivAt

lemma chart_derivative {f : X → Y} {x : X}
    (h : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f x) :
    HasFDerivAt (fun z => chartAt F (f x) (f ((chartAt E x).symm z)))
      (tangentD 𝕜 E F f x) (chartAt E x x) :=
  preferred (tangent_has (h.mdifferentiableAt (by simp)))

lemma chart_smooth {f : X → Y} {x : X}
    (h : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f x) :
    ContDiffAt 𝕜 ∞ (fun z => chartAt F (f x) (f ((chartAt E x).symm z)))
      (chartAt E x x) := by
  have d := (contMDiffAt_iff.mp h).2
  change ContDiffWithinAt 𝕜 ∞
    (fun z => chartAt F (f x) (f ((chartAt E x).symm z)))
    (Set.range (@id E)) (chartAt E x x) at d
  rwa [Set.range_id, contDiffWithinAt_univ] at d

lemma back_smooth (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsManifold 𝓘(𝕜,E) ∞ X] {p : X} {z : E}
    (hz : z ∈ (chartAt E p).target) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (chartAt E p).symm z := by
  have h : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) ∞
      (chartAt E p).symm (chartAt E p).target := by
    apply contMDiffOn_chart_symm
  exact h.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)

lemma forward_smooth (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsManifold 𝓘(𝕜,E) ∞ X] {p q : X}
    (hq : q ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (chartAt E p) q := by
  have h : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) ∞
      (chartAt E p) (chartAt E p).source := by
    apply contMDiffOn_chart
  exact h.contMDiffAt ((chartAt E p).open_source.mem_nhds hq)

lemma real_derivative [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] {f : X → Y} {x : X}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x
      ((tangentD ℂ E F f x).restrictScalars ℝ) := by
  refine ⟨h.continuousAt, ?_⟩
  exact ((chart_derivative h).restrictScalars ℝ).hasFDerivWithinAt

/-- Smooth dependence of the derivative in the second argument of a
jointly smooth function. -/
lemma smooth_second {m : E × F → G} {a : E} {b : F}
    (h : ContDiffAt 𝕜 ∞ m (a,b)) :
    ContDiffAt 𝕜 ∞ (fun x => fderiv 𝕜 (fun y => m (x,y)) b) a := by
  let j := ContinuousLinearMap.inr 𝕜 E F
  have ins (x : E) : HasFDerivAt (fun y => (x,y)) j b :=
    (hasFDerivAt_const (𝕜 := 𝕜) x b).prodMk (hasFDerivAt_id b)
  have near := (h.of_le (m := 1) (by simp)).eventually (by simp)
  have hc : ContinuousAt (fun x : E => (x,b)) a :=
    ((hasFDerivAt_id (𝕜 := 𝕜) a).prodMk
      (hasFDerivAt_const (𝕜 := 𝕜) b a)).continuousAt
  have he : (fun x => fderiv 𝕜 (fun y => m (x,y)) b) =ᶠ[𝓝 a]
      fun x => (fderiv 𝕜 m (x,b)).comp j := by
    filter_upwards [hc.eventually near] with x hx
    exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp b (ins x)).fderiv
  have k : ContDiffAt 𝕜 ∞ (fun x => fderiv 𝕜 m (x,b)) a :=
    (h.fderiv_right (m := ∞) (by simp)).comp a
      (contDiffAt_id.prodMk contDiffAt_const)
  have c : ContDiffAt 𝕜 ∞ (fun _ : E => j) a := contDiffAt_const
  exact (k.clm_comp c).congr_of_eventuallyEq he

end Charts

section Forms

variable {E T L P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace P] [ChartedSpace T P]

abbrev frame (p : P) (z : T) : T →L[ℝ] T :=
  tangentD ℝ T T (chartAt T p).symm z

def coeff (α : P → T →L[ℝ] L) (p : P) (z : T) : T →L[ℝ] L :=
  (α ((chartAt T p).symm z)).comp (frame p z)

def Regular (α : P → T →L[ℝ] L) (p : P) : Prop :=
  ContDiffAt ℝ ∞ (coeff α p) (chartAt T p p)

lemma regular_of_test (α : P → T →L[ℝ] L) (p : P)
    (h : ContDiffAt ℝ ∞ (fun z : T × T =>
      α ((chartAt T p).symm z.1) (frame p z.1 z.2)) (chartAt T p p, 0)) :
    Regular α p := by
  let m : T × T → L := fun z => coeff α p z.1 z.2
  have d := smooth_second (m := m) (a := chartAt T p p) (b := 0) h
  have he : (fun x => fderiv ℝ (fun y => m (x,y)) 0) = coeff α p := by
    funext x
    exact (coeff α p x).hasFDerivAt.fderiv
  rw [he] at d
  exact d

def altD (a : E → E →L[ℝ] L) (x u v : E) : L :=
  fderiv ℝ a x u v - fderiv ℝ a x v u

/-- The Hessian terms cancel on antisymmetrization. -/
lemma altD_pull {f : E → T} {a : T → T →L[ℝ] L} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) (u v : E) :
    altD (fun z => (a (f z)).comp (fderiv ℝ f z)) x u v =
      altD a (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  let d := fderiv ℝ f
  let b := fderiv ℝ a (f x)
  let k := fderiv ℝ d x
  have h₁ := (ha.differentiableAt (by simp)).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt d k x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have ev (s t : E) :
      fderiv ℝ (fun z => (a (f z)).comp (fderiv ℝ f z)) x s t =
        a (f x) (k s t) + b (d x s) (d x t) :=
    congrArg (fun D : E →L[ℝ] E →L[ℝ] L => D s t) (h₁.clm_comp h₂).fderiv
  have hs : k u v = k v u := hf.isSymmSndFDerivAt (by simp) u v
  unfold altD
  rw [ev, ev, hs]
  change a (f x) (k v u) + b (d x u) (d x v) -
      (a (f x) (k v u) + b (d x v) (d x u)) =
    b (d x u) (d x v) - b (d x v) (d x u)
  abel

variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]

lemma exterior_calc {α : P → T →L[ℝ] L} {p : P}
    (h : Regular α p) (u v : T) :
    exteriorOne α p u v = altD (coeff α p) (chartAt T p p) u v := by
  let a := coeff α p
  let x := chartAt T p p
  have ha : ContDiffAt ℝ ∞ a x := h
  have eval (s t : T) : fderiv ℝ (fun y => a y t) x s = fderiv ℝ a x s t :=
    congrArg (fun b : T →L[ℝ] L => b s)
      ((ContinuousLinearMap.apply ℝ L t).hasFDerivAt.comp x
        (ha.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact congrArg₂ (fun r s : L => r - s) (eval u v) (eval v u)

variable [IsManifold 𝓘(ℝ,T) ∞ P]

lemma frame_center (p : P) :
    frame p (chartAt T p p) = ContinuousLinearMap.id ℝ T := by
  let e := chartAt T p
  let x := e p
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have h : HasFDerivAt (fun z => chartAt T (e.symm x) (e.symm z))
      (frame p x) x := chart_derivative (back_smooth ℝ (p := p) hx)
  rw [show e.symm x = p from e.left_inv (mem_chart_source T p)] at h
  have he : (fun z => chartAt T p (e.symm z)) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    exact e.right_inv hz
  exact h.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he)

lemma coeff_center (α : P → T →L[ℝ] L) (p : P) :
    coeff α p (chartAt T p p) = α p := by
  unfold coeff
  rw [(chartAt T p).left_inv (mem_chart_source T p), frame_center]
  rfl

def centered (T : Type) [TopologicalSpace T] {P E : Type}
    [TopologicalSpace P] [ChartedSpace T P] (f : E → P) (x z : E) : T :=
  chartAt T (f x) (f z)

def along (α : P → T →L[ℝ] L) (f : E → P) (x : E) : E →L[ℝ] L :=
  (α (f x)).comp (fderiv ℝ (centered T f x) x)

lemma center_changes {f : E → P} {x : E} (hc : ContinuousAt f x)
    (hs : ContDiffAt ℝ ∞ (centered T f x) x) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (centered T f y)
      ((frame (f x) (centered T f x y)).comp (fderiv ℝ (centered T f x) y)) y := by
  let p := f x
  let e := chartAt T p
  let g := centered T f x
  have n : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    hc.eventually (e.open_source.mem_nhds (mem_chart_source T p))
  have d := (hs.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr n, d] with y hy hd
  have ht : g y ∈ e.target := e.map_source hy.self_of_nhds
  have hb : HasFDerivAt (fun w => chartAt T (e.symm (g y)) (e.symm w))
      (frame p (g y)) (g y) := chart_derivative (back_smooth ℝ (p := p) ht)
  rw [show e.symm (g y) = f y from e.left_inv hy.self_of_nhds] at hb
  apply (hb.comp y (hd.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [hy] with w hw
  exact congrArg (chartAt T (f y)) (e.left_inv hw).symm

lemma pull_info {α : P → T →L[ℝ] L} {f : E → P} {x : E}
    (hc : ContinuousAt f x) (hs : ContDiffAt ℝ ∞ (centered T f x) x)
    (hα : Regular α (f x)) :
    ContDiffAt ℝ ∞ (along α f) x ∧
    ∀ u v, exteriorOne α (f x) (fderiv ℝ (centered T f x) x u)
      (fderiv ℝ (centered T f x) x v) = altD (along α f) x u v := by
  let p := f x
  let e := chartAt T p
  let g := centered T f x
  let a := coeff α p
  have ha : ContDiffAt ℝ ∞ a (g x) := hα
  have n : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    hc.eventually (e.open_source.mem_nhds (mem_chart_source T p))
  have he : along α f =ᶠ[𝓝 x] fun y => (a (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [center_changes hc hs, n] with y hy hz
    change (α (f y)).comp (fderiv ℝ (centered T f y) y) =
      ((α (e.symm (g y))).comp (frame p (g y))).comp (fderiv ℝ g y)
    rw [hy.fderiv, show e.symm (g y) = f y from e.left_inv hz]
    rfl
  constructor
  · exact ((ha.comp x hs).clm_comp
      (hs.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq he
  · intro u v
    rw [exterior_calc hα]
    have d := altD_pull hs ha u v
    change altD a (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) = _
    rw [← d]
    unfold altD
    rw [he.fderiv_eq]

/-- Smoothness in moving coordinate frames together with continuous
real bilinearity at the center. -/
structure TensorAt (β : P → T → T → L) (p : P) : Prop where
  smooth : ∀ u v : T, ContDiffAt ℝ ∞ (fun z : T × T × T =>
    β ((chartAt T p).symm z.1) (frame p z.1 z.2.1) (frame p z.1 z.2.2))
    (chartAt T p p,u,v)
  bilinear : ∃ b : T →L[ℝ] T →L[ℝ] L, ∀ u v, β p u v = b u v

def IsTwoForm (β : P → T → T → L) : Prop :=
  ∀ p, TensorAt β p ∧ ∀ u, β p u u = 0

theorem IsTwoForm.smooth {β : P → T → T → L} (h : IsTwoForm β) :
    SmoothTwo β := fun p => (h p).1.smooth

lemma TensorAt.add {β γ : P → T → T → L} {p : P}
    (h : TensorAt β p) (k : TensorAt γ p) : TensorAt (β + γ) p := by
  obtain ⟨b,hb⟩ := h.bilinear
  obtain ⟨c,hc⟩ := k.bilinear
  refine ⟨fun u v => (h.smooth u v).add (k.smooth u v), b + c, ?_⟩
  intro u v
  exact congrArg₂ (fun x y : L => x + y) (hb u v) (hc u v)

lemma TensorAt.post {β : P → T → T → L} {p : P}
    (h : TensorAt β p) (f : L →L[ℝ] L) :
    TensorAt (fun q u v => f (β q u v)) p := by
  obtain ⟨b,hb⟩ := h.bilinear
  have hf : ContDiff ℝ ∞ f := f.contDiff
  refine ⟨fun u v => hf.contDiffAt.comp _ (h.smooth u v),
    ((ContinuousLinearMap.compL ℝ T L L) f).comp b, ?_⟩
  intro u v
  exact congrArg f (hb u v)

lemma TensorAt.neg {β : P → T → T → L} {p : P} (h : TensorAt β p) :
    TensorAt (-β) p := h.post (-ContinuousLinearMap.id ℝ L)

lemma TensorAt.scale {β : P → T → T → L} {p : P} (h : TensorAt β p) (r : ℝ) :
    TensorAt (r • β) p := h.post (r • ContinuousLinearMap.id ℝ L)

lemma TensorAt.imag {β : P → T → T → L} {p : P} (h : TensorAt β p) :
    TensorAt (Complex.I • β) p :=
  h.post ((Complex.I • ContinuousLinearMap.id ℂ L).restrictScalars ℝ)

lemma TensorAt.local_congr {β γ : P → T → T → L} {p : P}
    (h : TensorAt β p) (he : ∀ᶠ q in 𝓝 p, γ q = β q) : TensorAt γ p := by
  obtain ⟨b,hb⟩ := h.bilinear
  refine ⟨?_, b, ?_⟩
  · intro u v
    let e := chartAt T p
    have hf : ContinuousAt (fun z : T × T × T => z.1) (e p,u,v) :=
      continuous_fst.continuousAt
    have hn : ∀ᶠ q in 𝓝 (e.symm (e p)), γ q = β q := by
      rw [e.left_inv (mem_chart_source T p)]
      exact he
    have hh : ∀ᶠ z in 𝓝 (e p), γ (e.symm z) = β (e.symm z) :=
      (e.symm.continuousAt (e.map_source (mem_chart_source T p))).eventually hn
    apply (h.smooth u v).congr_of_eventuallyEq
    filter_upwards [hf.eventually hh] with z hz
    exact congrArg (fun a : T → T → L => a (frame p z.1 z.2.1)
      (frame p z.1 z.2.2)) hz
  · intro u v
    rw [he.self_of_nhds]
    exact hb u v

lemma TensorAt.skew {β : P → T → T → L} {p : P} (h : TensorAt β p)
    (ha : ∀ u, β p u u = 0) (u v : T) : β p u v = -β p v u := by
  obtain ⟨b,hb⟩ := h.bilinear
  have hz (w : T) : b w w = 0 := (hb w w).symm.trans (ha w)
  have e := hz (u + v)
  simp only [map_add, ContinuousLinearMap.add_apply, hz, zero_add, add_zero] at e
  rw [hb, hb, eq_neg_iff_add_eq_zero]
  exact (add_comm (b u v) (b v u)).trans e

/-- Smoothness of a tangent endomorphism in a local coordinate frame. -/
def LocalEnd (J : P → T →L[ℝ] T) (p : P) : Prop :=
  ∃ j : T → T →L[ℝ] T, ContDiffAt ℝ ∞ j (chartAt T p p) ∧
    ∀ᶠ z in 𝓝 (chartAt T p p), ∀ u,
      frame p z (j z u) = J ((chartAt T p).symm z) (frame p z u)

lemma identity_end (p : P) : LocalEnd (fun _ : P => ContinuousLinearMap.id ℝ T) p :=
  ⟨fun _ => ContinuousLinearMap.id ℝ T, contDiffAt_const,
    Eventually.of_forall (fun _ _ => rfl)⟩

lemma TensorAt.twist {β : P → T → T → L} {p : P}
    {J K : P → T →L[ℝ] T} (h : TensorAt β p) (hj : LocalEnd J p)
    (hk : LocalEnd K p) : TensorAt (fun q u v => β q (J q u) (K q v)) p := by
  obtain ⟨j,hj,ej⟩ := hj
  obtain ⟨k,hk,ek⟩ := hk
  obtain ⟨b,hb⟩ := h.bilinear
  refine ⟨?_, ((b.comp (J p)).flip.comp (K p)).flip, ?_⟩
  · intro u v
    let x := chartAt T p p
    have hf : ContDiffAt ℝ ∞ (fun z : T × T × T => z.1) (x,u,v) :=
      contDiff_fst.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2) (x,u,v) :=
      contDiff_snd.contDiffAt
    have hu₀ : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.1) (x,u,v) :=
      contDiff_fst.contDiffAt.comp _ hs
    have hv₀ : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.2) (x,u,v) :=
      contDiff_snd.contDiffAt.comp _ hs
    have hu : ContDiffAt ℝ ∞ (fun z : T × T × T => j z.1 z.2.1) (x,u,v) :=
      (smooth_after hf hj).clm_apply hu₀
    have hv : ContDiffAt ℝ ∞ (fun z : T × T × T => k z.1 z.2.2) (x,u,v) :=
      (smooth_after hf hk).clm_apply hv₀
    apply (smooth_after (hf.prodMk (hu.prodMk hv))
      (h.smooth (j x u) (k x v))).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually ej, hf.continuousAt.eventually ek]
      with z hz hw
    exact congrArg₂ (β ((chartAt T p).symm z.1)) (hz z.2.1).symm (hw z.2.2).symm
  · intro u v
    exact hb (J p u) (K p v)

private lemma exterior_frame {α : P → T →L[ℝ] L} (p : P) {z : T}
    (hz : z ∈ (chartAt T p).target) (h : Regular α ((chartAt T p).symm z))
    (u v : T) :
    exteriorOne α ((chartAt T p).symm z) (frame p z u) (frame p z v) =
      altD (coeff α p) z u v := by
  let e := chartAt T p
  have hb := back_smooth ℝ (p := p) hz
  have hs : ContDiffAt ℝ ∞ (centered T e.symm z) z := chart_smooth hb
  have d : fderiv ℝ (centered T e.symm z) z = frame p z :=
    (chart_derivative hb).fderiv
  have he : along α e.symm =ᶠ[𝓝 z] coeff α p := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    have eq : fderiv ℝ (centered T e.symm y) y = frame p y :=
      (chart_derivative (back_smooth ℝ (p := p) hy)).fderiv
    exact congrArg (fun a : T →L[ℝ] T => (α (e.symm y)).comp a) eq
  have k := (pull_info hb.continuousAt hs h).2 u v
  rw [d] at k
  rw [k]
  unfold altD
  rw [he.fderiv_eq]

/-- Naturality supplies a smooth moving-frame expression. The two
first derivatives at the center give the alternating bilinear map. -/
theorem exterior_tensor {α : P → T →L[ℝ] L} {p : P}
    (h : ∀ᶠ q in 𝓝 p, Regular α q) : TensorAt (exteriorOne α) p := by
  let e := chartAt T p
  let x := e p
  let a := coeff α p
  let b := fderiv ℝ a x
  have ha : ContDiffAt ℝ ∞ a x := h.self_of_nhds
  refine ⟨?_, b - b.flip, fun u v => exterior_calc h.self_of_nhds u v⟩
  intro u v
  have hf : ContDiffAt ℝ ∞ (fun z : T × T × T => z.1) (x,u,v) :=
    contDiff_fst.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2) (x,u,v) :=
    contDiff_snd.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.1) (x,u,v) :=
    contDiff_fst.contDiffAt.comp _ hs
  have hv : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.2) (x,u,v) :=
    contDiff_snd.contDiffAt.comp _ hs
  have hd := smooth_after hf (ha.fderiv_right (m := ∞) (by simp))
  have h₀ : ContDiffAt ℝ ∞ (fun z : T × T × T => altD a z.1 z.2.1 z.2.2)
      (x,u,v) := ((hd.clm_apply hu).clm_apply hv).sub ((hd.clm_apply hv).clm_apply hu)
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have hn : ∀ᶠ q in 𝓝 (e.symm x), Regular α q := by
    rw [show e.symm x = p from e.left_inv (mem_chart_source T p)]
    exact h
  have hh : ∀ᶠ z in 𝓝 x, Regular α (e.symm z) :=
    (e.symm.continuousAt hx).eventually hn
  apply h₀.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (e.open_target.mem_nhds hx),
    hf.continuousAt.eventually hh] with z hz hq
  exact exterior_frame p hz hq z.2.1 z.2.2

lemma exterior_diag (α : P → T →L[ℝ] L) (p : P) (u : T) :
    exteriorOne α p u u = 0 := by
  simp only [exteriorOne, sub_self]

end Forms

end ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

end