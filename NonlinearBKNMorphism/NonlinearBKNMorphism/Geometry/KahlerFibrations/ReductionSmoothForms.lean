import NonlinearBKNMorphism.Geometry.KahlerFibrations.PrincipalAxes
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (mulI)

open private plot_velocity from NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalConnectionForms

variable [IsManifold 𝓘(ℝ,D) ∞ R] (i : WeakReduction π J K D R)

/-- Differential of the inclusion in the two fixed coordinate frames. -/
private theorem inclusionInFrame (x : R) :
    ∃ d : D → D →L[ℝ] P.model, ContDiffAt ℝ ∞ d (chartAt D x x) ∧
      ∀ᶠ q in 𝓝 x, ∀ u : D,
        frame (i.inc x) (chartAt P.model (i.inc x) (i.inc q)) (d (chartAt D x q) u) =
          i.di q (frame x (chartAt D x q) u) := by
  let _ : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := Submersion.underlyingRealManifold
  let e := chartAt D x
  let f : D → P.carrier := fun y => i.inc (e.symm y)
  let a := e x
  have hx : e.symm a = x := e.left_inv (mem_chart_source D x)
  have hf : f a = i.inc x := congrArg i.inc hx
  have hc : ContinuousAt f a := continuous_after
    (e.symm.continuousAt (e.map_source (mem_chart_source D x))) (i.smooth _).continuousAt
  have hs : ContDiffAt ℝ ∞ (centered P.model f a) a := by
    unfold centered
    rw [hf]
    exact chart_smooth (i.smooth x)
  refine ⟨fderiv ℝ (centered P.model f a), hs.fderiv_right (by simp), ?_⟩
  have near := (e.continuousAt (mem_chart_source D x)).eventually (center_changes hc hs)
  filter_upwards [near, e.open_source.mem_nhds (mem_chart_source D x)] with q hq h
  have hd := tangent_after
    (tangent_has ((back_smooth ℝ (p := x) (e.map_source h)).mdifferentiableAt (by simp)))
    (tangent_has ((i.smooth _).mdifferentiableAt (by simp)))
  have he : (frame (f a) (centered P.model f a (e q))).comp
      (fderiv ℝ (centered P.model f a) (e q)) =
      (i.di (e.symm (e q))).comp (frame x (e q)) := hq.unique (preferred hd)
  have hq' : centered P.model f a (e q) =
      chartAt P.model (i.inc x) (i.inc q) := by
    unfold centered
    rw [hf, show f (e q) = i.inc q from congrArg i.inc (e.left_inv h)]
  rw [hq', hf, e.left_inv h] at he
  exact fun u => congrArg (fun L : D →L[ℝ] P.model => L u) he

/-- The real differential of a holomorphic chart inverse preserves multiplication by i. -/
private lemma frame_i (p q : P.carrier) (hq : q ∈ (chartAt P.model p).source) (v : P.model) :
    frame p (chartAt P.model p q) (Complex.I • v) =
      Complex.I • frame p (chartAt P.model p q) v := by
  have hs := back_smooth ℂ (p := p) ((chartAt P.model p).map_source hq)
  have he : frame p (chartAt P.model p q) =
      (tangentD ℂ P.model P.model (chartAt P.model p).symm
        (chartAt P.model p q)).restrictScalars ℝ := (real_derivative hs).mfderiv
  rw [he]
  exact map_smul (tangentD ℂ P.model P.model (chartAt P.model p).symm
    (chartAt P.model p q)) Complex.I v

/-- In the chosen charts the complementary directions are the imaginary
fundamental vectors. The frames also transport the identity off the center. -/
private theorem splittingInFrame (x : R) :
    ∃ L : D → D × K →L[ℝ] P.model, ContDiffAt ℝ ∞ L (chartAt D x x) ∧
      ∀ᶠ q in 𝓝 x, ∀ t : D × K,
        frame (i.inc x) (chartAt P.model (i.inc x) (i.inc q)) (L (chartAt D x q) t) =
          i.di q (frame x (chartAt D x q) t.1) + Complex.I • i.di q (i.orbit q t.2) := by
  obtain ⟨d,hd,ed⟩ := inclusionInFrame i x
  obtain ⟨b,hb,eb⟩ := orbit_in_frame i.bundle x
  let M := mulI P.model
  let fst := ContinuousLinearMap.fst ℝ D K
  let snd := ContinuousLinearMap.snd ℝ D K
  let L : D → D × K →L[ℝ] P.model :=
    fun y => (d y).comp fst + M.comp ((d y).comp ((b y).comp snd))
  have h₁ : ContDiffAt ℝ ∞ (fun _ : D => fst) (chartAt D x x) := contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun _ : D => snd) (chartAt D x x) := contDiffAt_const
  have h₃ : ContDiffAt ℝ ∞ (fun _ : D => M) (chartAt D x x) := contDiffAt_const
  refine ⟨L,(hd.clm_comp h₁).add (h₃.clm_comp (hd.clm_comp (hb.clm_comp h₂))),?_⟩
  let c := chartAt P.model (i.inc x)
  have near := (i.smooth x).continuousAt.eventually
    (c.open_source.mem_nhds (mem_chart_source P.model (i.inc x)))
  filter_upwards [ed,eb,near] with q h k hq
  intro t
  change frame (i.inc x) (c (i.inc q)) (d (chartAt D x q) t.1 +
    Complex.I • d (chartAt D x q) (b (chartAt D x q) t.2)) = _
  rw [map_add, frame_i (P := P) _ _ hq, h, h, k]
  rfl

variable [FiniteDimensional ℝ K] [FiniteDimensional ℝ D]

private theorem inverseInFrame (ht : ∀ r, i.tangentSplit r) (x : R) :
    ∃ M : D → P.model →L[ℝ] (D × K), ContDiffAt ℝ ∞ M (chartAt D x x) ∧
      ∀ᶠ q in 𝓝 x, ∀ u : P.model,
        let t := M (chartAt D x q) u
        frame (i.inc x) (chartAt P.model (i.inc x) (i.inc q)) u =
          i.di q (frame x (chartAt D x q) t.1) + Complex.I • i.di q (i.orbit q t.2) := by
  let _ : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := Submersion.underlyingRealManifold
  let _ := FiniteDimensional.completeSpace ℝ (D × K)
  obtain ⟨L,hL,eL⟩ := splittingInFrame i x
  let e := chartAt D x
  have he : ⇑(L (e x)) = fun t : D × K =>
      i.di x t.1 + Complex.I • i.di x (i.orbit x t.2) := by
    funext t
    have h := eL.self_of_nhds t
    rw [frame_center, frame_center] at h
    exact h
  have hb : Function.Bijective (L (e x)) := by rw [he]; exact ht x
  have hi : (L (e x)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (L (e x)).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  refine ⟨fun y => (L y).inverse, smooth_after hL hi.contDiffAt_map_inverse, ?_⟩
  have near := (e.continuousAt (mem_chart_source D x)).eventually
    (hL.continuousAt.eventually hi.eventually_nhds)
  filter_upwards [eL,near] with q h hq
  intro u
  have hu : u = L (e q) ((L (e q)).inverse u) := hq.inverse_apply_eq.mp rfl
  exact (congrArg (frame (i.inc x) (chartAt P.model (i.inc x) (i.inc q))) hu).trans
    (h ((L (e q)).inverse u))

/-- The imaginary coefficient is the second component of the inverse
splitting. Applying this to i times the argument gives the real coefficient. -/
private theorem connectionInFrame
    (hs : i.split) (ht : ∀ r, i.tangentSplit r)
    (A : P.carrier → P.model →L[ℂ] H.model)
    (ha : ∀ r u, ∃ k, A (i.inc r) (i.di r u) = i.dhom k)
    (hr : ∀ r ξ, A (i.inc r) (i.di r (i.orbit r ξ)) = i.dhom ξ)
    (x : R) :
    ∃ F : D → P.model →L[ℝ] H.model, ContDiffAt ℝ ∞ F (chartAt D x x) ∧
      ∀ᶠ q in 𝓝 x, ∀ u : P.model,
        A (i.inc q) (frame (i.inc x) (chartAt P.model (i.inc x) (i.inc q)) u) =
          F (chartAt D x q) u := by
  obtain ⟨M,hM,eM⟩ := inverseInFrame i ht x
  let s := i.dhom.comp (ContinuousLinearMap.snd ℝ D K)
  let g : D → P.model →L[ℝ] H.model := fun y => s.comp (M y)
  let F : D → P.model →L[ℝ] H.model :=
    fun y => (g y).comp (mulI P.model) + (mulI H.model).comp (g y)
  have h₁ : ContDiffAt ℝ ∞ (fun _ : D => s) (chartAt D x x) := contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun _ : D => mulI P.model) (chartAt D x x) := contDiffAt_const
  have h₃ : ContDiffAt ℝ ∞ (fun _ : D => mulI H.model) (chartAt D x x) := contDiffAt_const
  have hg : ContDiffAt ℝ ∞ g (chartAt D x x) := h₁.clm_comp hM
  refine ⟨F,(hg.clm_comp h₂).add (h₃.clm_comp hg),?_⟩
  let c := chartAt P.model (i.inc x)
  have near := (i.smooth x).continuousAt.eventually
    (c.open_source.mem_nhds (mem_chart_source P.model (i.inc x)))
  filter_upwards [eM,near] with q h hq
  let b : P.model → K := fun u => (M (chartAt D x q) u).2
  have im (u : P.model) : ∃ k,
      A (i.inc q) (frame (i.inc x) (c (i.inc q)) u) =
        i.dhom k + Complex.I • i.dhom (b u) := by
    obtain ⟨k,hk⟩ := ha q (frame x (chartAt D x q) (M (chartAt D x q) u).1)
    refine ⟨k,?_⟩
    rw [h u, map_add, map_smul, hr, hk]
  intro u
  obtain ⟨k,hk⟩ := im u
  obtain ⟨l,hl⟩ := im (Complex.I • u)
  rw [frame_i (P := P) _ _ hq, map_smul, hk, smul_add, ← mul_smul,
    Complex.I_mul_I, neg_one_smul, add_comm, ← map_neg] at hl
  have he : (-b u, k) = (l, b (Complex.I • u)) := hs.1 hl
  exact hk.trans (congrArg (fun t => i.dhom t + Complex.I • i.dhom (b u))
    (congrArg Prod.snd he))

/-- Smoothness of the form on ambient tangent plots along the reduction. -/
theorem smoothAlong
    (hs : i.split) (ht : ∀ r, i.tangentSplit r)
    (A : P.carrier → P.model →L[ℂ] H.model)
    (ha : ∀ r u, ∃ k, A (i.inc r) (i.di r u) = i.dhom k)
    (hr : ∀ r ξ, A (i.inc r) (i.di r (i.orbit r ξ)) = i.dhom ξ) :
    SmoothAlong i A := by
  let _ : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := Submersion.underlyingRealManifold
  intro W Z _ _ _ _ _ a r v hr' hv
  obtain ⟨F,hF,eF⟩ := connectionInFrame i hs ht A ha hr (r a)
  obtain ⟨w,hw,ew⟩ := plot_velocity hv
  let d := chartAt W a
  let e := chartAt D (r a)
  let k : W → D := fun y => e (r (d.symm y))
  have hk : ContDiffAt ℝ ∞ k (d a) := chart_smooth hr'
  have he : k (d a) = e (r a) := by
    unfold k
    rw [d.left_inv (mem_chart_source W a)]
  have hf : ContDiffAt ℝ ∞ F (k (d a)) := by rw [he]; exact hF
  have h := (smooth_after hk hf).clm_apply hw
  apply (manifold_after (forward_smooth ℝ (p := a) (mem_chart_source W a))
    (model_smooth h)).congr_of_eventuallyEq
  filter_upwards [hr'.continuousAt.eventually eF,ew,
    d.open_source.mem_nhds (mem_chart_source W a)] with z hz hz' hzd
  change A (i.inc (r z)) (v z) = F (e (r (d.symm (d z)))) (w (d z))
  rw [d.left_inv hzd, ← hz (w (d z)), ← hz']
  rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open private velocity_plot from NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalConnectionForms
open private adjoint_inverse from NonlinearBKNMorphism.Geometry.HiggsBundles.AdjointBracketNormalization

section Charts

variable {T M : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace M] [ChartedSpace T M] [IsManifold 𝓘(ℝ,T) ∞ M]

private theorem chartPlot (x : M) (u : T) :
    let e := chartAt T x
    let a := (e x,u)
    let p := fun z : T × T => e.symm z.1
    ContMDiffAt 𝓘(ℝ,T × T) 𝓘(ℝ,T) ∞ p a ∧
    TangentPlot T (T × T) a p (fun z => frame x z.1 z.2) := by
  intro e a p
  have ht := e.map_source (mem_chart_source T x)
  have hp : ContMDiffAt 𝓘(ℝ,T × T) 𝓘(ℝ,T) ∞ p a :=
    (back_smooth ℝ (p := x) ht).comp a (model_smooth contDiffAt_fst)
  refine ⟨hp,velocity_plot hp Prod.snd contDiffAt_snd ?_⟩
  have hx : p a = x := e.left_inv (mem_chart_source T x)
  filter_upwards [(continuousAt_fst (p := a)).eventually (e.open_target.mem_nhds ht)]
    with z hz
  rw [hx]
  change frame x (e (e.symm z.1)) z.2 = _
  rw [e.right_inv hz]

end Charts

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IP" => 𝓘(ℝ,P.model)
local notation "IH" => 𝓘(ℝ,H.model)
local notation "IR" => 𝓘(ℝ,D)
local notation "JP" => 𝓘(ℂ,P.model)
local notation "JH" => 𝓘(ℂ,H.model)

/-- Pull back along the reduction, then undo the injective Lie algebra map. -/
private theorem smoothReducedForm [IsManifold 𝓘(ℝ,D) ∞ R]
    (i : WeakReduction π J K D R) (hs : i.split)
    (A : P.carrier → P.model →L[ℂ] H.model) (AK : R → D →L[ℝ] K)
    (ha : ∀ r u, A (i.inc r) (i.di r u) = i.dhom (AK r u))
    (h : SmoothAlong i A) : SmoothOne D K (fun r v => AK r v) := by
  have hi : Function.Injective i.dhom := by
    intro u v huv
    have eq : (u,(0 : K)) = (v,(0 : K)) :=
      hs.1 (by change i.dhom u + _ = i.dhom v + _; rw [huv])
    exact congrArg Prod.fst eq
  obtain ⟨L,hL⟩ := i.dhom.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hl (v : K) : L (i.dhom v) = v := LinearMap.congr_fun hL v
  intro x u
  let e := chartAt D x
  let a := (e x,u)
  let r := fun z : D × D => e.symm z.1
  let v := fun z : D × D => frame x z.1 z.2
  obtain ⟨hr,c,hc,he⟩ := chartPlot x u
  have hp : TangentPlot P.model (D × D) a (i.inc ∘ r) (fun z => i.di (r z) (v z)) := by
    refine ⟨i.inc ∘ c,(i.smooth _).comp _ hc,?_⟩
    filter_upwards [he] with z hz
    have hd := tangent_after (tangent_has hz.2.1)
      (tangent_has ((i.smooth _).mdifferentiableAt (by simp)))
    refine ⟨congrArg i.inc hz.1,hd.mdifferentiableAt,?_⟩
    have hu : tangentD ℝ ℝ P.model (fun t => i.inc (c (z,t))) 0 1 =
        i.di (c (z,0)) (tangentD ℝ ℝ D (fun t => c (z,t)) 0 1) :=
      congrArg (fun f : ℝ →L[ℝ] P.model => f 1) hd.mfderiv
    rw [hz.1,hz.2.2] at hu
    exact hu
  have hA := contMDiffAt_iff_contDiffAt.mp (h _ _ a r _ hr hp)
  have hB := (L.toContinuousLinearMap.contDiff (n := ∞)).contDiffAt (x := A (i.inc (r a)) (i.di (r a) (v a)))
  apply (hB.comp a hA).congr_of_eventuallyEq
  exact Eventually.of_forall fun z =>
    ((congrArg L (ha (r z) (v z))).trans (hl _)).symm

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

private theorem realLie (H : ComplexManifold.{0}) [Group H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] :
    LieGroup 𝓘(ℝ,H.model) ∞ H.carrier := by
  let : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := Submersion.underlyingRealManifold
  let : ContMDiffMul 𝓘(ℝ,H.model) ∞ H.carrier := by
    constructor
    intro x
    have hm := contMDiff_mul 𝓘(ℂ,H.model) ∞ x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  constructor
  intro g
  have hi := contMDiff_inv 𝓘(ℂ,H.model) ∞ g
  rw [contMDiffAt_iff] at hi ⊢
  exact ⟨hi.1,hi.2.restrict_scalars ℝ⟩

open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType (adjointAt innerMap)

/-- Differentiate the family of conjugations in the identity chart, holding
the group parameter fixed when taking the derivative. -/
private theorem smoothAdApply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : W} {g : W → H.carrier} {v : W → H.model}
    (hg : ContMDiffAt 𝓘(ℝ,W) IH ∞ g a) (hv : ContDiffAt ℝ ∞ v a) :
    ContDiffAt ℝ ∞ (fun z => adjointAt (L := H.model) (g z) (v z)) a := by
  let _ := realLie H
  let e := chartAt H.model (1 : H.carrier)
  let b := e 1
  let m := fun z : W × H.model => e (g z.1 * e.symm z.2 * (g z.1)⁻¹)
  have hf : ContMDiffAt 𝓘(ℝ,W × H.model) 𝓘(ℝ,W) ∞ Prod.fst (a,b) :=
    model_smooth contDiffAt_fst
  have hj : ContMDiffAt 𝓘(ℝ,W × H.model) IH ∞ Prod.snd (a,b) :=
    model_smooth contDiffAt_snd
  have hx := manifold_after hf hg
  have hy := manifold_after hj (back_smooth ℝ (p := (1 : H.carrier))
    (e.map_source (mem_chart_source H.model 1)))
  have hq : g a * e.symm b * (g a)⁻¹ ∈ e.source := by
    rw [show e.symm b = 1 from e.left_inv (mem_chart_source H.model 1),mul_one,mul_inv_cancel]
    exact mem_chart_source H.model _
  have hm : ContDiffAt ℝ ∞ m (a,b) :=
    chart_smooth (manifold_after ((hx.mul hy).mul hx.inv)
      (forward_smooth ℝ (p := (1 : H.carrier)) hq))
  have he (x : W) : fderiv ℝ (fun y => m (x,y)) b =
      (adjointAt (L := H.model) (g x)).restrictScalars ℝ := by
    have hc (k : H.carrier) : ContMDiffAt JH JH ∞ (fun _ : H.carrier => k) 1 :=
      contMDiffAt_const
    have hi : ContMDiffAt JH JH ∞ (id : H.carrier → H.carrier) 1 := contMDiffAt_id
    have hd := (chart_derivative (((hc (g x)).mul hi).mul (hc (g x)⁻¹))).restrictScalars ℝ
    change HasFDerivAt (fun y => chartAt H.model (g x * 1 * (g x)⁻¹)
      (g x * e.symm y * (g x)⁻¹)) ((adjointAt (L := H.model) (g x)).restrictScalars ℝ) b at hd
    rw [mul_one,mul_inv_cancel] at hd
    exact hd.fderiv
  have hD := smooth_second (m := m) (a := a) (b := b) hm
  rw [funext he] at hD
  exact hD.clm_apply hv

private theorem underlyingAt {X Y : ComplexManifold.{0}} {f : X.carrier → Y.carrier}
    {x : X.carrier} (h : ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Y.model) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- Compare a reduced section with a principal frame using the group coordinate.
The resulting right translation takes the given point to the reduced section. -/
private theorem returnToReduction (i : WeakReduction π J K D R)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : W} {p : W → P.carrier} (hp : ContMDiffAt 𝓘(ℝ,W) IP ∞ p a) :
    ∃ (r : W → R) (g : W → H.carrier), ContMDiffAt 𝓘(ℝ,W) IR ∞ r a ∧
      ContMDiffAt 𝓘(ℝ,W) IH ∞ g a ∧ ∀ᶠ z in 𝓝 a, π.act (p z,g z) = i.inc (r z) := by
  let _ := realLie H
  let s := π.proj ∘ p
  have hs : ContMDiffAt 𝓘(ℝ,W) IS ∞ s a := (underlyingAt (π.regularProj _)).comp a hp
  obtain ⟨U,σ,_,ho,hu,hσ,_⟩ := i.bundle.frames (s a)
  obtain ⟨V,ρ,τ,hv,h₀,_,hτ⟩ := π.frames (s a)
  let r := σ ∘ s
  let q := i.inc ∘ r
  let g := fun z => (τ (p z))⁻¹ * τ (q z)
  have hr : ContMDiffAt 𝓘(ℝ,W) IR ∞ r a := (hσ _ hu).2.1.comp a hs
  have hq : ContMDiffAt 𝓘(ℝ,W) IP ∞ q a := (i.smooth _).comp a hr
  have hbase (z : W) (hz : s z ∈ U) : π.proj (q z) = s z :=
    (i.over _).trans (hσ _ hz).1
  have ht (y : P.carrier) (hy : π.proj y ∈ V) : ContMDiffAt IP IH ∞ τ y :=
    underlyingAt (hτ y hy).2
  refine ⟨r,g,hr,?_,?_⟩
  · exact ((ht (p a) h₀).comp a hp).inv.mul
      ((ht (q a) (by rw [hbase a hu]; exact h₀)).comp a hq)
  · filter_upwards [hs.continuousAt.eventually (ho.mem_nhds hu),
        hs.continuousAt.eventually (hv.mem_nhds h₀)] with z hz hy
    have hb := hbase z hz
    have h₁ : π.act (ρ (s z),τ (p z)) = p z := (hτ (p z) hy).1
    have h₂ := (hτ (q z) (by rw [hb]; exact hy)).1
    rw [hb] at h₂
    calc
      π.act (p z,g z) = π.act (π.act (ρ (s z),τ (p z)),g z) := by rw [h₁]
      _ = π.act (ρ (s z),τ (q z)) := by rw [π.rightMul,show τ (p z) * g z = τ (q z)
        from mul_inv_cancel_left _ _]
      _ = _ := h₂

omit [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] in
private theorem rightActPlot
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : W} {p q : W → P.carrier} {v : W → P.model} {g : W → H.carrier}
    (hp : TangentPlot P.model W a p v) (hg : ContMDiffAt 𝓘(ℝ,W) IH ∞ g a)
    (hq : ∀ᶠ z in 𝓝 a, π.act (p z,g z) = q z) :
    TangentPlot P.model W a q (fun z =>
      tangentD ℂ P.model P.model (fun t => π.act (t,g z)) (p z) (v z)) := by
  obtain ⟨c,hc,he⟩ := hp
  have ha : ContMDiff (ModelWithCorners.prod IP IH) IP ∞ π.act := by
    intro x
    have hm := π.regularAct x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  have hf : ContMDiffAt (𝓘(ℝ,W).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,W) ∞ Prod.fst (a,(0 : ℝ)) :=
    contMDiffAt_fst
  refine ⟨fun z => π.act (c z,g z.1),(ha _).comp _ (hc.prodMk (hg.comp _ hf)),?_⟩
  filter_upwards [he,hq] with z hz hqz
  let f := fun t => π.act (t,g z)
  have hs : ContMDiffAt JP JP ∞ f (c (z,0)) :=
    (π.regularAct _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)
  have hd := tangent_after (tangent_has hz.2.1) (real_derivative hs)
  refine ⟨(congrArg f hz.1).trans hqz,hd.mdifferentiableAt,?_⟩
  have h₁ : tangentD ℝ ℝ P.model (fun t => f (c (z,t))) 0 1 =
      tangentD ℂ P.model P.model f (c (z,0)) (tangentD ℝ ℝ P.model (fun t => c (z,t)) 0 1) :=
    congrArg (fun L : ℝ →L[ℝ] P.model => L 1) hd.mfderiv
  rw [hz.1,hz.2.2] at h₁
  exact h₁

private theorem smoothFullForm (i : WeakReduction π J K D R)
    (A : P.carrier → P.model →L[ℂ] H.model)
    (he : ∀ (g : H.carrier) (p : P.carrier) (u : P.model),
      A (π.act (p,g)) (tangentD ℂ P.model P.model (fun t => π.act (t,g)) p u) =
      tangentD ℂ H.model H.model (fun h => g⁻¹*h*g) 1 (A p u))
    (h : SmoothAlong i A) : SmoothOne P.model H.model (fun p u => A p u) := by
  let _ : IsManifold IP ∞ P.carrier := Submersion.underlyingRealManifold
  intro x u
  let e := chartAt P.model x
  let a := (e x,u)
  let p := fun z : P.model × P.model => e.symm z.1
  let v := fun z : P.model × P.model => frame x z.1 z.2
  obtain ⟨hp,hv⟩ := chartPlot x u
  obtain ⟨r,g,hr,hg,hq⟩ := returnToReduction (p := p) (a := a) i hp
  let w := fun z => tangentD ℂ P.model P.model (fun t => π.act (t,g z)) (p z) (v z)
  have hw : TangentPlot P.model (P.model × P.model) a (i.inc ∘ r) w :=
    rightActPlot π hv hg hq
  have hA := contMDiffAt_iff_contDiffAt.mp (h _ _ a r w hr hw)
  apply (smoothAdApply hg hA).congr_of_eventuallyEq
  filter_upwards [hq] with z hz
  have hd : A (i.inc (r z)) (w z) = adjointAt (L := H.model) (g z)⁻¹ (A (p z) (v z)) := by
    rw [← hz]
    unfold adjointAt innerMap
    rw [inv_inv]
    exact he (g z) (p z) (v z)
  change A (p z) (v z) = adjointAt (L := H.model) (g z) (A (i.inc (r z)) (w z))
  rw [hd]
  exact (congrArg (fun L : H.model →L[ℂ] H.model => L (A (p z) (v z)))
    (adjoint_inverse (L := H.model) (g z))).symm

/-- Smoothness along the reduction propagates to both connection forms. -/
theorem smoothBothForms [IsManifold 𝓘(ℝ,D) ∞ R]
    (i : WeakReduction π J K D R) (hs : i.split)
    (A : P.carrier → P.model →L[ℂ] H.model) (AK : R → D →L[ℝ] K)
    (ha : ∀ r u, A (i.inc r) (i.di r u) = i.dhom (AK r u))
    (he : ∀ (g : H.carrier) (p : P.carrier) (u : P.model),
      A (π.act (p,g)) (tangentD ℂ P.model P.model (fun t => π.act (t,g)) p u) =
      tangentD ℂ H.model H.model (fun h => g⁻¹*h*g) 1 (A p u))
    (h : SmoothAlong i A) :
    SmoothOne D K (fun r v => AK r v) ∧ SmoothOne P.model H.model (fun p u => A p u) :=
  ⟨smoothReducedForm i hs A AK ha h,smoothFullForm i A he h⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]

/-- Forgetting complex scalars preserves the actual orbit maps and projection. -/
private def realAtlasOfComplex
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier) :
    PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier where
  proj := π.proj
  act := π.act
  regularProj x := by
    have h := π.regularProj x
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  regularAct x := by
    have h := π.regularAct x
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  rightOne := π.rightOne
  rightMul := π.rightMul
  over := π.over
  torsor := π.torsor
  frames s := by
    obtain ⟨U,σ,τ,ho,hs,hσ,hτ⟩ := π.frames s
    refine ⟨U,σ,τ,ho,hs,fun z hz => ⟨(hσ z hz).1,?_,(hσ z hz).2.2⟩,
      fun p hp => ⟨(hτ p hp).1,?_⟩⟩
    · have h := (hσ z hz).2.1
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1,h.2.restrict_scalars ℝ⟩
    · have h := (hτ p hp).2
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- For a complex principal bundle the real smoothness of the horizontal
lift follows from smoothness of the form and the tangent decomposition. -/
theorem smoothComplexLift
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (A : P.carrier → P.model →L[ℂ] H.model)
    (ha : SmoothOne P.model H.model (fun p u => A p u))
    (l : P.carrier → S.model →L[ℂ] P.model)
    (hd : ∀ p u, l p (tangentD ℂ P.model S.model π.proj p u) +
      tangentD ℂ H.model P.model (fun g => π.act (p,g)) 1 (A p u) = u) :
    SmoothLift P.model S.model π.proj (fun p b => l p b) := by
  let _ : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := Submersion.underlyingRealManifold
  refine smooth_horizontal (realAtlasOfComplex π) (fun p => (A p).restrictScalars ℝ) ha
    (fun p => (l p).restrictScalars ℝ) ?_
  intro p u
  have ho : ContMDiffAt 𝓘(ℂ,H.model) 𝓘(ℂ,P.model) ∞ (fun g => π.act (p,g)) 1 :=
    (π.regularAct _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)
  have hb : tangentD ℝ P.model S.model π.proj p u = tangentD ℂ P.model S.model π.proj p u :=
    congrArg (fun L : P.model →L[ℝ] S.model => L u) (real_derivative (π.regularProj p)).mfderiv
  have he : tangentD ℝ H.model P.model (fun g => π.act (p,g)) 1 (A p u) =
      tangentD ℂ H.model P.model (fun g => π.act (p,g)) 1 (A p u) :=
    congrArg (fun L : H.model →L[ℝ] P.model => L (A p u)) (real_derivative ho).mfderiv
  exact (congrArg₂ (fun b v => l p b + v) hb he).trans (hd p u)

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]
  [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ D]

/-- The algebraic splittings and their forms are the actual horizontal
lifts and connection forms of a compatible pair of smooth connections. -/
theorem makeConnections (i : WeakReduction π J K D R) (hs : i.split)
    (ht : ∀ r, i.tangentSplit r) (L : Axes.Algebraic π) (M : Axes.Algebraic i.bundle)
    (ha : ∀ r u, L.a (i.inc r) (i.di r u) = i.dhom (M.a r u)) :
    ∃ (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle),
      A.horizontal = L.l ∧ AK.horizontal = M.l ∧ A.form = L.a ∧ AK.form = M.a := by
  have hr (r : R) (ξ : K) : L.a (i.inc r) (i.di r (i.orbit r ξ)) = i.dhom ξ :=
    (ha r (i.orbit r ξ)).trans (congrArg i.dhom (M.reproduces r ξ))
  have hv := smoothAlong i hs ht L.a (fun r u => ⟨M.a r u,ha r u⟩) hr
  obtain ⟨hM,hL⟩ := smoothBothForms i hs L.a M.a ha L.equivariant hv
  have hl := smoothComplexLift π L.a hL L.l L.decompose
  have hm := smooth_horizontal i.bundle M.a hM M.l M.decompose
  exact ⟨L.toConnection hl hL,M.toConnection hm hM,rfl,rfl,rfl,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end
