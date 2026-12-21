import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalDolbeaultCurvature
import NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

/-!
Li–Sheng, Definition 5.3, the quantifier over arbitrary inducing
principal connections. EqualityOfInducedConnections represents a
connection by a form together with its smooth horizontal lift.
Here the lift and every identity required by that representation are
constructed from a smooth equivariant form reproducing fundamental
vectors. Smoothness is checked on the library's parameterized curves.
The given partial operator identifies the kernel of the projection
with the fundamental vectors. The construction uses the supplied form
itself to correct horizontal lifts.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (induced)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles

namespace PrincipalForms

section Plots

variable {T P W Z : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace P] [ChartedSpace T P] [IsManifold 𝓘(ℝ,T) ∞ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace Z] [ChartedSpace W Z]
  {a : Z} {p : Z → P} {u : Z → T}

/-- Express the velocity of a smooth family of curves in a fixed chart. -/
private lemma plot_velocity (h : TangentPlot T W a p u) :
    ∃ v : W → T, ContDiffAt ℝ ∞ v (chartAt W a a) ∧
      ∀ᶠ z in 𝓝 a, frame (p a) (chartAt T (p a) (p z))
        (v (chartAt W a z)) = u z := by
  obtain ⟨c,hc,hu⟩ := h
  let d := chartAt W a
  let x := d a
  let f : W × ℝ → P := fun z => c (d.symm z.1,z.2)
  let m := centered T f (x,(0 : ℝ))
  have hx : d.symm x = a := d.left_inv (mem_chart_source W a)
  have hf : ContinuousAt f (x,0) := by
    have h₁ : ContinuousAt (fun z : W × ℝ => z.1) (x,0) := continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun z : W × ℝ => z.2) (x,0) := continuous_snd.continuousAt
    have hs : ContinuousAt c (d.symm x,0) := by
      rw [hx]
      exact hc.continuousAt
    exact continuous_after (f := fun z : W × ℝ => (d.symm z.1,z.2))
      (g := c) (x := (x,0))
      ((continuous_after h₁ (d.symm.continuousAt
        (d.map_source (mem_chart_source W a)))).prodMk h₂) hs
  have h₀ : f (x,0) = c (a,0) := by
    change c (d.symm x,0) = c (a,0)
    rw [hx]
  have hm : ContDiffAt ℝ ∞ m (x,0) := by
    unfold m centered
    rw [h₀]
    have hs := (contMDiffAt_iff.mp hc).2
    exact hs.contDiffAt (Filter.mem_of_superset Filter.univ_mem (fun w _ => ⟨w,rfl⟩))
  let v : W → T := fun y => fderiv ℝ m (y,0) (0,1)
  have hi : ContDiffAt ℝ ∞ (fun y : W => (y,(0 : ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hv : ContDiffAt ℝ ∞ v x :=
    (smooth_after hi (hm.fderiv_right (m := ∞) (by simp))).clm_apply
      (show ContDiffAt ℝ ∞ (fun _ : W => ((0 : W),(1 : ℝ))) x from contDiffAt_const)
  refine ⟨v,hv,?_⟩
  have hn : ∀ᶠ z in 𝓝 (x,(0 : ℝ)), HasFDerivAt (centered T f z)
      ((frame (f (x,0)) (m z)).comp (fderiv ℝ m z)) z := center_changes hf hm
  have hd : ContinuousAt (fun z : Z => (d z,(0 : ℝ))) a :=
    (d.continuousAt (mem_chart_source W a)).prodMk continuous_const.continuousAt
  filter_upwards [hd.eventually hn, d.open_source.mem_nhds (mem_chart_source W a), hu]
    with z h₁ h₂ h₃
  have h₄ : HasFDerivAt (fun t : ℝ => (d z,t)) (ContinuousLinearMap.inr ℝ W ℝ) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (d z) (0 : ℝ)).prodMk (hasFDerivAt_id 0)
  have h₅ : HasFDerivAt (fun t : ℝ => centered T f (d z,0) (d z,t))
      (tangentD ℝ ℝ T (fun t : ℝ => c (z,t)) 0) 0 := by
    have he : (fun t : ℝ => centered T f (d z,0) (d z,t)) =
        fun t => chartAt T (c (z,0)) (c (z,t)) := by
      funext t
      simp only [centered, f, d.left_inv h₂]
    rw [he]
    exact preferred (tangent_has h₃.2.1)
  have h₆ := h₁.comp (f := fun t : ℝ => (d z,t)) 0 h₄
  have k : frame (f (x,0)) (m (d z,0)) (v (d z)) =
      tangentD ℝ ℝ T (fun t : ℝ => c (z,t)) 0 1 :=
    congrArg (fun D : ℝ →L[ℝ] T => D 1) (h₆.unique h₅)
  have h₇ : f (x,0) = p a := h₀.trans hu.self_of_nhds.1
  have h₈ : m (d z,0) = chartAt T (p a) (p z) := by
    have hz : f (d z,0) = p z := by
      change c (d.symm (d z),0) = p z
      rw [d.left_inv h₂, h₃.1]
    unfold m centered
    rw [h₇,hz]
  rw [h₇,h₈,h₃.2.2] at k
  exact k

/-- A smooth coordinate velocity is realized by the straight line in
that chart through the varying point. -/
private lemma velocity_plot (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,T) ∞ p a)
    (v : W → T) (hv : ContDiffAt ℝ ∞ v (chartAt W a a))
    (he : ∀ᶠ z in 𝓝 a, frame (p a) (chartAt T (p a) (p z))
      (v (chartAt W a z)) = u z) : TangentPlot T W a p u := by
  let d := chartAt W a
  let e := chartAt T (p a)
  let x := d a
  let r : Z × ℝ → T := fun z => e (p z.1) + z.2 • v (d z.1)
  have hr : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞ r (a,0) := by
    have h₁ : ContinuousAt (fun z : Z × ℝ => z.1) (a,0) := continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun z : Z × ℝ => z.2) (a,0) := continuous_snd.continuousAt
    have h₃ := continuous_after (continuous_after h₁ hp.continuousAt)
      (e.continuousAt (mem_chart_source T (p a)))
    have h₄ := continuous_after (continuous_after h₁
      (d.continuousAt (mem_chart_source W a))) hv.continuousAt
    refine contMDiffAt_iff.mpr ⟨h₃.add (h₂.smul h₄), ?_⟩
    let k : W → T := fun y => e (p (d.symm y))
    have hk : ContDiffAt ℝ ∞ k x := chart_smooth hp
    have hf : ContDiffAt ℝ ∞ (fun z : W × ℝ => z.1) (x,0) :=
      contDiff_fst.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun z : W × ℝ => z.2) (x,0) :=
      contDiff_snd.contDiffAt
    have ha := (smooth_after hf hk).add (hs.smul (smooth_after hf hv))
    have hh : ContDiffAt ℝ ∞ (fun z : W × ℝ => r (d.symm z.1,z.2)) (x,0) := by
      apply ha.congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually
        (d.open_target.mem_nhds (d.map_source (mem_chart_source W a)))] with z hz
      change e (p (d.symm z.1)) + z.2 • v (d (d.symm z.1)) =
        e (p (d.symm z.1)) + z.2 • v z.1
      rw [d.right_inv hz]
    exact hh.contDiffWithinAt
  have rz (z : Z) : r (z,0) = e (p z) := by
    simp only [r, zero_smul, add_zero]
  have back (z : Z) (hz : p z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ e.symm (r (z,0)) := by
    rw [rz]
    exact back_smooth ℝ (p := p a) (e.map_source hz)
  refine ⟨fun z => e.symm (r z),
    (back a (mem_chart_source T (p a))).comp (a,0) hr, ?_⟩
  filter_upwards [he, hp.continuousAt.eventually
    (e.open_source.mem_nhds (mem_chart_source T (p a)))] with z h hz
  let b : ℝ →L[ℝ] T := (ContinuousLinearMap.id ℝ ℝ).smulRight (v (d z))
  have hd : HasFDerivAt (fun t : ℝ => r (z,t)) b 0 := by
    have ht : HasFDerivAt (fun t : ℝ => e (p z) + b t) (0 + b) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (e (p z)) (0 : ℝ)).add b.hasFDerivAt
    rw [zero_add] at ht
    exact ht
  have hmf : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) (fun t : ℝ => r (z,t)) 0 b :=
    ⟨hd.continuousAt, hd.hasFDerivWithinAt⟩
  have hb := tangent_after hmf (tangent_has ((back z hz).mdifferentiableAt (by simp)))
  refine ⟨?_, hb.mdifferentiableAt, ?_⟩
  · rw [rz,e.left_inv hz]
  · have eq : tangentD ℝ ℝ T (fun t : ℝ => e.symm (r (z,t))) 0 1 =
        frame (p a) (r (z,0)) ((1 : ℝ) • v (d z)) :=
      congrArg (fun D : ℝ →L[ℝ] T => D 1) hb.mfderiv
    rw [rz,one_smul] at eq
    exact eq.trans h

end Plots

end PrincipalForms

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [IsManifold 𝓘(ℝ,T) ∞ P]

namespace PrincipalForms

variable (π : PrincipalAtlas ℝ B L T S H P)

private lemma projected {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {f : M → P} {g : M → S} {x : M}
    {A : E →L[ℝ] T} {C : E →L[ℝ] B}
    (hf : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,T) f x A)
    (hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,B) g x C)
    (he : ∀ᶠ y in 𝓝 x, π.proj (f y) = g y) :
    (baseD π (f x)).comp A = C := by
  have h := preferred (tangent_after hf
    (tangent_has ((projection_smooth π (f x)).mdifferentiableAt (by simp))))
  let e := chartAt E x
  have h₀ : ∀ᶠ y in 𝓝 (e.symm (e x)), π.proj (f y) = g y := by
    rw [e.left_inv (mem_chart_source E x)]
    exact he
  apply h.unique
  apply (preferred hg).congr_of_eventuallyEq
  filter_upwards [(e.symm.continuousAt
    (e.map_source (mem_chart_source E x))).eventually h₀] with z hz
  change chartAt B (π.proj (f x)) (π.proj (f (e.symm z))) =
    chartAt B (g x) (g (e.symm z))
  rw [he.self_of_nhds,hz]

lemma base_orbit (p : P) (ξ : L) : baseD π p (orbit π p ξ) = 0 := by
  have hc : HasMFDerivAt 𝓘(ℝ,L) 𝓘(ℝ,B) (fun _ : H => π.proj p) 1
      (0 : L →L[ℝ] B) :=
    ⟨continuous_const.continuousAt,
      (hasFDerivAt_const (𝕜 := ℝ) (chartAt B (π.proj p) (π.proj p))
        (chartAt L (1 : H) 1)).hasFDerivWithinAt⟩
  have h := projected π (tangent_has ((action_orbit π p).mdifferentiableAt (by simp)))
    hc (Eventually.of_forall fun g => π.over p g)
  change (baseD π (π.act (p,1))).comp (orbit π p) = 0 at h
  rw [π.rightOne] at h
  exact congrArg (fun A : L →L[ℝ] B => A ξ) h

lemma base_translate (g : H) (p : P) (u : T) :
    baseD π (π.act (p,g)) (translate π g p u) = baseD π p u := by
  have h := projected π (tangent_has ((action_right π p g).mdifferentiableAt (by simp)))
    (tangent_has ((projection_smooth π p).mdifferentiableAt (by simp)))
    (Eventually.of_forall fun q => π.over q g)
  exact congrArg (fun A : T →L[ℝ] B => A u) h

/-- A principal frame translated by its group coordinate passes through p.
Its derivative splits the derivative of the projection. -/
lemma base_section (p : P) : ∃ j : B →L[ℝ] T, ∀ b, baseD π p (j b) = b := by
  obtain ⟨O,σ,τ,hO,hp,hσ,hτ⟩ := π.frames (π.proj p)
  let s := π.proj p
  let c := chartAt B s
  have hid : HasMFDerivAt 𝓘(ℝ,B) 𝓘(ℝ,B) (id : S → S) s
      (ContinuousLinearMap.id ℝ B) := by
    have e : (fun z => c (c.symm z)) =ᶠ[𝓝 (c s)] id := by
      filter_upwards [c.open_target.mem_nhds
        (c.map_source (mem_chart_source B s))] with z hz
      exact c.right_inv hz
    exact ⟨continuous_id.continuousAt,
      ((hasFDerivAt_id (𝕜 := ℝ) (c s)).congr_of_eventuallyEq e).hasFDerivWithinAt⟩
  let f : S → P := fun y => π.act (σ y,τ p)
  have hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ f s :=
    manifold_after (f := σ) (g := fun q : P => π.act (q,τ p)) (x := s)
      (hσ s hp).2.1 (action_right π (σ s) (τ p))
  have e : ∀ᶠ y in 𝓝 s, π.proj (f y) = id y := by
    filter_upwards [hO.mem_nhds hp] with y hy
    exact (π.over (σ y) (τ p)).trans (hσ y hy).1
  have k := projected π (tangent_has (hf.mdifferentiableAt (by simp))) hid e
  have h₁ : f s = p := (hτ p hp).1
  rw [h₁] at k
  exact ⟨tangentD ℝ B T f s, fun b => congrArg (fun A : B →L[ℝ] B => A b) k⟩

section Lift

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace Z] [ChartedSpace W Z]
  {a : Z} {p : Z → P} {u : Z → T} {b : Z → B}

/-- Subtraction of the vertical component preserves smooth tangent plots. -/
private lemma corrected_velocity (α : P → T →L[ℝ] L)
    (ha : SmoothOne T L (fun q v => α q v))
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,T) ∞ p a) (hu : TangentPlot T W a p u) :
    TangentPlot T W a p (fun z => u z - orbit π (p z) (α (p z) (u z))) := by
  obtain ⟨v,hv,ev⟩ := plot_velocity hu
  obtain ⟨r,hr,er⟩ := orbit_in_frame π (p a)
  let d := chartAt W a
  let e := chartAt T (p a)
  let k : W → T := fun y => e (p (d.symm y))
  have hk : ContDiffAt ℝ ∞ k (d a) := chart_smooth hp
  have eq : k (d a) = e (p a) := by
    unfold k
    rw [d.left_inv (mem_chart_source W a)]
  have hs : ContDiffAt ℝ ∞ r (k (d a)) := by
    rw [eq]
    exact hr
  have hα : ContDiffAt ℝ ∞ (coeff α (p a)) (k (d a)) := by
    rw [eq]
    exact regular_of_test α (p a) (ha (p a) 0)
  let w : W → T := fun y => v y - r (k y) (coeff α (p a) (k y) (v y))
  have hw : ContDiffAt ℝ ∞ w (d a) :=
    hv.sub ((smooth_after hk hs).clm_apply ((smooth_after hk hα).clm_apply hv))
  refine velocity_plot hp w hw ?_
  filter_upwards [ev, hp.continuousAt.eventually er,
    hp.continuousAt.eventually (e.open_source.mem_nhds (mem_chart_source T (p a))),
    d.open_source.mem_nhds (mem_chart_source W a)] with z hv₀ hr₀ he hd
  have h₀ : k (d z) = e (p z) := by
    unfold k
    rw [d.left_inv hd]
  have h₁ : coeff α (p a) (e (p z)) (v (d z)) = α (p z) (u z) := by
    change α (e.symm (e (p z))) (frame (p a) (e (p z)) (v (d z))) = _
    rw [e.left_inv he,hv₀]
  change frame (p a) (e (p z))
    (v (d z) - r (k (d z)) (coeff α (p a) (k (d z)) (v (d z)))) = _
  rw [h₀,h₁,map_sub,hr₀,hv₀]

/-- Lift a family of base curves by holding the group coordinate fixed
in a local principal trivialization. -/
private lemma lift_plot (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,T) ∞ p a)
    (hb : TangentPlot B W a (π.proj ∘ p) b) :
    ∃ u : Z → T, TangentPlot T W a p u ∧
      ∀ᶠ z in 𝓝 a, baseD π (p z) (u z) = b z := by
  obtain ⟨c,hc,ec⟩ := hb
  obtain ⟨O,σ,τ,hO,ha,hσ,hτ⟩ := π.frames (π.proj (p a))
  have h₀ : c (a,0) ∈ O := by
    rw [ec.self_of_nhds.1]
    exact ha
  let f : Z × ℝ → P := fun z => π.act (σ (c z),τ (p z.1))
  have hf : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞ f (a,0) := by
    have h₁ : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞
        (fun z : Z × ℝ => σ (c z)) (a,0) := (hσ _ h₀).2.1.comp (a,0) hc
    have h₂ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,L) ∞ (fun z => τ (p z)) a :=
      manifold_after (f := p) (g := τ) hp (hτ _ ha).2
    have h₃ : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ)))
        ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) ∞
        (fun z : Z × ℝ => (σ (c z),τ (p z.1))) (a,0) := by
      have hcf : ContinuousAt (fun z : Z × ℝ => z.1) (a,0) :=
        continuous_fst.continuousAt
      have hct : ContinuousAt (fun z : Z × ℝ => τ (p z.1)) (a,0) :=
        continuous_after (f := fun z : Z × ℝ => z.1)
          (g := fun y : Z => τ (p y)) (x := (a,0)) hcf h₂.continuousAt
      refine contMDiffAt_iff.mpr ⟨h₁.continuousAt.prodMk hct, ?_⟩
      have hs := (contMDiffAt_iff.mp h₁).2
      have hm := hs.contDiffAt
        (Filter.mem_of_superset Filter.univ_mem (fun w _ => ⟨w,rfl⟩))
      have hz : ContDiffAt ℝ ∞ (fun z : W × ℝ => z.1) (chartAt W a a,0) :=
        contDiff_fst.contDiffAt
      have hm₂ := smooth_after hz (chart_smooth h₂)
      exact (hm.prodMk hm₂).contDiffWithinAt
    exact (π.regularAct (σ (c (a,0)),τ (p a))).comp (a,0) h₃
  let u : Z → T := fun z => tangentD ℝ ℝ T (fun t : ℝ => f (z,t)) 0 1
  have hn : ∀ᶠ z in 𝓝 a, π.proj (p z) ∈ O :=
    hp.continuousAt.eventually
      ((projection_smooth π (p a)).continuousAt.eventually (hO.mem_nhds ha))
  have h : ∀ᶠ z in 𝓝 a, f (z,0) = p z ∧
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) (fun t : ℝ => f (z,t)) 0 ∧
      baseD π (p z) (u z) = b z := by
    filter_upwards [ec,hn] with z hz hzO
    have ht : c (z,0) ∈ O := by
      rw [hz.1]
      exact hzO
    have ef : f (z,0) = p z := by
      change π.act (σ (c (z,0)),τ (p z)) = p z
      rw [hz.1]
      exact (hτ _ hzO).1
    have dσ := tangent_has ((hσ _ ht).2.1.mdifferentiableAt (by simp))
    have dg := tangent_has
      ((action_right π (σ (c (z,0))) (τ (p z))).mdifferentiableAt (by simp))
    have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) (fun t : ℝ => f (z,t)) 0 :=
      (tangent_after (tangent_after (tangent_has hz.2.1) dσ) dg).mdifferentiableAt
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), π.proj (f (z,t)) = c (z,t) := by
      filter_upwards [hz.2.1.continuousAt.eventually (hO.mem_nhds ht)] with t htt
      exact (π.over (σ (c (z,t))) (τ (p z))).trans (hσ _ htt).1
    have hk := projected π (tangent_has hd) (tangent_has hz.2.1) he
    have eq : baseD π (f (z,0)) (u z) = b z :=
      (congrArg (fun D : ℝ →L[ℝ] B => D 1) hk).trans hz.2.2
    rw [ef] at eq
    exact ⟨ef,hd,eq⟩
  exact ⟨u, ⟨f,hf,h.mono fun z hz => ⟨hz.1,hz.2.1,rfl⟩⟩,
    h.mono fun _ hz => hz.2.2⟩

end Lift

/-- The decomposition formula forces the horizontal lift to be smooth.
In particular no smooth choice of pointwise right inverses is assumed. -/
lemma smooth_horizontal (α : P → T →L[ℝ] L)
    (ha : SmoothOne T L (fun p u => α p u)) (j : P → B →L[ℝ] T)
    (hd : ∀ p u, j p (baseD π p u) + orbit π p (α p u) = u) :
    SmoothLift T B π.proj (fun p b => j p b) := by
  intro W Z nW rW tZ cZ mZ a p b hp hb
  obtain ⟨u,hu,eb⟩ := lift_plot π hp hb
  obtain ⟨c,hc,ec⟩ := corrected_velocity π α ha hp hu
  refine ⟨c,hc,?_⟩
  filter_upwards [ec,eb] with z hz ez
  refine ⟨hz.1,hz.2.1,hz.2.2.trans ?_⟩
  have d := hd (p z) (u z)
  rw [ez] at d
  exact (eq_sub_of_add_eq d).symm

end PrincipalForms

open PrincipalForms

namespace PrincipalDolbeault

variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
  {π : PrincipalAtlas ℝ B L T S H P} (D : PrincipalDolbeault π)

include D in
/-- On the principal bundle of the given partial operator, every smooth
principal connection form in the usual sense has the library's complete
connection structure, with exactly the original form. -/
theorem connection_of_form (α : P → T →L[ℝ] L)
    (ha : SmoothOne T L (fun p u => α p u))
    (hr : ∀ p ξ, α p (orbit π p ξ) = ξ)
    (he : ∀ g p u, α (π.act (p,g)) (translate π g p u) = inverseAd g (α p u)) :
    ∃ A : PrincipalConnection π, A.form = α := by
  let s : P → B →L[ℝ] T := fun p => Classical.choose (base_section π p)
  have hs (p : P) (b : B) : baseD π p (s p b) = b :=
    Classical.choose_spec (base_section π p) b
  let j : P → B →L[ℝ] T := fun p =>
    s p - (orbit π p).comp ((α p).comp (s p))
  have hj (p : P) (b : B) : baseD π p (j p b) = b := by
    change baseD π p (s p b - orbit π p (α p (s p b))) = b
    rw [map_sub,hs,base_orbit,sub_zero]
  have hk (p : P) (b : B) : α p (j p b) = 0 := by
    change α p (s p b - orbit π p (α p (s p b))) = 0
    rw [map_sub,hr,sub_self]
  have unique (p : P) (u v : T) (hu : baseD π p u = baseD π p v)
      (hv : α p u = α p v) : u = v := by
    obtain ⟨ξ,hξ⟩ := D.vertical_representation p (u - v)
      (by rw [map_sub,hu,sub_self])
    have e := hr p ξ
    rw [hξ,map_sub,hv,sub_self] at e
    rw [← e,map_zero] at hξ
    exact sub_eq_zero.mp hξ.symm
  have hd (p : P) (u : T) : j p (baseD π p u) + orbit π p (α p u) = u := by
    apply unique p
    · rw [map_add,hj,base_orbit,add_zero]
    · rw [map_add,hk,hr,zero_add]
  have hi (g : H) (p : P) (b : B) :
      translate π g p (j p b) = j (π.act (p,g)) b := by
    apply unique (π.act (p,g))
    · rw [base_translate,hj,hj]
    · rw [he,hk,hk,map_zero]
  let A : PrincipalConnection π :=
    { horizontal := j
      form := α
      smoothHorizontal := PrincipalForms.smooth_horizontal π α ha j hd
      smoothForm := ha
      splits := hj
      kills := hk
      reproduces := hr
      decompose := hd
      invariant := hi
      formEquivariant := he }
  exact ⟨A,rfl⟩

/-- The induction condition on an arbitrary connection form is precisely
agreement with the given partial form on its natural domain. -/
theorem induces_form_iff (α : P → T →L[ℝ] L)
    (ha : SmoothOne T L (fun p u => α p u))
    (hr : ∀ p ξ, α p (orbit π p ξ) = ξ)
    (he : ∀ g p u, α (π.act (p,g)) (translate π g p u) = inverseAd g (α p u)) :
    (∃ A : PrincipalConnection π, A.form = α ∧ induced A = D.J) ↔
      ∀ p u v h, D.value p u v h = α p v - Complex.I • α p u := by
  constructor
  · intro h
    obtain ⟨A,hα,hA⟩ := h
    rw [← hα]
    exact (D.induces_iff A).mp hA
  · intro h
    obtain ⟨A,hα⟩ := D.connection_of_form α ha hr he
    refine ⟨A,hα,(D.induces_iff A).mpr ?_⟩
    rw [hα]
    exact h

/-- The defining global induction condition also has the usual
form-only description, with smoothness, reproduction and equivariance. -/
theorem exists_inducing_form :
    ∃ α : P → T →L[ℝ] L,
      SmoothOne T L (fun p u => α p u) ∧
      (∀ p ξ, α p (orbit π p ξ) = ξ) ∧
      (∀ g p u, α (π.act (p,g)) (translate π g p u) = inverseAd g (α p u)) ∧
      (∀ p u v h, D.value p u v h = α p v - Complex.I • α p u) := by
  obtain ⟨A,hA⟩ := D.inducedValue
  exact ⟨A.form, A.smoothForm, A.reproduces, A.formEquivariant, hA⟩

end PrincipalDolbeault

end ComplexFiberBundle.Geometry.HiggsBundles

end