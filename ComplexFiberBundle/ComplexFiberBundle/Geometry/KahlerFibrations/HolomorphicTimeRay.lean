import ComplexFiberBundle.Geometry.KahlerFibrations.LiftableFields
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "E" => Coord n

open private preferredAtlas motion_velocity from
  ComplexFiberBundle.Geometry.KahlerFibrations.CompactHolomorphicFlow

/-- Local uniqueness of real ODEs, uniformly for initial data near a
fixed point. The same interval works on a neighborhood of that point. -/
private lemma real_unique {D B : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace B] {b : B} {V : D → D} {f g : ℝ × B → D}
    (hv : ContDiffAt ℂ 1 V (f (0,b)))
    (hf : ContinuousAt f (0,b)) (hg : ContinuousAt g (0,b))
    (h0 : ∀ y, f (0,y) = g (0,y))
    (df : ∀ᶠ p in 𝓝 ((0 : ℝ),b), HasDerivAt (fun t => f (t,p.2)) (V (f p)) p.1)
    (dg : ∀ᶠ p in 𝓝 ((0 : ℝ),b), HasDerivAt (fun t => g (t,p.2)) (V (g p)) p.1) :
    f =ᶠ[𝓝 (0,b)] g := by
  obtain ⟨K,S,hS,lip⟩ := hv.exists_lipschitzOnWith
  have ht : S ∈ 𝓝 (g (0,b)) := h0 b ▸ hS
  have h := (df.and (hf.tendsto.eventually (eventually_mem_set.mpr hS))).and
    (dg.and (hg.tendsto.eventually (eventually_mem_set.mpr ht)))
  rw [nhds_prod_eq] at h
  obtain ⟨r,hr,U,hU,h⟩ := Metric.eventually_nhds_prod_iff.mp h
  have hm : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  rw [EventuallyEq,nhds_prod_eq]
  apply Filter.eventually_prod_iff.mpr
  refine ⟨fun t => t ∈ Ioo (-r) r, isOpen_Ioo.mem_nhds hm, _, hU, ?_⟩
  intro t ht y hy
  have sol (u : ℝ) (hu : u ∈ Ioo (-r) r) := h
    (show dist u 0 < r by rw [Real.dist_eq,sub_zero,abs_lt]; exact hu) hy
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => S)
    (f := fun u => f (u,y)) (g := fun u => g (u,y)) (fun _ _ => lip) hm
    (fun u hu => (sol u hu).1) (fun u hu => (sol u hu).2) (h0 y) ht

variable {W : ↥(holFields (Coord n) Y)}

omit [BorelSpace Y] in
/-- Restriction of a complex motion to a real ray solves the scaled
vector field equation. The time translation uses the germ of addition. -/
private lemma ray_velocity (M : Motion W) (c : ℂ) (d : Patch n Y) (x : Y)
    (hx : x ∈ chartSet d) :
    ∀ᶠ p : ℝ × Y in 𝓝 ((0 : ℝ),x),
      HasDerivAt (fun t : ℝ => reader d (M.F (c * t,p.2)))
        (patchField (c • W) d (reader d (M.F (c * p.1,p.2)))) p.1 := by
  let k : ℝ × Y → ℂ × Y := fun p => (c * p.1,p.2)
  have hk : Tendsto k (𝓝 (0,x)) (𝓝 (0,x)) := by
    have h : Continuous k := by unfold k; fun_prop
    simpa only [k,Complex.ofReal_zero,mul_zero] using h.tendsto (0,x)
  have l : Tendsto (fun p : ℝ × Y => ((0:ℂ),k p)) (𝓝 (0,x)) (𝓝 (0,0,x)) :=
    tendsto_const_nhds.prodMk_nhds hk
  filter_upwards [(M.limit x |>.comp hk).eventually (d.openImage.eventually_mem hx),
    l.eventually (M.addition preferredAtlas x).eventually_nhds] with p hp hadd
  have h₁ : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c 0 := by
    have r : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      change HasDerivAt Complex.ofRealCLM (1:ℂ) 0
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
    simpa using r.const_mul c
  have h₂ := motion_velocity M d _ hp
  have h₃ : HasDerivAt (fun t : ℝ => reader d (M.F (c * t,M.F (k p))))
      (c • patchField W d (reader d (M.F (k p)))) (p.1 - p.1) := by
    rw [sub_self]
    have hm : HasDerivAt (fun t : ℂ => reader d (M.F (t,M.F (k p))))
        (patchField W d (reader d (M.F (k p)))) (c * ((0:ℝ):ℂ)) := by
      rw [Complex.ofReal_zero,mul_zero]
      exact h₂
    have hcomp := hm.scomp (h := fun t : ℝ => c * (t : ℂ)) (0 : ℝ) h₁
    exact hcomp
  have scale (z : E) : patchField (c • W) d z = c • patchField W d z :=
    map_smul (fderiv ℂ (reader d ∘ (chartAt E (d.param z)).symm)
      (chartAt E (d.param z) (d.param z))) c (W.val _)
  rw [scale]
  apply (h₃.comp_sub_const p.1 p.1).congr_of_eventuallyEq
  have lim : Tendsto (fun t : ℝ => (c * ((t - p.1 : ℝ):ℂ),k p))
      (𝓝 p.1) (𝓝 (0,k p)) := by
    have h : Continuous (fun t : ℝ => (c * ((t - p.1 : ℝ):ℂ),k p)) := by fun_prop
    simpa using h.tendsto p.1
  filter_upwards [lim.eventually hadd] with t ht
  have e : c * ((t - p.1 : ℝ):ℂ) + c * p.1 = c * t := by push_cast; ring
  exact congrArg (reader d) (by simpa only [k,e] using ht.symm)

omit [BorelSpace Y] in
private theorem agreement_at (M : Motion W) (c : ℂ) (F : HolFlow n Y)
    (h : F.W = patchField (c • W)) (x : Y) (d : Patch n Y) (hx : x ∈ chartSet d) :
    ∀ᶠ p : ℝ × Y in 𝓝 ((0:ℝ),x), M.F (c * p.1,p.2) = (F.φ p.1).e p.2 := by
  let A : ℝ × Y → Y := fun p => M.F (c * p.1,p.2)
  let B := fun p : ℝ × Y => (F.φ p.1).e p.2
  have limA : Tendsto A (𝓝 (0,x)) (𝓝 x) := by
    apply (M.limit x).comp (f := fun p : ℝ × Y => (c * p.1,p.2))
    have hc : Continuous (fun p : ℝ × Y => (c * p.1,p.2)) := by fun_prop
    simpa only [Complex.ofReal_zero,mul_zero] using hc.tendsto (0,x)
  have limB : Tendsto B (𝓝 (0,x)) (𝓝 x) := by
    simpa only [F.zero] using F.continuous.tendsto (0,x)
  have a0 : ∀ y, A (0,y) = y := by simp [A,M.initial]
  have b0 : ∀ y, B (0,y) = y := F.zero
  have hA : ContinuousAt (reader d ∘ A) (0,x) := by
    unfold ContinuousAt
    rw [Function.comp_apply,a0]
    exact (readSpec d hx).2.2.continuousAt.tendsto.comp limA
  have hB : ContinuousAt (reader d ∘ B) (0,x) := by
    unfold ContinuousAt
    rw [Function.comp_apply,b0]
    exact (readSpec d hx).2.2.continuousAt.tendsto.comp limB
  have h0 : ∀ y, (reader d ∘ A) (0,y) = (reader d ∘ B) (0,y) := by
    intro y
    rw [Function.comp_apply,Function.comp_apply,a0,b0]
  have hv : ContDiffAt ℂ 1 (patchField (c • W) d) ((reader d ∘ A) (0,x)) := by
    rw [Function.comp_apply,a0,← h]
    exact ((F.hol d).contDiffAt (d.openDom.mem_nhds (readSpec d hx).1)).of_le (by simp)
  have e : (reader d ∘ A) =ᶠ[𝓝 (0,x)] (reader d ∘ B) := by
    apply real_unique hv hA hB h0 (ray_velocity M c d x hx)
    filter_upwards [limB.eventually (d.openImage.eventually_mem hx)] with p hp
    rw [← h]
    exact F.velocity d p.1 p.2 hp
  filter_upwards [limA.eventually (d.openImage.eventually_mem hx),
    limB.eventually (d.openImage.eventually_mem hx),e] with p ha hb he
  exact (readSpec d ha).2.1.symm.trans
    ((congrArg d.param he).trans (readSpec d hb).2.1)

/-- The real flow of the scaled field agrees with the corresponding ray
of the complex flow for one time interval valid everywhere on Y. -/
theorem flow_agreement [CompactSpace Y] (M : Motion W) (c : ℂ) (F : HolFlow n Y)
    (h : F.W = patchField (c • W)) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ y, M.F (c * t,y) = (F.φ t).e y := by
  have hk : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set Y),
      M.F (c * t,y) = (F.φ t).e y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) y
    exact agreement_at M c F h y d hd
  exact hk.mono fun _ ht y => ht y (mem_univ _)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
