import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseKillingFields
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKHolomorphicVariation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,E) ∞ Y] in
theorem smooth_insertion (ho : Kahler om) (F : HolFlow n Y) :
    SmoothCovectorField (fun c z => om c z (F.W c z)) := by
  constructor
  · intro c _ z hz
    exact ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).clm_apply
      (((F.hol c).contDiffAt (c.openDom.mem_nhds hz)).restrict_scalars ℝ)
  · intro c d h₁ h₂ z hz hi v
    have hy : changeParam c d z ∈ d.dom := (readSpec d hi).1
    have hg := (overlap_transition h₁ h₂ hz hi).differentiableAt (by simp)
    have h : ∀ᶠ x in 𝓝 z, c.param x = d.param (changeParam c d x) := by
      filter_upwards [(c.hol _ hz).continuousAt (d.openImage.mem_nhds hi)] with x hx
      exact (readSpec d hx).2.1.symm
    have ht := ho.2 c d z _ hz hy hg h (F.W c z) v
    rw [field_law F c d z _ hz hy hg h] at ht
    exact ht.symm

/-- The flow need not lift to any line bundle. -/
theorem potential_of_flow (ho : Kahler om) (F : HolFlow n Y) :
    ∃ u : Y → ℝ, SmoothPotential (n := n) u ∧
      ∀ c z, z ∈ c.dom → ∀ v w,
      ddc u c z v w = localExterior (fun t => om c t (F.W c t)) z v w := by
  refine exactRealPotential ho (smooth_insertion ho F) ?_
  obtain ⟨V,hV⟩ := flowField F
  intro c z hz v w
  have h : (fun t => om c t (F.W c t)) =ᶠ[𝓝 z] insertion om V c := by
    filter_upwards [c.openDom.mem_nhds hz] with t ht
    exact congrArg (om c t) (hV c t ht).symm
  dsimp only [localExterior]
  rw [h.fderiv_eq]
  exact lie_type ho V c z hz v w

omit [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,E) ∞ Y] in
theorem pull_zero (F : HolFlow n Y) (om : Forms n Y) : pull (F.φ 0) om = om := by
  funext c
  change om (move (F.φ 0) c) = om c
  have h : move (F.φ 0) c = c := by
    cases c
    simp only [move,Function.comp_def,F.zero]
  rw [h]

omit [CompactSpace Y] [T2Space Y] in
theorem smooth_pull_zero (ho : Kahler om) (F : HolFlow n Y) (c : Patch n Y)
    (x : E) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => pull (F.φ p.1) om c p.2) (0,x) := by
  let G := fun p : ℝ × E => motion F c p.1 p.2
  let R := fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hf : ContDiffAt ℝ ∞ G (0,x) :=
    F.smooth c c 0 x hx (by rw [F.zero]; exact ⟨x,hx,rfl⟩)
  have hr : ContDiffAt ℝ ∞ R (0,x) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hω : ContDiffAt ℝ ∞ (om c) (G (0,x)) := by
    rw [show G (0,x) = x from motion_zero F c hx]
    exact (ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)
  have hb : ContDiffAt ℝ ∞
      (fun p => (ContinuousLinearMap.compL ℝ E E ℝ).flip (R p)) (0,x) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp (0,x) hr
  have ht := hb.clm_comp ((hω.comp (0,x) hf).clm_comp hr)
  have hd : ∀ᶠ p in 𝓝 ((0 : ℝ),x), DifferentiableAt ℝ G p :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt_one)
  have hs : Tendsto Prod.snd (𝓝 ((0 : ℝ),x)) (𝓝 x) := continuousAt_snd
  have hp : Tendsto (fun p : ℝ × E => c.param p.2) (𝓝 (0,x)) (𝓝 (c.param x)) :=
    (c.hol x hx).continuousAt.tendsto.comp hs
  have ha : Tendsto (fun p : ℝ × E => (F.φ p.1).e (c.param p.2))
      (𝓝 (0,x)) (𝓝 (c.param x)) := by
    have h := (F.continuous.tendsto (0,c.param x)).comp (continuousAt_fst.tendsto.prodMk_nhds hp)
    rw [F.zero] at h
    exact h
  apply ht.congr_of_eventuallyEq
  filter_upwards [hd,hs.eventually (c.openDom.eventually_mem hx),
    ha.eventually (c.openImage.eventually_mem ⟨x,hx,rfl⟩)] with p h hdom him
  let d := move (F.φ p.1) c
  have he := transition_data d c (z := p.2) hdom him
  have hj : HasFDerivAt (fun y : E => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have eq : fderiv ℝ (changeParam d c) p.2 = R p :=
    (h.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2 hj).fderiv
  ext u v
  have hv := ho.2 d c p.2 (changeParam d c) hdom he.1 he.2.1 he.2.2 u v
  rw [eq] at hv
  exact hv

omit [CompactSpace Y] [T2Space Y] in
theorem derivative_pull (ho : Kahler om) (F : HolFlow n Y) (c : Patch n Y)
    (x : E) (hx : x ∈ c.dom) (v w : E) :
    HasDerivAt (fun t => pull (F.φ t) om c x v w)
      (localExterior (fun z => om c z (F.W c z)) x v w) 0 := by
  have he : (fun t => pull (F.φ t) om c x v w) =ᶠ[𝓝 (0:ℝ)]
      fun t => om c (motion F c t x) (fderiv ℝ (motion F c t) x v)
        (fderiv ℝ (motion F c t) x w) := by
    filter_upwards [motion_near F c hx] with t ht
    obtain ⟨hy,hg,hp'⟩ := transition_data (move (F.φ t) c) c hx ht
    exact ho.2 (move (F.φ t) c) c x _ hx hy hg hp' v w
  have hz : motion F c 0 =ᶠ[𝓝 x] id :=
    (c.openDom.eventually_mem hx).mono fun _ hy => motion_zero F c hy
  have hd : HasFDerivAt (om c) (fderiv ℝ (om c) x) (motion F c 0 x) := by
    rw [motion_zero F c hx]
    exact (((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h₀ := (hd.comp (0:ℝ) (motion_derivative F c hx).hasFDerivAt).hasDerivAt
  have h₁ := (h₀.clm_apply (motion_mixed F c hx v)).clm_apply (motion_mixed F c hx w)
  rw [cartan_kahler c.openDom hx (ho.1 c)
    ((((F.hol c).contDiffAt (c.openDom.mem_nhds hx)).restrict_scalars ℝ).differentiableAt (by simp))]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [Function.comp_apply,motion_zero F c hx,hz.fderiv_eq,fderiv_id,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,add_assoc,add_comm,add_left_comm] using h₁

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
