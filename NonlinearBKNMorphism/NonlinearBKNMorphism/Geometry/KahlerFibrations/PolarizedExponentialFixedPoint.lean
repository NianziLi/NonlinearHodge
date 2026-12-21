import NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionRestriction
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private constant_of_patch_velocity
  from NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionDifferential

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

/-- Real lines in the exponential chart, read in the centered manifold chart.
    The differential hypothesis identifies their parameters with the actual generators. -/
private theorem exponential_line (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (X : G.model) :
    (complexFrame G).Line X (fun s => c.exp (s • X)) ∧
    ContDiffAt ℝ ∞ (fun s : ℝ => (complexFrame G).read (c.exp (s • X))) 0 := by
  let : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ _
  let e := chartAt G.model (1 : G.carrier)
  let f := e ∘ c.exp
  have he : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have h0 : c.exp 0 ∈ e.source := by rw [c.exp_zero]; exact he
  have hU := e.open_source.preimage hol.continuous
  have hc : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) e :=
    mdifferentiable_chart _
  have hf : AnalyticAt ℂ f 0 := by
    have hh : DifferentiableOn ℂ f (c.exp ⁻¹' e.source) := fun z hz =>
      (mdifferentiableAt_iff_differentiableAt.mp
        ((hc.mdifferentiableAt hz).comp z (hol z))).differentiableWithinAt
    exact MultiComplexRegularity.differentiableOn_analyticOnNhd hU hh _ h0
  have hh : fderiv ℂ f 0 X = X := by
    have hd' := hd X
    rw [chartD,mfderiv,ite_eq_left (hol 0)] at hd'
    change fderivWithin ℂ (chartAt G.model (c.exp 0) ∘ c.exp)
      (range (id : G.model → G.model)) 0 X = X at hd'
    rw [c.exp_zero, Set.range_id, fderivWithin_univ] at hd'
    exact hd'
  have hsm : ContDiffAt ℝ ∞ f 0 := (hf.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hp : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const X
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => t • X) 0 := contDiffAt_id.smul contDiffAt_const
  have hy : c.exp ((0 : ℝ) • X) = 1 := by rw [zero_smul,c.exp_zero]
  refine ⟨⟨hy,c.exp_add X,?_,?_⟩,?_⟩
  · have h := (hol.continuous.tendsto ((0:ℝ) • X)).comp hs.continuousAt.tendsto
    rw [hy] at h
    exact h
  · have hder : HasFDerivAt f ((fderiv ℂ f 0).restrictScalars ℝ) ((0:ℝ) • X) := by
      rw [zero_smul]
      exact hf.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h := (hder.comp_hasDerivAt 0 hp).sub_const (e 1)
    have heq : (fderiv ℂ f 0).restrictScalars ℝ X = X := hh
    rw [heq] at h
    exact h
  · have h' : ContDiffAt ℝ ∞ f ((0:ℝ) • X) := by rw [zero_smul]; exact hsm
    exact (h'.comp 0 hs).sub contDiffAt_const

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  [CompactSpace Y] [T2Space Y]

/-- The flow is the given orbital action at every time, including in the
    non-isometric imaginary directions. -/
private theorem action_flow (A : PolarizedAction L (complexFrame G))
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (X : G.model) :
    ∃ F : HolFlow n Y, F.φ = (fun t : ℝ => A.act (c.exp (t • X))) ∧
      F.W = patchField (A.rho X) := by
  let C := complexFrame G
  let γ := fun t : ℝ => c.exp (t • X)
  obtain ⟨hγ,hg⟩ := exponential_line (G := G) c hd hol X
  have hcont : Continuous γ := hol.continuous.comp (continuous_id.smul continuous_const)
  have shift (t : ℝ) : ∀ᶠ s in 𝓝 t, γ s = C.pt (C.read (γ (s-t))) * γ t := by
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    filter_upwards [(hγ.tend.comp ht).eventually C.pt_read] with s hs
    rw [show C.pt (C.read (γ (s-t))) = γ (s-t) from hs]
    exact (congrArg γ (sub_add_cancel s t)).symm.trans (hγ.add _ _)
  obtain ⟨F,hF⟩ := compactHolomorphicFlow (A.rho X)
  have hr : ∀ d, ContDiffOn ℂ ∞ (patchField (A.rho X) d) d.dom := hF ▸ F.hol
  have hz (y) : (A.act (γ 0)).e y = y := by
    rw [show γ 0 = 1 from hγ.zero,A.one]
  have ha (t s y) : (A.act (γ (t+s))).e y = (A.act (γ t)).e ((A.act (γ s)).e y) := by
    rw [show γ (t+s) = γ t * γ s from hγ.add t s,A.mul]
  have hj : Continuous (fun p : ℝ × Y => (A.act (γ p.1)).e p.2) :=
    A.cont.comp ((hcont.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨fun t => A.act (γ t),patchField (A.rho X),hr,hz,ha,hj,?_,?_⟩,rfl,rfl⟩
  · intro b d t x hx hy
    let b' := move (A.act (γ t)) b
    let f := fun p : ℝ × Coord n => (C.read (γ (p.1-t)),p.2)
    have h₁ : ContDiffAt ℝ ∞ (fun s => C.read (γ s)) (((t,x) : ℝ × Coord n).1-t) := by
      simp only [sub_self]
      exact hg
    have h₂ : ContDiffAt ℝ ∞ f (t,x) :=
      (h₁.comp (f := fun p : ℝ × Coord n => p.1-t) (t,x)
        (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
    have h₃ : ContDiffAt ℝ ∞ (fun p : G.model × Coord n =>
        reader d ((A.act (C.pt p.1)).e (b'.param p.2))) (f (t,x)) := by
      simp only [f,sub_self,show γ 0 = 1 from hγ.zero,C.read_one]
      exact (A.regular b' d x hx hy).restrict_scalars ℝ
    apply (h₃.comp (t,x) h₂).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (shift t)] with p hp
    change reader d ((A.act (γ p.1)).e (b.param p.2)) =
      reader d ((A.act (C.pt (C.read (γ (p.1-t))))).e ((A.act (γ t)).e (b.param p.2)))
    rw [hp,A.mul]
  · intro d t y hy
    let x := reader d ((A.act (γ t)).e y)
    have hx : x ∈ d.dom := (readSpec d hy).1
    let q := fun z => reader d ((A.act (C.pt z)).e (d.param x))
    have hs : ContDiffAt ℝ ∞ q 0 :=
      ((A.eval_reg d x hx).restrict_scalars ℝ).comp (f := fun z => (z,x)) (0:G.model)
        (contDiffAt_id.prodMk contDiffAt_const)
    have hh : HasFDerivAt q (fderiv ℝ q 0) (C.read (γ 0)) := by
      rw [show γ 0 = 1 from hγ.zero,C.read_one]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hv : HasDerivAt (fun s => q (C.read (γ s))) (patchField (A.rho X) d x) (t-t) := by
      rw [sub_self,← A.rho_tangent d x hx]
      exact hh.comp_hasDerivAt 0 hγ.deriv
    apply (hv.comp_sub_const t t).congr_of_eventuallyEq
    filter_upwards [shift t] with s hs'
    rw [hs',A.mul]
    unfold q
    rw [show d.param x = (A.act (γ t)).e y from (readSpec d hy).2.1]

omit [CompactSpace Y] [T2Space Y] in
/-- A zero of the generator stays fixed. Differentiate the orbit at zero
    after postcomposing by the time-t map to obtain its derivative at t. -/
private theorem fixed_of_zero (F : HolFlow n Y) (b : Patch n Y) (x : Coord n)
    (hx : x ∈ b.dom) (hzero : F.W b x = 0) (t : ℝ) :
    (F.φ t).e (b.param x) = b.param x := by
  let f := fun s => (F.φ s).e (b.param x)
  refine (constant_of_patch_velocity (n := n) f (F.continuous_curve _) ?_ t).trans (F.zero _)
  intro d a ha
  let k := reader d ∘ (F.φ a).e
  have hk : DifferentiableAt ℝ (k ∘ b.param) x :=
    (transition_data (move (F.φ a) b) d hx ha).2.1.restrictScalars ℝ
  have hv := F.chart_deriv b 0 (b.param x) hx (F.zero _).symm (g := k) hk
  rw [hzero,map_zero] at hv
  have hw : HasDerivAt (fun s => k ((F.φ s).e (b.param x))) 0 (a-a) := by
    rw [sub_self]
    exact hv
  apply (hw.comp_sub_const a a).congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change reader d ((F.φ s).e (b.param x)) = reader d ((F.φ a).e ((F.φ (s-a)).e (b.param x)))
  rw [← F.add,add_comm a,sub_add_cancel]

/-- Each component has a common fixed point of the complex one-parameter
    subgroup whenever its real axis preserves the polarized Kähler form. -/
theorem exponential_fixed_point (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om) (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (X : G.model)
    (hX : ∀ t : ℝ, pull (A.act (c.exp (t • X))) om = om) (y : Y) :
    ∃ z ∈ connectedComponent y, ∀ t : ℂ, (A.act (c.exp (t • X))).e z = z := by
  obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol X
  have hi : Infinitesimal L om (A.rho X) := by
    refine ⟨F,fun b x _ => by rw [hF],?_⟩
    intro t
    rw [hφ]
    exact ⟨hX t,A.lift _⟩
  obtain ⟨h,hh,hder⟩ := (infinitesimal_iff ho hL _).mp hi
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  obtain ⟨z,hz,hmax⟩ := (isClosed_connectedComponent (x := y)).isCompact.exists_isMaxOn
    ⟨y,mem_connectedComponent⟩ hh.1.continuousOn
  obtain ⟨b,_,⟨x,hx,hxz⟩⟩ := smoothPatchCover (n := n) z
  have hm : IsLocalMax (h ∘ b.param) x := by
    have hz' : b.param x ∈ connectedComponent y := hxz.symm ▸ hz
    filter_upwards [(b.hol x hx).continuousAt (isOpen_connectedComponent.mem_nhds hz')] with u hu
    change h (b.param u) ≤ h (b.param x)
    rw [hxz]
    exact hmax hu
  have hzero : patchField (A.rho X) b x = 0 := by
    by_contra hv
    have hp := ((ho.1 b).2.2 x hx).2.2.1 _ hv
    rw [← hder b x hx,hm.fderiv_eq_zero] at hp
    exact (lt_irrefl _) hp
  refine ⟨z,hz,?_⟩
  intro t
  obtain ⟨E,he,hW⟩ := action_flow A c hd hol (t • X)
  have he0 : E.W b x = 0 := by
    rw [hW,map_smul,patch_csmul,hzero,smul_zero]
  have heq := fixed_of_zero E b x hx he0 1
  rw [he,hxz] at heq
  simpa only [one_smul] using heq

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
