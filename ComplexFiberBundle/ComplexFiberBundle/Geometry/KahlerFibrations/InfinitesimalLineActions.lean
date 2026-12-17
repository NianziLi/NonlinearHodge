import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionSamples
import ComplexFiberBundle.Geometry.KahlerFibrations.TimeDependentFrameTransport
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedInfinitesimalAction
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "Z" => Coord n
local notation "C" => complexFrame G

/-- A holomorphic infinitesimal linear automorphism of the given line bundle,
expressed by the logarithmic speeds in its original frames. -/
structure LinearLift (L : LineAtlas n Y ι) (W : holFields Z Y) (b : ι → Y → ℂ) : Prop where
  hol : ∀ i (c : Patch n Y) z, z ∈ c.dom → c.param z ∈ L.U i →
    ContDiffAt ℂ ∞ (b i ∘ c.param) z
  change : ∀ i j (c : Patch n Y) z, z ∈ c.dom → c.param z ∈ L.U i → c.param z ∈ L.U j →
    fderiv ℂ (L.τ i j ∘ c.param) z (patchField W c z) =
      (b j (c.param z) - b i (c.param z)) * L.τ i j (c.param z)

variable {W : ↥(holFields (Coord n) Y)} {b : ι → Y → ℂ}

theorem LinearLift.speed (hb : LinearLift L W b) (F : HolFlow n Y) (hf : F.W = patchField W) :
    FrameSpeed L F.φ (fun i y t => b i ((F.φ t).e y)) := by
  constructor
  · intro i c x hx t ht hi
    obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) ((F.φ t).e (c.param x))
    obtain ⟨hz,he,hr⟩ := readSpec d hd
    have hi' : d.param (reader d ((F.φ t).e (c.param x))) ∈ L.U i := he.symm ▸ hi
    have h := hb.hol i d _ hz hi'
    constructor
    · have hu := (F.smooth c d t x hx hd).comp (f := fun p : Z × ℝ => (p.2,p.1))
        (x,t) (contDiffAt_snd.prodMk contDiffAt_fst)
      apply ContDiffAt.contDiffWithinAt
      apply ((h.restrict_scalars ℝ).comp (x,t) hu).congr_of_eventuallyEq
      have hv : ContinuousAt (fun p : Z × ℝ => (F.φ p.2).e (c.param p.1)) (x,t) :=
        F.continuous.continuousAt.comp (continuousAt_snd.prodMk
          ((c.hol x hx).continuousAt.comp (f := Prod.fst) (x := (x,t)) continuousAt_fst))
      filter_upwards [hv.eventually (d.openImage.eventually_mem hd)] with u hu'
      exact congrArg (b i) (readSpec d hu').2.1.symm
    · have hv : DifferentiableAt ℂ (fun y => reader d ((F.φ t).e (c.param y))) x :=
        mdifferentiableAt_iff_differentiableAt.mp
          (hr.comp x (((F.φ t).hol _).comp x (c.hol _ hx)))
      apply ((h.differentiableAt (by simp)).comp x hv).congr_of_eventuallyEq
      filter_upwards [((F.φ t).e.continuous.continuousAt.comp
        (c.hol _ hx).continuousAt).eventually (d.openImage.eventually_mem hd)] with y hy
      exact congrArg (b i) (readSpec d hy).2.1.symm
  · intro i j y t ht hi hj
    obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) ((F.φ t).e y)
    obtain ⟨hz,he,_⟩ := readSpec d hd
    have hi' : d.param (reader d ((F.φ t).e y)) ∈ L.U i := by rw [he]; exact hi
    have hj' : d.param (reader d ((F.φ t).e y)) ∈ L.U j := by rw [he]; exact hj
    have hv := ((L.hol i j d _ hz hi' hj').differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hu := hv.comp_hasDerivAt t (F.velocity d t y hd)
    have hh := hb.change i j d _ hz hi' hj'
    rw [he] at hh
    rw [hf,ContinuousLinearMap.coe_restrictScalars',hh] at hu
    apply HasDerivAt.hasDerivWithinAt
    apply hu.congr_of_eventuallyEq
    filter_upwards [(F.continuous_curve y).continuousAt.eventually
      (d.openImage.eventually_mem hd)] with u hu'
    exact congrArg (L.τ i j) (readSpec d hu').2.1.symm

variable [CompactSpace Y] [T2Space Y]

theorem LinearLift.flow (hb : LinearLift L W b) :
    ∃ F : HolFlow n Y, F.W = patchField W ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ m, HolLift L (F.φ t) m := by
  obtain ⟨F,hf⟩ := compactHolomorphicFlow W
  exact ⟨F,hf,(hb.speed F hf).lift F.zero F.continuous.continuousOn⟩

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem flow_parameter (A : PolarizedAction L (complexFrame G)) (F : HolFlow n Y) (hf : ∀ t ∈ Icc (0:ℝ) 1, ∃ m, HolLift L (F.φ t) m) :
    ∃ j : ℝ → G.carrier, j 0 = 1 ∧ ∀ t ∈ Ioo (-1:ℝ) 1, ∀ y, (A.act (j t)).e y = (F.φ t).e y := by
  have ht (t : ℝ) : ∃ g, t ∈ Ioo (-1:ℝ) 1 → ∀ y, (A.act g).e y = (F.φ t).e y := by
    by_cases h : t ∈ Ioo (-1:ℝ) 1
    · by_cases hp : 0 ≤ t
      · obtain ⟨g,hg⟩ := (A.image _).mp (hf t ⟨hp,h.2.le⟩)
        exact ⟨g,fun _ => hg⟩
      · obtain ⟨g,hg⟩ := (A.image _).mp (hf (-t) ⟨by linarith,by linarith [h.1]⟩)
        refine ⟨g⁻¹,fun _ y => ?_⟩
        apply (A.act g).e.injective
        rw [← A.mul,mul_inv_cancel,A.one,hg,← F.add,neg_add_cancel,F.zero]
    · exact ⟨1,fun he => (h he).elim⟩
  choose j hj using ht
  refine ⟨j,A.faithful ?_,hj⟩
  funext y
  change (A.act (j 0)).e y = (A.act 1).e y
  rw [hj 0 (by simp),F.zero,A.one]

theorem flow_rho (A : PolarizedAction L (complexFrame G)) (F : HolFlow n Y) (hw : F.W = patchField W)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∃ m, HolLift L (F.φ t) m) :
    ∃ ξ : G.model, A.rho ξ = W := by
  obtain ⟨j,hj,hj'⟩ := flow_parameter A F hf
  obtain ⟨m,c,x,r,hx,hr,dr,he⟩ := observationCoordinates A
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by simp
  have hm := isOpen_Ioo.mem_nhds h0
  have hc : ∀ᶠ u in 𝓝 (0:ℝ), ∀ y, ContinuousAt (fun v => (A.act (j v)).e y) u := by
    filter_upwards [hm] with u hu y
    apply (F.continuous_curve y).continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hj' v hv y
  have hn := he j 0 hj hc
  let z := fun t i => motion F (c i) (-t) (x i)
  have hz : z 0 = x := by funext i; simp only [z,neg_zero,motion_zero F (c i) (hx i)]
  have hd : DifferentiableAt ℝ z 0 := by
    apply differentiableAt_pi.mpr
    intro i
    have hu : DifferentiableAt ℝ (fun t => motion F (c i) t (x i)) (-(0:ℝ)) := by
      rw [neg_zero]
      exact (motion_derivative F (c i) (hx i)).differentiableAt
    exact hu.comp (f := fun t => -t) 0 differentiableAt_id.neg
  let a := r ∘ z
  have ha : a 0 = 0 := by rw [show a 0 = r (z 0) from rfl,hz,hr]
  have da : DifferentiableAt ℝ a 0 := by
    apply DifferentiableAt.comp _ _ hd
    rw [hz]
    exact (dr.restrict_scalars ℝ).differentiableAt (by simp)
  have hact : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, (A.act ((complexFrame G).pt (a t))).e y = (F.φ t).e y := by
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [ht.eventually hn,ht.eventually hm] with t he' hm' y
    have hz' : observed A c x (j (-t)) = z t := by
      funext i
      unfold observed
      rw [hj' _ hm']
      rfl
    rw [hz'] at he'
    have h' : (complexFrame G).pt (a t) = (j (-t))⁻¹ := by rw [he',inv_inv]; rfl
    rw [h']
    apply (A.act (j (-t))).e.injective
    rw [← A.mul,mul_inv_cancel,A.one,hj' _ hm',← F.add,neg_add_cancel,F.zero]
  refine ⟨deriv a 0,patch_ext ?_⟩
  intro d u hu
  let k := fun v => reader d ((A.act ((complexFrame G).pt v)).e (d.param u))
  have dk : DifferentiableAt ℝ k 0 :=
    ((A.eval_reg d u hu).restrict_scalars ℝ).differentiableAt (by simp) |>.comp
      (f := fun v => (v,u)) (0:G.model) (differentiableAt_id.prodMk (differentiableAt_const u))
  have dc : DifferentiableAt ℝ k (a 0) := ha.symm ▸ dk
  have H := dc.hasFDerivAt.comp_hasDerivAt 0 da.hasDerivAt
  have eq : k ∘ a =ᶠ[𝓝 0] fun t => motion F d t u := by
    filter_upwards [hact] with t ht
    exact congrArg (reader d) (ht _)
  rw [ha] at H
  rw [← A.rho_tangent d u hu,← hw]
  exact (H.congr_of_eventuallyEq eq.symm).unique (motion_derivative F d hu)

theorem LinearLift.in_range (A : PolarizedAction L (complexFrame G)) (hb : LinearLift L W b) : ∃ ξ : G.model, A.rho ξ = W := by
  obtain ⟨F,hw,hf⟩ := hb.flow
  exact flow_rho A F hw hf

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
