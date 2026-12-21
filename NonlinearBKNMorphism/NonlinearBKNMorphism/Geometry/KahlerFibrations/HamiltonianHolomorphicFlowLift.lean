import NonlinearBKNMorphism.Geometry.KahlerFibrations.RegularFrameAction
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HamiltonianLogLaw
import NonlinearBKNMorphism.Geometry.KahlerFibrations.LiftedCircleAction
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactHolomorphicFlow
import Mathlib

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
  {f : ι → Y → ℝ} {F : HolFlow n Y}

open LineFlow

variable {om : Forms n Y} {h : Y → ℝ} {L : ℝ → ι → ι → Y → ℂ}

/-- In an angular coordinate the horizontal lift has angular speed
    df(JW)/2. The vertical correction subtracts h times the period-one
    generator. We include both the base derivative and a local angular
    representative of the actual flow maps. -/
def CorrectedGenerator (H : LineAtlas n Y ι) (F : HolFlow n Y) (f : ι → Y → ℝ)
    (h : Y → ℝ) (L : ℝ → ι → ι → Y → ℂ) : Prop :=
  ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
    HasDerivAt (fun s => reader c ((F.φ s).e (c.param x))) (F.W c x) 0 ∧
    ∃ (q : ℝ) (b : ℝ → ℝ), connection (f i ∘ c.param) x (F.W c x) q = 0 ∧
      b 0 = 0 ∧ HasDerivAt b (q - h (c.param x)) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (F.φ t).e (c.param x) ∈ H.U i ∧ ∀ r,
        L t i i (c.param x) * angleVector (f i (c.param x)) r =
          angleVector (f i ((F.φ t).e (c.param x))) (r + b t)

variable [BorelSpace Y]

private theorem preserve_curvature (ho : Kahler om) (hf : Metric H f)
    (he : ChernEquals H om f) {t : ℝ} {l : ι → ι → Y → ℂ}
    (hr : Regular H F f t l) : Stabilizes H om (F.φ t) := by
  refine ⟨?_,l,hr.1⟩
  funext c x
  let d := move (F.φ t) c
  change om d x = om c x
  by_cases hx : x ∈ c.dom
  · obtain ⟨i,hi⟩ := H.cover (c.param x)
    obtain ⟨j,hj⟩ := H.cover (d.param x)
    have hu := hr.1.2.1 i j c x hx hi hj
    have hn : (l i j ∘ c.param) x ≠ 0 := hr.1.1 i j _ hi hj
    have ha : f j ∘ d.param =ᶠ[𝓝 x] f i ∘ c.param + height ∘ (l i j ∘ c.param) := by
      filter_upwards [(c.hol x hx).continuousAt.eventually ((H.isOpen i).eventually_mem hi),
        (d.hol x hx).continuousAt.eventually ((H.isOpen j).eventually_mem hj)] with z hz hz'
      exact hr.2 i j _ hz hz'
    ext v w
    rw [← he j d _ hx hj,← he i c _ hx hi]
    change curvature (f j ∘ d.param) x v w = curvature (f i ∘ c.param) x v w
    rw [curvature_germ ha,curvature_add (hf.1 i c x hx hi) (height_phase_germ hu hn).1,
      height_flat hu hn,add_zero]
  · rw [(ho.1 c).2.1 _ hx,(ho.1 d).2.1 _ hx]

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

private theorem corrected_speed {A : ι → Y → ℂ} {δ : ℝ} {a : Y → ι}
    (law : LogLaw H F f A)
    (hA : ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
      A i (c.param x) = generatorLog (f i ∘ c.param) (h ∘ c.param) (F.W c) x)
    (hδ : 0 < δ) (ha : ∀ y, Stays H F (δ+δ) (a y) y)
    {B : ℝ → Y → ℂ} (hB : ∀ t, |t| < δ → B t = raw H F A a t) :
    CorrectedGenerator H F f h (fun t => coordinate H F t (B t)) := by
  intro i c x hx hi
  let y := c.param x
  have hy : (F.φ 0).e y ∈ chartSet c := by rw [F.zero]; exact ⟨x,hx,rfl⟩
  refine ⟨?_,?_⟩
  · have e := F.velocity c 0 y hy
    rw [F.zero,show reader c y = x from (patchInverse c).choose_spec.1 _ hx] at e
    exact e
  have hy' : (F.φ 0).e y ∈ H.U i := by rw [F.zero]; exact hi
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    ((F.continuous_curve y).continuousAt.eventually ((H.isOpen i).eventually_mem hy'))
  let ρ := min r δ
  have hp : 0 < ρ := lt_min hr hδ
  have hρ : ρ ≤ δ := min_le_right _ _
  have hk : Stays H F ρ i y := by
    intro s hs
    apply hu
    rw [Real.dist_eq,sub_zero]
    exact hs.trans_le (min_le_left _ _)
  let b := fun s => -(orbitIntegral F A i s y).im / (2 * Real.pi)
  refine ⟨fderiv ℝ (f i ∘ c.param) x (Complex.I • F.W c x)/2,b,
    sub_self _,by simp [b,orbitIntegral],?_,?_⟩
  · have hD := law.deriv hk (t := 0) (by simpa using hp)
    rw [F.zero,hA i c x hx hi] at hD
    exact (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hD).neg).div_const
      (2 * Real.pi)).congr_deriv (generatorLog_angular _ _ _ _)
  · have ha' : ∀ z, Stays H F (ρ+ρ) (a z) z :=
      fun z s hs => ha z _ (hs.trans_le (add_le_add hρ hρ))
    filter_upwards [continuous_abs.continuousAt.eventually
      (Iio_mem_nhds (show |(0:ℝ)| < ρ by simpa using hp))] with t ht
    have ht' : |t| < ρ := ht
    have hty := hk t ht'
    refine ⟨hty,fun s => ?_⟩
    change coordinate H F t (B t) i i y * angleVector (f i y) s =
      angleVector (f i ((F.φ t).e y)) (s+b t)
    rw [hB _ (ht'.trans_le hρ),raw_coordinate law ha' hk ht' hi hty,
      diag hty,diag hi,one_mul,mul_one,law.weight hk ht',← angleVector_mul,mul_comm]
    exact congrArg (fun z => angleVector (f i y) s * z)
      (exp_height_phase (fun _ : Coord n => orbitIntegral F A i t y) x).symm

/-- A smooth one-parameter group of holomorphic unitary line maps with
    the indicated infinitesimal generator in the normalized circle atlas. -/
structure CorrectedLift (H : LineAtlas n Y ι) (F : HolFlow n Y) (om : Forms n Y)
    (f : ι → Y → ℝ) (hf : Metric H f) (h : Y → ℝ)
    (L : ℝ → ι → ι → Y → ℂ) : Prop where
  unitary : ∀ t, UnitaryLift H f (F.φ t) (L t)
  action : LineAction H F f hf L unitary
  smooth : ∀ t, Joint H F t L
  generator : CorrectedGenerator H F f h L
  stabilizes : ∀ t, Stabilizes H om (F.φ t)

variable [CompactSpace Y] [T2Space Y]

omit [T2Space Y] in
theorem lift_of_hamiltonian (F : HolFlow n Y)
    (ho : Kahler om) (hf : Metric H f) (he : ChernEquals H om f)
    (h : Y → ℝ) (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (h ∘ c.param) c.dom)
    (hd : ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (h ∘ c.param) x v = om c x (F.W c x) v) :
    ∃ L, CorrectedLift H F om f hf h L := by
  obtain ⟨A,law,hA⟩ := generator_log_law F hf he h hs hd
  obtain ⟨δ,hδ,hc⟩ := uniform_frames H F
  choose a ha using hc
  have hc : ∀ y, ∃ k, ∀ᶠ z in 𝓝 y, Stays H F (δ+δ) k z := fun y => ⟨a y,ha y⟩
  have ha' : ∀ y, Stays H F (δ+δ) (a y) y := fun y => (ha y).self_of_nhds
  obtain ⟨B,hB,hb⟩ := global_multiplier law ha' hδ
  let L := fun t => coordinate H F t (B t)
  have hr : ∀ t, Regular H F f t (L t) := regular_all law ha' hc hB hb hf hδ
  have hu : ∀ t, UnitaryLift H f (F.φ t) (L t) := fun t => (hr t).unitary hf
  refine ⟨L,hu,line_action F hf L hu ?_ ?_,joint_all law ha' hc hB hb hf hδ,
    corrected_speed law hA hδ ha' hB,fun t => preserve_curvature ho hf he (hr t)⟩
  · intro i y hi
    have h0 : |(0:ℝ)| < δ := by simpa using hδ
    have hy : (F.φ 0).e y ∈ H.U i := by rwa [F.zero]
    unfold L
    rw [hB _ h0,raw_coordinate law ha' ((ha' y).shrink hδ) h0 hi hy,
      multiplier_zero,F.zero,mul_one,H.cocycle _ _ _ _ hi ((ha' y).mem (by positivity)) hi,diag hi]
  · intro t u i j k y _ hj _
    exact coordinate_comp (hb t u y) j hj i k

/-- A real holomorphic field on a compact complex manifold integrates to
    a complete real flow. If its contraction with a Kähler representative
    of the first Chern class is dh, this flow lifts to a smooth unitary
    holomorphic line action with circle generator Wʰᵒʳ − hE. -/
theorem hamiltonianHolomorphicFlowLift (ho : Kahler om) (hH : InChernClass H om)
    (Z : holFields (Coord n) Y) (h : Y → ℝ)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (h ∘ c.param) c.dom)
    (hd : ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (h ∘ c.param) x v = om c x (patchField Z c x) v) :
    ∃ F : HolFlow n Y, F.W = patchField Z ∧
      ∃ f, ∃ hf : Metric H f, ChernEquals H om f ∧ NormalizedConnection H om f ∧
      ∃ L, CorrectedLift H F om f hf h L := by
  obtain ⟨F,hF⟩ := compactHolomorphicFlow Z
  obtain ⟨f,hf,he⟩ := chern_metric ho hH
  refine ⟨F,hF,f,hf,he,circle_connection hf he,lift_of_hamiltonian F ho hf he h hs ?_⟩
  rw [hF]
  exact hd

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
