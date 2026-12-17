import ComplexFiberBundle.Geometry.KahlerFibrations.HolomorphicTimeRay
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups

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

open private preferredAtlas from
  ComplexFiberBundle.Geometry.KahlerFibrations.CompactHolomorphicFlow

variable [CompactSpace Y] [T2Space Y] {W : ↥(holFields (Coord n) Y)} {b : ι → Y → ℂ}

/-- The real line flow gives polarized automorphisms on both sides of
time zero by inversion. -/
private theorem ray_lift (h : LinearLift L W b) (M : Motion W) (c : ℂ) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∃ g : polarizedGroup L, ∀ y, g.val.e y = M.F (c * t,y) := by
  obtain ⟨F,hF,hp⟩ := (h.smul c).flow
  filter_upwards [flow_agreement M c F hF,Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1)] with t ht ht'
  by_cases hn : 0 ≤ t
  · exact ⟨⟨F.φ t,hp t ⟨hn,ht'.2.le⟩⟩,fun y => (ht y).symm⟩
  · let k : polarizedGroup L := ⟨F.φ (-t),hp (-t) ⟨by linarith,by linarith [ht'.1]⟩⟩
    refine ⟨k⁻¹,fun y => ?_⟩
    rw [ht]
    change (F.φ (-t)).e.symm y = _
    apply (F.φ (-t)).e.injective
    rw [Homeomorph.apply_symm_apply,← F.add,neg_add_cancel,F.zero]

/-- Decompose a small complex time into real and imaginary times. The
addition law identifies their polarized composition with the original
complex motion simultaneously on the whole compact fiber. -/
theorem complex_time_lift (h : LinearLift L W b) (M : Motion W) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∃ g : polarizedGroup L, ∀ y, g.val.e y = M.F (t,y) := by
  have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have hi : Tendsto Complex.im (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_im.tendsto 0
  have hadd : ∀ᶠ z in 𝓝 (0:ℂ), ∀ y ∈ (univ : Set Y),
      M.F (1 * z.re,M.F (Complex.I * z.im,y)) = M.F (z,y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    let k : ℂ × Y → ℂ × ℂ × Y := fun p => (1 * p.1.re,Complex.I * p.1.im,p.2)
    have lim : Tendsto k (𝓝 (0,y)) (𝓝 (0,0,y)) := by
      have hc : Continuous k := by unfold k; fun_prop
      simpa [k] using hc.tendsto (0,y)
    filter_upwards [lim.eventually (M.addition preferredAtlas y)] with p hp
    have e : (1:ℂ) * p.1.re + Complex.I * p.1.im = p.1 := by
      rw [one_mul,mul_comm Complex.I,Complex.re_add_im]
    simpa only [k,e] using hp
  filter_upwards [hr.eventually (ray_lift h M 1),hi.eventually (ray_lift h M Complex.I),
    hadd] with t ⟨g,hg⟩ ⟨k,hk⟩ ht
  refine ⟨g*k,fun y => ?_⟩
  change g.val.e (k.val.e y) = _
  rw [hk,hg,ht y (mem_univ _)]

/-- The polarized time maps satisfy the local one-parameter group law.
Equality with the complex motion holds on the entire fiber throughout
a single neighborhood of time zero. -/
theorem polarized_local_action (h : LinearLift L W b) (M : Motion W) :
    ∃ G : ℂ → polarizedGroup L, G 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), ∀ y, (G t).val.e y = M.F (t,y)) ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),(0:ℂ)), G (p.1 + p.2) = G p.1 * G p.2 := by
  have h' := complex_time_lift h M
  let T := {t : ℂ | ∃ g : polarizedGroup L, ∀ y, g.val.e y = M.F (t,y)}
  have sel (t : ℂ) : ∃ g : polarizedGroup L, t ∈ T → ∀ y, g.val.e y = M.F (t,y) := by
    by_cases ht : t ∈ T
    · obtain ⟨g,hg⟩ := ht
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun h => (ht h).elim⟩
  choose G hG using sel
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ y, (G t).val.e y = M.F (t,y) :=
    h'.mono fun t ht => hG t ht
  have hz : G 0 = 1 :=
    Subtype.ext (bihol_ext fun y => (he.self_of_nhds y).trans (M.initial y))
  refine ⟨G,hz,he,?_⟩
  have law : ∀ᶠ p in 𝓝 ((0:ℂ),(0:ℂ)), ∀ y ∈ (univ : Set Y),
      M.F (p.1,M.F (p.2,y)) = M.F (p.1 + p.2,y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have lim : Tendsto (fun q : (ℂ × ℂ) × Y => (q.1.1,q.1.2,q.2))
        (𝓝 ((0,0),y)) (𝓝 (0,0,y)) :=
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).tendsto _
    exact lim.eventually (M.addition preferredAtlas y)
  have lim : Tendsto (fun p : ℂ × ℂ => p.1 + p.2) (𝓝 (0,0)) (𝓝 0) := by
    have hsum : Continuous (fun p : ℂ × ℂ => p.1 + p.2) := by fun_prop
    simpa only [zero_add] using hsum.tendsto (0,0)
  filter_upwards [continuousAt_fst.tendsto.eventually he,continuousAt_snd.tendsto.eventually he,
    lim.eventually he,law] with p hr hi hs hp
  apply Subtype.ext
  apply bihol_ext
  intro y
  change (G (p.1 + p.2)).val.e y = (G p.1).val.e ((G p.2).val.e y)
  rw [hs,hr,hi,hp y (mem_univ _)]

section RegularFlow
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [CompactSpace Y] [T2Space Y] in
private theorem regular_congr {F G : V × Y → Y} (h : Regular E F)
    (e : ∀ᶠ t in 𝓝 (0 : V), ∀ y, G (t,y) = F (t,y)) :
    Regular E G ∧ ∀ y, coordinates G y =ᶠ[𝓝 (0,origin E y)] coordinates F y := by
  have hr (y : Y) : coordinates G y =ᶠ[𝓝 (0,origin E y)] coordinates F y := by
    filter_upwards [continuousAt_fst.tendsto.eventually e] with p hp
    exact congrArg (chartAt E y) (hp _)
  refine ⟨⟨fun x => (e.self_of_nhds x).trans (h.1 x),fun x => ?_⟩,hr⟩
  filter_upwards [h.2 x,(hr x).eventuallyEq_nhds,
    continuousAt_fst.tendsto.eventually e] with p hp he he'
  refine ⟨?_,hp.2.congr_of_eventuallyEq he⟩
  rw [he']
  exact hp.1

/-- Integrating a liftable generator gives a holomorphic complex-time
motion in the polarized group, with a holomorphic inverse family. -/
theorem polarizedComplexFlow (h : LinearLift L W b) :
    ∃ G : ℂ → polarizedGroup L, G 0 = 1 ∧
      Regular E (fun p : ℂ × Y => (G p.1).val.e p.2) ∧
      Regular E (fun p : ℂ × Y => (G p.1).val.e.symm p.2) ∧
      ∀ y u v, fderiv ℂ (coordinates (fun p : ℂ × Y => (G p.1).val.e p.2) y)
        (0,origin E y) (u,v) = u • W.val y + v := by
  obtain ⟨M⟩ := glue preferredAtlas W
  obtain ⟨G,hz,he,_⟩ := polarized_local_action h M
  have hb : ∀ᶠ t in 𝓝 (0:ℂ), ∀ y, (G t).val.e.symm y = M.F (-t,y) := by
    filter_upwards [M.inverse preferredAtlas,he] with t ht ho y
    apply (G t).val.e.injective
    rw [Homeomorph.apply_symm_apply,ho,(ht y).2]
  have d := regular_congr (G := fun p : ℂ × Y => (G p.1).val.e p.2) M.regular he
  have b' : Regular E (fun p : ℂ × Y => M.F (-p.1,p.2)) :=
    (compose (-(ContinuousLinearMap.id ℂ ℂ)) regular_id M.regular).1
  refine ⟨G,hz,d.1,(regular_congr (G := fun p : ℂ × Y => (G p.1).val.e.symm p.2)
    b' hb).1,fun y u v => ?_⟩
  rw [(d.2 y).fderiv_eq,M.derivative]

end RegularFlow

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
