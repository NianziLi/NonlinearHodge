import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseReductivity
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKLocalTransport

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

local notation "I₀" => Icc (0:ℝ) 1

private theorem constant_translation_curve {f : ℝ → T} (e : T → OpenPartialHomeomorph T V)
    (mem : ∀ x, x ∈ (e x).source) (h : ContinuousOn f I₀)
    (hd : ∀ t ∈ I₀, ∀ w : T, f t ∈ (e w).source →
      HasDerivWithinAt (fun r => e w (f r)) 0 I₀ t) (s : ℝ) (hs : s ∈ I₀) : f s = f 0 := by
  let g := fun x : I₀ => f x.val
  have hl : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro a
    let c := e (g a)
    have hm : f a.val ∈ c.source := mem _
    have hu := (h a.val a.property) (c.open_source.mem_nhds hm)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hu
    let W := Metric.ball a.val r ∩ I₀
    have ha : a.val ∈ W := ⟨Metric.mem_ball_self hr,a.property⟩
    have hw : Convex ℝ W := (convex_ball _ _).inter (convex_Icc _ _)
    have hd' (x) (hx : x ∈ W) : HasDerivWithinAt (fun t => c (f t)) 0 W x :=
      (hd x hx.2 _ (hsub hx)).mono inter_subset_right
    filter_upwards [(continuous_subtype_val.tendsto a).eventually
      (Metric.ball_mem_nhds a.val hr)] with b hb
    have hb' : b.val ∈ W := ⟨hb,b.property⟩
    apply c.injOn (hsub hb') hm
    have he := hw.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : V))
      (C := 0) hd' (fun _ _ => by simp) ha hb'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using he))
  exact hl.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨0,left_mem_Icc.mpr zero_le_one⟩

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Time-dependent velocities may also be used to detect the connected
Albanese kernel, with all differentiability taken up to the two endpoints. -/
theorem AlbaneseMap.isotopy (a : AlbaneseMap n Y V T)
    {W : E → ℝ → Patch n Y → Coord n → Coord n} {F : E → ℝ → Bihol n Y}
    (h : SmoothIsotopy U W F) {b : E} (hb : b ∈ U)
    (hv : ∀ t ∈ I₀, KillsOneForms (W b t)) (s : ℝ) (hs : s ∈ I₀) :
    a.InKernel (F b s) := by
  let q := fun t : I₀ => underlyingMap (F b t.val)
  have hq : Continuous q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h.continuous.comp_continuous (f := fun p : I₀ × Y => ((b,p.1.val),p.2))
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨⟨hb,p.1.property⟩,mem_univ _⟩)
  refine ⟨range q,isPreconnected_range hq,?_,
    ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,ContinuousMap.ext (h.zero b hb)⟩,
    ⟨⟨s,hs⟩,rfl⟩⟩
  rintro _ ⟨u,rfl⟩
  refine ⟨⟨F b u.val,rfl⟩,?_⟩
  intro y
  let f := fun t : ℝ => a.val ((F b t).e y)
  have hf : ContinuousOn f I₀ := a.continuous.comp_continuousOn (h.curve hb y)
  refine (constant_translation_curve a.coord a.mem hf ?_ u.val u.property).trans
    (congrArg a.val (h.zero b hb y))
  intro t ht w hw
  obtain ⟨c,hc⟩ := patchCover (n := n) ((F b t).e y)
  have hc' : (F b t).e y ∈ chartSet c := hc
  let x := reader c ((F b t).e y)
  have hx : x ∈ c.dom := (readSpec c hc').1
  have he : c.param x = (F b t).e y := (readSpec c hc').2.1
  have hz := (a.d_iff _).mpr (hv t ht) c x hx
  have hd := (a.deriv w c x hx (by rw [he]; exact hw)).restrictScalars ℝ
  have p := hd.comp_hasDerivWithinAt t (h.velocity b hb t ht c y hc')
  change HasDerivWithinAt _ (a.d c x (W b t c x)) _ _ at p
  rw [hz] at p
  apply p.congr_of_eventuallyEq
  · filter_upwards [(h.curve hb y t ht) (c.openImage.mem_nhds hc')] with r hr
    exact congrArg (fun z => a.coord w (a.val z)) (readSpec c hr).2.1.symm
  · exact congrArg (fun z => a.coord w (a.val z)) he.symm

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
