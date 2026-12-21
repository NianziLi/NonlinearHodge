import NonlinearBKNMorphism.Geometry.Coupling.BundleRelative

/-!
# Change of fiber parameters

Two parametrizations of a compact fiber differ by a smooth change of variables.
Pulling the two-form back to a common coordinate chart identifies their
symplectic density functions and hence their volume measures.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.SymplecticSlice

open Bochner MetricTensor DensityChart Filter Set MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
open private restrict_volume_chart localJac chart_image_measurable from NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

variable {A V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) ∞ Y]

local notation "IY" => 𝓘(ℝ,V)
local notation "IX" => 𝓘(ℝ,A)

omit [IsManifold 𝓘(ℝ,V) ∞ Y] in
private theorem smooth_of_projection {y : Y} {q : Y → V} (hq : ContinuousAt q y)
    {p : V → A} (hp : ContDiffAt ℝ ∞ p (q y)) (hi : Function.Injective (fderiv ℝ p (q y)))
    (hc : ContMDiffAt IY IX ∞ (p ∘ q) y) : ContMDiffAt IY IY ∞ q y := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨L,hL⟩ := (fderiv ℝ p (q y)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let T := L.toContinuousLinearMap
  let r := T ∘ p
  have he : T.comp (fderiv ℝ p (q y)) = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
  have hd : HasFDerivAt r (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap (q y) := by
    rw [← he]
    exact T.hasFDerivAt.comp _ (hp.differentiableAt (by simp)).hasFDerivAt
  have hr : ContDiffAt ℝ ∞ r (q y) := T.contDiff.contDiffAt.comp _ hp
  let R := hr.toOpenPartialHomeomorph r hd (by simp)
  have hs : q y ∈ R.source := hr.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hm : ContMDiffAt IY IY ∞ (r ∘ q) y := T.contMDiff.contMDiffAt.comp _ hc
  have hb : ContMDiffAt IY IY ∞ R.symm ((r ∘ q) y) :=
    contMDiffAt_iff_contDiffAt.mpr (hr.to_localInverse hd (by simp))
  apply (hb.comp y hm).congr_of_eventuallyEq
  filter_upwards [hq.preimage_mem_nhds (R.open_source.mem_nhds hs)] with z hz
  exact (R.left_inv hz).symm

variable {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}
    (F G : SymplecticSlice V Y f s W) [T2Space X] [CompactSpace Y]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ V] in
private def fiberHomeo : Y ≃ₜ {x // f x = s} :=
  Continuous.homeoOfEquivCompactToT2 (f := F.e) (F.smooth.continuous.subtype_mk _)

/-- The change of parameters identifies points having the same image in the fiber. -/
def change : Y ≃ₜ Y := F.fiberHomeo.trans G.fiberHomeo.symm

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ V] in
theorem incl_change (y : Y) : G.incl (F.change G y) = F.incl y :=
  congrArg Subtype.val (G.e.apply_symm_apply (F.e y))

variable [IsManifold 𝓘(ℝ,A) ∞ X]

omit [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,A) ∞ X] [FiniteDimensional ℝ A] [FiniteDimensional ℝ V] in
private theorem inj_coords (a : OpenPartialHomeomorph X A) (c : OpenPartialHomeomorph Y V)
    (ha : ContMDiffOn IX IX ∞ a a.source) (hai : ContMDiffOn IX IX ∞ a.symm a.target)
    (hc : ContMDiffOn IY IY ∞ c c.source) (hci : ContMDiffOn IY IY ∞ c.symm c.target)
    (u : Y) (hu : u ∈ c.source) (hx : G.incl u ∈ a.source) :
    Function.Injective (fderiv ℝ ((a ∘ G.incl) ∘ c.symm) (c u)) := by
  have h₁ := ha.contMDiffAt (a.open_source.mem_nhds hx)
  have h₂ : ContMDiffAt IY IX ∞ G.incl u := G.smooth _
  have h₃ := hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hu))
  have hd := mfderiv_comp (c u)
    (show MDifferentiableAt IY IX (a ∘ G.incl) (c.symm (c u)) by
      rw [c.left_inv hu]
      exact (h₁.comp u h₂).mdifferentiableAt (by simp))
    (h₃.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, c.left_inv hu, mfderiv_comp u (h₁.mdifferentiableAt (by simp))
    (h₂.mdifferentiableAt (by simp))] at hd
  have hi : Function.Injective (D A A a (G.incl u)) :=
    Function.LeftInverse.injective (chartInverse_forward a ha hai _ hx)
  have hj : Function.Injective (chartInverse c u) :=
    Function.LeftInverse.injective (forward_chartInverse c hc hci u hu)
  intro v w hv
  apply hi.comp ((G.immersion u).comp hj)
  exact (DFunLike.congr_fun hd v).symm.trans (hv.trans (DFunLike.congr_fun hd w))

theorem change_smooth : ContMDiff IY IY ∞ (F.change G) := by
  intro y
  let u := F.change G y
  let c := chartAt V u
  let a := chartAt A (G.incl u)
  let p := (a ∘ G.incl) ∘ c.symm
  let q := c ∘ F.change G
  have hu : u ∈ c.source := mem_chart_source _ _
  have hx : G.incl u ∈ a.source := mem_chart_source _ _
  have h₁ : ContMDiffOn IX IX ∞ a a.source := contMDiffOn_chart
  have h₂ : ContMDiffOn IY IY ∞ c.symm c.target := contMDiffOn_chart_symm
  have ha := h₁.contMDiffAt (a.open_source.mem_nhds hx)
  have hi := h₂.contMDiffAt (c.open_target.mem_nhds (c.map_source hu))
  have hp : ContDiffAt ℝ ∞ p (q y) := by
    have h : ContMDiffAt IY IX ∞ (a ∘ G.incl) (c.symm (c u)) := by
      rw [c.left_inv hu]
      exact ha.comp u (G.smooth u)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp _ hi)
  have hq : ContinuousAt q y := (c.continuousAt hu).comp (f := F.change G) (F.change G).continuous.continuousAt
  have hn : ∀ᶠ z in 𝓝 y, F.change G z ∈ c.source :=
    (F.change G).continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hu)
  have hpq : ContMDiffAt IY IX ∞ (p ∘ q) y := by
    have h : ContMDiffAt IX IX ∞ a (F.incl y) := by rw [← F.incl_change G y]; exact ha
    apply (h.comp y (F.smooth y)).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    change a (G.incl (c.symm (c (F.change G z)))) = a (F.incl z)
    rw [c.left_inv hz, F.incl_change]
  have hd := smooth_of_projection hq hp
    (G.inj_coords a c h₁ contMDiffOn_chart_symm contMDiffOn_chart h₂ u hu hx) hpq
  apply (hi.comp y hd).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  exact (c.left_inv hz).symm

local notation "bV" => Module.finBasis ℝ V
local notation "mV" => Module.finrank ℝ V / 2

omit [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,A) ∞ X] [FiniteDimensional ℝ A] in
private theorem skew_eval (c : OpenPartialHomeomorph Y V)
    (hi : ContMDiffOn IY IY ∞ c.symm c.target) (y : Y) (hy : y ∈ c.source)
    (i j : Fin (Module.finrank ℝ V)) :
    F.skew c y i j =
      val W ((F.incl ∘ c.symm) (c y)) ![D V A (F.incl ∘ c.symm) (c y) (bV i),
        D V A (F.incl ∘ c.symm) (c y) (bV j)] := by
  have hd := mfderiv_comp (c y)
    (show MDifferentiableAt IY IX F.incl (c.symm (c y)) from
      (F.smooth _).mdifferentiableAt (by simp))
    ((hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp))
  have he (v : V) : D V A (F.incl ∘ c.symm) (c y) v =
      D V A F.incl y (chartInverse c y v) := by
    rw [c.left_inv hy] at hd
    exact DFunLike.congr_fun hd v
  rw [he, he, Function.comp_apply, c.left_inv hy]
  exact val_pull F.incl W y (chartInverse c y (bV i)) (chartInverse c y (bV j))

omit [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,A) ∞ X] [FiniteDimensional ℝ A] in
theorem chartDensity_eq (c d : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn IY IY ∞ c c.source) (hci : ContMDiffOn IY IY ∞ c.symm c.target)
    (hd : ContMDiffOn IY IY ∞ d d.source) (hdi : ContMDiffOn IY IY ∞ d.symm d.target)
    (he : F.incl ∘ c.symm = G.incl ∘ d.symm)
    (z : V) (hz : z ∈ c.target) (hz' : z ∈ d.target) :
    F.metric.chartDensity bV mV c (c.symm z) = G.metric.chartDensity bV mV d (d.symm z) := by
  have h : F.skew c (c.symm z) = G.skew d (d.symm z) := by
    ext i j
    rw [F.skew_eval c hci _ (c.map_target hz), G.skew_eval d hdi _ (d.map_target hz'),
      c.right_inv hz, d.right_inv hz', he]
  rw [(F.skew_density c hc hci _ (c.map_target hz)).2,
    (G.skew_density d hd hdi _ (d.map_target hz')).2, h]

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

omit [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,A) ∞ X] [FiniteDimensional ℝ A] in
theorem measure_in_chart (c : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn IY IY ∞ c c.source) (hi : ContMDiffOn IY IY ∞ c.symm c.target)
    {E : Set Y} (hE : MeasurableSet E) (hs : E ⊆ c.source) :
    F.measure E = ∫⁻ z in c '' E,
      ENNReal.ofReal (F.metric.chartDensity bV mV c (c.symm z)) ∂(bV).addHaar := by
  have he := restrict_volume_chart F.metric bV mV c hc hi
  have h := congrArg (fun μ : Measure Y => μ E) he
  rw [Measure.restrict_apply hE, inter_eq_self_of_subset_left hs,
    Gluing.patch_image _ _ _ _ hE hs] at h
  simpa only [measure, Gluing.weight, localJac, inv_inv] using h

/-- Changing the parametrization of a compact fiber preserves its symplectic measure. -/
theorem map_change : Measure.map (F.change G) F.measure = G.measure := by
  let e := F.change G
  have h₁ : ContMDiff IY IY ∞ e := F.change_smooth G
  have h₂ : ContMDiff IY IY ∞ e.symm := G.change_smooth F
  apply (G.metric.existsUnique_volume bV mV).unique _ (G.metric.volume_spec _ _)
  intro p E hE hs
  let c := chartAt V p
  let d := e.transOpenPartialHomeomorph c
  have hc : ContMDiffOn IY IY ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn IY IY ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn IY IY ∞ d d.source := hc.comp h₁.contMDiffOn (fun _ hx => hx)
  have hdi : ContMDiffOn IY IY ∞ d.symm d.target := h₂.comp_contMDiffOn hci
  have he : F.incl ∘ d.symm = G.incl ∘ c.symm :=
    funext fun z => G.incl_change F (c.symm z)
  have hp : e ⁻¹' E ⊆ d.source := fun _ hx => hs hx
  have him : d '' (e ⁻¹' E) = c '' E := by
    change (c ∘ e) '' (e ⁻¹' E) = _
    rw [image_comp, image_preimage_eq E e.surjective]
  change (Measure.map e F.measure) E = _
  rw [Measure.map_apply e.continuous.measurable hE,
    F.measure_in_chart d hd hdi (hE.preimage e.continuous.measurable) hp,
    him, ← G.metric.volume_spec bV mV p E hE hs]
  change _ = G.measure E
  rw [G.measure_in_chart c hc hci hE hs]
  refine setLIntegral_congr_fun (chart_image_measurable p hE hs) ?_
  rintro _ ⟨y,hy,rfl⟩
  have hz := c.map_source (hs hy)
  exact congrArg ENNReal.ofReal (F.chartDensity_eq G d c hd hdi hc hci he _ hz hz)

/-- Total mass is independent of the chosen compatible metric and parametrization. -/
theorem volume_eq : F.volume = G.volume := by
  unfold volume Measure.real
  rw [← F.map_change G, Measure.map_apply (F.change G).continuous.measurable MeasurableSet.univ,
    preimage_univ]

/-- On the ambient space both parametrizations define the same fiber measure. -/
theorem map_incl_eq [MeasurableSpace X] [BorelSpace X] :
    Measure.map F.incl F.measure = Measure.map G.incl G.measure := by
  have h : Continuous G.incl := G.smooth.continuous
  rw [← F.map_change G, Measure.map_map h.measurable (F.change G).continuous.measurable,
    show G.incl ∘ F.change G = F.incl from funext (F.incl_change G)]

end NonlinearBKNMorphism.Coupling.Global.SymplecticSlice
