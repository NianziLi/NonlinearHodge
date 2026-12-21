import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

/- Associated relatively Kähler bundles, Example 4.28, line 1807.
   This is the normalization step in the Hamiltonian assertion. Exact
   one-forms are the range of the actual real coordinate differential.
   Subtraction of the mean is performed on each connected component.
   The argument applies to every Kähler form and its full holomorphic
   stabilizer, hence to the cscK representative of c₁(H_Y) and all
   stabilizing automorphisms lifting to H_Y. -/

private lemma component_eq {X : Type*} [TopologicalSpace X] {x y : X}
    (hy : y ∈ connectedComponent x) : connectedComponent y = connectedComponent x := by
  have h : connectedComponent x ⊆ connectedComponent y :=
    isPreconnected_connectedComponent.subset_connectedComponent hy
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponent.subset_connectedComponent (h mem_connectedComponent)) h

private lemma component_nhds (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (x : Y) : connectedComponent x ∈ 𝓝 x := by
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  have hc : ContinuousOn c.param (Metric.ball z r) :=
    fun w hw => (c.hol w (hs hw)).continuousAt.continuousWithinAt
  have hi : IsPreconnected (c.param '' Metric.ball z r) :=
    (convex_ball z r).isPreconnected.image c.param hc
  exact mem_of_superset (param_nhds c hz (Metric.ball_mem_nhds z hr))
    (hi.subset_connectedComponent ⟨z,Metric.mem_ball_self hr,rfl⟩)

variable (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

/-- Real smooth functions in the holomorphic parametrizations. -/
def smoothFunctions : Submodule ℝ (Y → ℝ) where
  carrier := {u | SmoothPotential (n := n) u}
  zero_mem' := by
    change SmoothPotential (n := n) (fun _ : Y => (0 : ℝ))
    exact ⟨continuous_const, fun _ => contDiffOn_const⟩
  add_mem' := by
    intro u v hu hv
    change SmoothPotential (n := n) u at hu
    change SmoothPotential (n := n) v at hv
    change SmoothPotential (n := n) (fun x => u x + v x)
    exact ⟨hu.1.add hv.1, fun c => (hu.2 c).add (hv.2 c)⟩
  smul_mem' := by
    intro a u hu
    change SmoothPotential (n := n) u at hu
    change SmoothPotential (n := n) (fun x => a * u x)
    exact ⟨continuous_const.mul hu.1, fun c => contDiffOn_const.mul (hu.2 c)⟩

abbrev Covectors := ∀ c : Patch n Y, c.dom → Coord n →L[ℝ] ℝ

variable {n Y}

private lemma regular (u : smoothFunctions n Y) :
    SmoothPotential (n := n) u.val := u.property

private lemma chart_diff (u : smoothFunctions n Y) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) : DifferentiableAt ℝ (u.val ∘ c.param) z :=
  (((regular u).2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)

/-- The real exterior derivative on functions, evaluated only where the
    parametrization is a chart. -/
def realDifferential : smoothFunctions n Y →ₗ[ℝ] Covectors n Y where
  toFun u c z := fderiv ℝ (u.val ∘ c.param) z.val
  map_add' u v := by
    funext c z
    exact ((chart_diff u c z.property).hasFDerivAt.add
      (chart_diff v c z.property).hasFDerivAt).fderiv
  map_smul' a u := by
    funext c z
    exact ((chart_diff u c z.property).hasFDerivAt.const_smul a).fderiv

variable (n Y)

abbrev ExactOneForm := ↥(LinearMap.range (realDifferential (n := n) (Y := Y)))

variable {n Y}

/-- Pullback of a smooth function by a biholomorphism. -/
def pullFunction [BorelSpace Y] (k : Bihol n Y) (u : smoothFunctions n Y) :
    smoothFunctions n Y :=
  ⟨u.val ∘ k.e,(regular u).1.comp k.e.continuous,
    fun c => (regular u).2 (move k c)⟩

/-- The coordinates of k*β in c are the coordinates of β in k ∘ c.
    This also proves that pullback preserves exactness. -/
def pullExact [BorelSpace Y] (k : Bihol n Y) (β : ExactOneForm n Y) :
    ExactOneForm n Y :=
  ⟨fun c z => β.val (move k c) z, by
    obtain ⟨b,u,rfl⟩ := β
    exact ⟨pullFunction k u,rfl⟩⟩

def NormalPrimitive (μ : Measure Y) (β : ExactOneForm n Y)
    (u : smoothFunctions n Y) : Prop :=
  realDifferential u = β.val ∧
    ∀ x : Y, (∫ y in connectedComponent x, u.val y ∂μ) = 0

private def componentMean (μ : Measure Y) (u : smoothFunctions n Y) (x : Y) : ℝ :=
  (∫ y in connectedComponent x, u.val y ∂μ) / (μ (connectedComponent x)).toReal

private lemma mean_eq (μ : Measure Y) (u : smoothFunctions n Y) {x y : Y}
    (hy : y ∈ connectedComponent x) : componentMean μ u y = componentMean μ u x := by
  unfold componentMean
  rw [component_eq hy]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

private lemma mean_near (μ : Measure Y) (u : smoothFunctions n Y)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    componentMean μ u ∘ c.param =ᶠ[𝓝 z] fun _ => componentMean μ u (c.param z) := by
  have h : ∀ᶠ w in 𝓝 z, c.param w ∈ connectedComponent (c.param z) :=
    (c.hol z hz).continuousAt (component_nhds n (c.param z))
  exact h.mono fun _ hw => mean_eq μ u hw

private def smoothMean (μ : Measure Y) (u : smoothFunctions n Y) :
    smoothFunctions n Y := by
  refine ⟨componentMean μ u, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    intro x S hS
    have hx : componentMean μ u x ∈ S := mem_of_mem_nhds hS
    change componentMean μ u ⁻¹' S ∈ 𝓝 x
    refine mem_of_superset (component_nhds n x) ?_
    intro y hy
    change componentMean μ u y ∈ S
    rw [mean_eq μ u hy]
    exact hx
  · intro c z hz
    have hc : ContDiffAt ℝ ∞ (fun _ : Coord n => componentMean μ u (c.param z)) z :=
      contDiffAt_const
    exact (hc.congr_of_eventuallyEq (mean_near μ u c hz)).contDiffWithinAt

private lemma mean_derivative (μ : Measure Y) (u : smoothFunctions n Y) :
    realDifferential (smoothMean μ u) = 0 := by
  funext c z
  change fderiv ℝ (componentMean μ u ∘ c.param) z.val = 0
  rw [(mean_near μ u c z.property).fderiv_eq]
  simp

/-- The mean value inequality on a coordinate ball gives local constancy
    for a smooth function with zero differential. -/
private lemma kernel_near (u : smoothFunctions n Y) (hu : realDifferential u = 0)
    (x : Y) : ∀ᶠ y in 𝓝 x, u.val y = u.val x := by
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  have hf (p : Coord n) (hp : p ∈ Metric.ball z r) :
      HasFDerivWithinAt (u.val ∘ c.param) (0 : Coord n →L[ℝ] ℝ)
        (Metric.ball z r) p := by
    have he : fderiv ℝ (u.val ∘ c.param) p = 0 :=
      congrFun (congrFun hu c) ⟨p,hs hp⟩
    rw [← he]
    exact (chart_diff u c (hs hp)).hasFDerivAt.hasFDerivWithinAt
  refine mem_of_superset (param_nhds c hz (Metric.ball_mem_nhds z hr)) ?_
  rintro _ ⟨w,hw,rfl⟩
  have hb : ∀ _p ∈ Metric.ball z r, ‖(0 : Coord n →L[ℝ] ℝ)‖ ≤ (0 : ℝ) :=
    fun _ _ => le_of_eq norm_zero
  have hn := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hb (Metric.mem_ball_self hr) hw
  rw [zero_mul] at hn
  change (u.val ∘ c.param) w = (u.val ∘ c.param) z
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

private lemma kernel_constant (u : smoothFunctions n Y) (hu : realDifferential u = 0)
    (x : Y) : ∀ y ∈ connectedComponent x, u.val y = u.val x := by
  let S := {y : Y | u.val y = u.val x}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    exact (kernel_near u hu z).mono fun _ hw => hw.trans hz
  have hc : IsOpen Sᶜ :=
    (isClosed_eq (regular u).1
      (show Continuous (fun _ : Y => u.val x) from continuous_const)).isOpen_compl
  have hs : connectedComponent x ⊆ S ∪ Sᶜ := fun y _ => Classical.em (y ∈ S)
  have hp : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  intro y hy
  by_contra hn
  obtain ⟨z,_,hz,hzc⟩ := hp S Sᶜ ho hc hs
    ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,hn⟩
  exact hzc hz

private lemma mass_ne {μ : Measure Y} [IsFiniteMeasure μ]
    (hp : ∀ x : Y, 0 < μ (connectedComponent x)) (x : Y) :
    (μ (connectedComponent x)).toReal ≠ 0 :=
  (ENNReal.toReal_pos (hp x).ne' (measure_ne_top μ _)).ne'

private lemma constant_integral (μ : Measure Y) (f : Y → ℝ) (x : Y)
    (h : ∀ y ∈ connectedComponent x, f y = f x) :
    (∫ y in connectedComponent x, f y ∂μ) = (μ (connectedComponent x)).toReal * f x := by
  calc
    _ = ∫ _y in connectedComponent x, f x ∂μ :=
      setIntegral_congr_fun isClosed_connectedComponent.measurableSet (fun y hy => h y hy)
    _ = _ := by rw [setIntegral_const] <;> rfl

variable [CompactSpace Y] [T2Space Y]

private lemma component_integrable (μ : Measure Y) [IsFiniteMeasure μ]
    (u : smoothFunctions n Y) (x : Y) :
    IntegrableOn u.val (connectedComponent x) μ :=
  (regular u).1.continuousOn.integrableOn_compact isClosed_connectedComponent.isCompact

private lemma normal_exists (μ : Measure Y) [IsFiniteMeasure μ]
    (hp : ∀ x : Y, 0 < μ (connectedComponent x)) (β : ExactOneForm n Y) :
    ∃ u : smoothFunctions n Y, NormalPrimitive μ β u := by
  obtain ⟨u,hu⟩ := β.property
  refine ⟨u - smoothMean μ u, ?_, ?_⟩
  · rw [map_sub, mean_derivative, sub_zero, hu]
  · intro x
    change (∫ y in connectedComponent x, (u.val y - (smoothMean μ u).val y) ∂μ) = 0
    rw [integral_sub (component_integrable μ u x)
      (component_integrable μ (smoothMean μ u) x)]
    rw [constant_integral μ (smoothMean μ u).val x (fun _ hy => mean_eq μ u hy)]
    apply sub_eq_zero.mpr
    rw [mul_comm]
    exact (div_mul_cancel₀ (∫ y in connectedComponent x, u.val y ∂μ) (mass_ne hp x)).symm

private lemma normal_unique (μ : Measure Y) [IsFiniteMeasure μ]
    (hp : ∀ x : Y, 0 < μ (connectedComponent x)) {β : ExactOneForm n Y}
    {u v : smoothFunctions n Y} (hu : NormalPrimitive μ β u)
    (hv : NormalPrimitive μ β v) : u = v := by
  have hd : realDifferential (u - v) = 0 := by
    rw [map_sub, hu.1, hv.1, sub_self]
  apply Subtype.ext
  funext x
  have hz : (∫ y in connectedComponent x, (u - v).val y ∂μ) = 0 := by
    change (∫ y in connectedComponent x, (u.val y - v.val y) ∂μ) = 0
    rw [integral_sub (component_integrable μ u x) (component_integrable μ v x),
      hu.2 x, hv.2 x, sub_self]
  rw [constant_integral μ (u - v).val x (kernel_constant (u - v) hd x)] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mass_ne hp x))

/-- Pointwise uniqueness removes the choice of primitive and proves both
    linearity laws for the resulting operator on exact one-forms. -/
private lemma normal_operator (μ : Measure Y) [IsFiniteMeasure μ]
    (hp : ∀ x : Y, 0 < μ (connectedComponent x)) :
    ∃! N : ExactOneForm n Y →ₗ[ℝ] smoothFunctions n Y,
      ∀ β, NormalPrimitive μ β (N β) := by
  let f (β : ExactOneForm n Y) := Classical.choose (normal_exists μ hp β)
  have hf (β : ExactOneForm n Y) : NormalPrimitive μ β (f β) :=
    Classical.choose_spec (normal_exists μ hp β)
  let N : ExactOneForm n Y →ₗ[ℝ] smoothFunctions n Y :=
    { toFun := f
      map_add' := by
        intro a b
        apply normal_unique μ hp (hf (a + b))
        constructor
        · change realDifferential (f a + f b) = a.val + b.val
          rw [map_add, (hf a).1, (hf b).1]
        · intro x
          change (∫ y in connectedComponent x, ((f a).val y + (f b).val y) ∂μ) = 0
          rw [integral_add (component_integrable μ (f a) x)
            (component_integrable μ (f b) x), (hf a).2 x, (hf b).2 x, add_zero]
      map_smul' := by
        intro a b
        change f (a • b) = a • f b
        apply normal_unique μ hp (hf (a • b))
        constructor
        · change realDifferential (a • f b) = a • b.val
          rw [map_smul, (hf b).1]
        · intro x
          change (∫ y in connectedComponent x, a * (f b).val y ∂μ) = 0
          rw [integral_const_mul, (hf b).2 x, mul_zero] }
  refine ⟨N,hf,?_⟩
  intro M hM
  apply LinearMap.ext
  intro β
  exact normal_unique μ hp (hM β) (hf β)

private lemma send_component (e : Y ≃ₜ Y) {x y : Y}
    (hy : y ∈ connectedComponent x) : e y ∈ connectedComponent (e x) := by
  have h : IsPreconnected (e '' connectedComponent x) :=
    isPreconnected_connectedComponent.image e e.continuous.continuousOn
  exact h.subset_connectedComponent ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,rfl⟩

/-- Change variables on the component of x by inserting its indicator.
    Its image is the component of k(x), which may be a different one. -/
private lemma pull_zero_integral (k : Bihol n Y) {μ : Measure Y}
    (hm : Measure.map k.e μ = μ) (u : Y → ℝ)
    (hu : ∀ x, (∫ y in connectedComponent x, u y ∂μ) = 0) (x : Y) :
    (∫ y in connectedComponent x, u (k.e y) ∂μ) = 0 := by
  classical
  let e : Y ≃ᵐ Y :=
    { toEquiv := k.e.toEquiv
      measurable_toFun := k.e.continuous.measurable
      measurable_invFun := k.e.symm.continuous.measurable }
  have he : Measure.map e μ = μ := hm
  have hmem (y : Y) : k.e y ∈ connectedComponent (k.e x) ↔ y ∈ connectedComponent x := by
    constructor
    · intro hy
      simpa only [Homeomorph.symm_apply_apply] using send_component k.e.symm hy
    · exact send_component k.e
  let F := (connectedComponent (k.e x)).indicator u
  have hind : (connectedComponent x).indicator (fun y => u (k.e y)) =
      fun y => F (e y) := by
    funext y
    change (connectedComponent x).indicator (fun z => u (k.e z)) y =
      (connectedComponent (k.e x)).indicator u (k.e y)
    by_cases hy : y ∈ connectedComponent x
    · simp [hy,(hmem y).mpr hy]
    · simp [hy,mt (hmem y).mp hy]
  calc
    _ = ∫ y, (connectedComponent x).indicator (fun z => u (k.e z)) y ∂μ :=
      (integral_indicator isClosed_connectedComponent.measurableSet).symm
    _ = ∫ y, F (e y) ∂μ := by rw [hind]
    _ = ∫ y, F y ∂(Measure.map e μ) := (integral_map_equiv e F).symm
    _ = ∫ y in connectedComponent (k.e x), u y ∂μ := by
      rw [he]
      exact integral_indicator isClosed_connectedComponent.measurableSet
    _ = 0 := hu _

/-- The unique real-linear componentwise normalized inverse of d on its
    range commutes with every holomorphic stabilizer pullback. The first
    conjunct gives uniqueness using only the differential and integral
    conditions. The second proves naturality for every such operator. -/
theorem normalizedPrimitiveNaturality (om : Forms n Y) (hK : Kahler om) :
    (∃! N : ExactOneForm n Y →ₗ[ℝ] smoothFunctions n Y,
      ∀ β, NormalPrimitive (kahlerVolume om) β (N β)) ∧
    ∀ N : ExactOneForm n Y →ₗ[ℝ] smoothFunctions n Y,
      (∀ β, NormalPrimitive (kahlerVolume om) β (N β)) →
      ∀ k : Bihol n Y, pull k om = om → ∀ β : ExactOneForm n Y,
        N (pullExact k β) = pullFunction k (N β) := by
  letI : IsFiniteMeasure (kahlerVolume om) := volume_finite hK
  have hp (x : Y) : 0 < kahlerVolume om (connectedComponent x) :=
    volume_pos hK isClosed_connectedComponent.measurableSet (component_nhds n x)
  refine ⟨normal_operator (kahlerVolume om) hp,?_⟩
  intro N hN k hk β
  refine normal_unique (kahlerVolume om) hp (hN (pullExact k β)) ⟨?_,?_⟩
  · funext c z
    exact congrFun (congrFun (hN β).1 (move k c)) z
  · exact pull_zero_integral k (mapKahlerVolume k hk) (N β).val (hN β).2

end ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

end
