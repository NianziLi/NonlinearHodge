import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section

open Filter Set TopologicalSpace ChartedSpace IsManifold
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §2, local construction for Lemma 2.4.
A smooth product trivialization supplies the real vertical vectors and
the lifts with zero fiber component. The calculation in preferred
charts also identifies the real derivative of the base component with
the restriction of the holomorphic inverse chart derivative.
-/

universe u v w z

private theorem modelDerivative {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
    {g : E → M} {x : E} (h : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g x) :
    HasFDerivAt (fun t => chartAt F (g x) (g t))
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) g x : E →L[𝕜] F) x := by
  have hd : DifferentiableWithinAt 𝕜 (fun t => chartAt F (g x) (g t))
      (Set.range (id : E → E)) x := by
    have h0 := h.2
    change DifferentiableWithinAt 𝕜 (fun t => chartAt F (g x) (g t))
      ((id : E → E) ⁻¹' ((id : E → E) ⁻¹' (univ : Set E)) ∩ Set.range id) x at h0
    simpa only [preimage_univ, univ_inter] using h0
  rw [Set.range_id, differentiableWithinAt_univ] at hd
  rw [mfderiv, if_pos h]
  change HasFDerivAt _ (fderivWithin 𝕜 (fun t => chartAt F (g x) (g t))
    (Set.range (id : E → E)) x) x
  rw [Set.range_id, fderivWithin_univ]
  exact hd.hasFDerivAt

private theorem derivUnique {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} {p q : E →L[𝕜] F}
    (h : HasFDerivAt f p x) (g : HasFDerivAt f q x) : p = q := h.unique g

section Charts

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def inChartD (c : OpenPartialHomeomorph M E) (x : M) : E →ₗ[𝕜] E :=
  (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) c x).toLinearMap

def outChartD (c : OpenPartialHomeomorph M E) (x : M) : E →ₗ[𝕜] E :=
  (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) c.symm (c x)).toLinearMap

private theorem chartData [FiniteDimensional 𝕜 E] (c : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ c.source)
    (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) c x)
    (hg : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) c.symm (c x)) :
    Function.Bijective (outChartD 𝕜 c x) ∧
      Function.LeftInverse (inChartD 𝕜 c x) (outChartD 𝕜 c x) ∧
      Function.Injective (inChartD 𝕜 c x) := by
  have hf' : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) c (c.symm (c x)) := by
    rw [c.left_inv hx]
    exact hf
  have he : c ∘ c.symm =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with t ht
    exact c.right_inv ht
  have hd : HasFDerivAt (c ∘ c.symm)
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (c ∘ c.symm) (c x) : E →L[𝕜] E) (c x) :=
    modelDerivative (hf'.comp (c x) hg)
  have hid : HasFDerivAt (id : E → E) (ContinuousLinearMap.id 𝕜 E) (c x) :=
    (ContinuousLinearMap.id 𝕜 E).hasFDerivAt
  have eq := derivUnique (𝕜 := 𝕜) (E := E) (F := E) hd (hid.congr_of_eventuallyEq he)
  rw [mfderiv_comp (c x) hf' hg, c.left_inv hx] at eq
  have hl : Function.LeftInverse (inChartD 𝕜 c x) (outChartD 𝕜 c x) := by
    intro t
    exact congrArg (fun a : E →L[𝕜] E => a t) eq
  have hs : Function.Surjective (outChartD 𝕜 c x) := by
    rw [← LinearMap.injective_iff_surjective]
    exact hl.injective
  have hi : Function.Injective (inChartD 𝕜 c x) := by
    rw [LinearMap.injective_iff_surjective]
    exact fun t => ⟨outChartD 𝕜 c x t, hl t⟩
  exact ⟨⟨hl.injective, hs⟩, hl, hi⟩

end Charts

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

private theorem derivativeOverBase {g : B × V → S} {r : B → S} {a : B × V}
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) g a)
    (hr : MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, B) r a.1)
    (he : g =ᶠ[𝓝 a] (fun t : B × V => r t.1)) (w : B × V) :
    mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) g a w =
      mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) r a.1 w.1 := by
  have h0 : g a = r a.1 := he.eq_of_nhds
  have he' : (fun t => chartAt B (g a) (g t)) =ᶠ[𝓝 a]
      (fun t : B × V => chartAt B (r a.1) (r t.1)) := by
    filter_upwards [he] with t ht
    change g t = r t.1 at ht
    rw [h0, ht]
  have hc := ((modelDerivative hr).restrictScalars ℝ).comp a
    (ContinuousLinearMap.fst ℝ B V).hasFDerivAt
  have eq := derivUnique (𝕜 := ℝ) (E := B × V) (F := B)
    (modelDerivative hg) (hc.congr_of_eventuallyEq he')
  exact congrArg (fun a : B × V →L[ℝ] B => a w) eq

theorem chartD_injective (x : X) : Function.Injective (chartD B V x x) := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let c := chartAt (B × V) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hf : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hx
  have hg : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.symm (c x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (c.map_source hx)
  exact (chartData ℝ c hx (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))).2.2

/-- A real product chart obtained by composing a bundle trivialization
with one chart on each factor. -/
structure ProductPatch (P : ComplexFiberBundleOver B V X S Y) where
  s : S
  c : OpenPartialHomeomorph X (B × V)
  forward : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c c.source
  backward : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.symm c.target
  lies : ∀ y ∈ c.source, P.f y ∈ (chartAt B s).source
  over : ∀ y ∈ c.source, (c y).1 = chartAt B s (P.f y)

namespace ProductPatch

theorem existsAt (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    ∃ p : ProductPatch P, x ∈ p.c.source := by
  obtain ⟨U, e, hU, he⟩ := P.locallyTrivial (P.f x)
  have hx : x ∈ e.source := by
    rw [he.source_eq]
    exact hU
  let s := P.f x
  let t := (e x).2
  let c := e.trans ((chartAt B s).prod (chartAt V t))
  have hf : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c c.source :=
    he.forward_smooth s t
  have hg : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.symm c.target := by
    refine (he.inverse_smooth s t).mono ?_
    intro w hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hl (y : X) (hy : y ∈ c.source) : P.f y ∈ (chartAt B s).source := by
    rw [← he.over_base y hy.1]
    exact hy.2.1
  have ho (y : X) (hy : y ∈ c.source) : (c y).1 = chartAt B s (P.f y) := by
    change chartAt B s (e y).1 = chartAt B s (P.f y)
    rw [he.over_base y hy.1]
  refine ⟨⟨s, c, hf, hg, hl, ho⟩, ?_⟩
  change x ∈ c.source
  refine ⟨hx, ?_, mem_chart_source V t⟩
  change (e x).1 ∈ (chartAt B s).source
  rw [he.over_base x hx]
  exact mem_chart_source B (P.f x)

variable {P : ComplexFiberBundleOver B V X S Y} (p : ProductPatch P)

def invD (y : X) : (B × V) →ₗ[ℝ] RealT B V y := outChartD ℝ p.c y

def baseD (y : X) : B →ₗ[ℂ] B := outChartD ℂ (chartAt B p.s) (P.f y)

private theorem forwardAt {y : X} (hy : y ∈ p.c.source) :
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ p.c y :=
  p.forward.contMDiffAt (p.c.open_source.mem_nhds hy)

private theorem inverseAt {y : X} (hy : y ∈ p.c.source) :
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ p.c.symm (p.c y) :=
  p.backward.contMDiffAt (p.c.open_target.mem_nhds (p.c.map_source hy))

theorem invD_bijective {y : X} (hy : y ∈ p.c.source) :
    Function.Bijective (p.invD y) := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  exact (chartData ℝ p.c hy ((p.forwardAt hy).mdifferentiableAt (by simp))
    ((p.inverseAt hy).mdifferentiableAt (by simp))).1

theorem baseInfo {y : X} (hy : y ∈ p.c.source) :
    Function.Bijective (p.baseD y) ∧
      Function.LeftInverse (inChartD ℂ (chartAt B p.s) (P.f y)) (p.baseD y) := by
  let c := chartAt B p.s
  have hx : P.f y ∈ c.source := p.lies y hy
  have hf : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) 1 c (P.f y) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hx
  have hg : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) 1 c.symm (c (P.f y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (c.map_source hx)
  have h := chartData ℂ c hx (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  exact ⟨h.1, h.2.1⟩

/-- Differentiate the projection identity in the product chart. -/
theorem projection {y : X} (hy : y ∈ p.c.source) (w : B × V) :
    bundleD (B := B) (V := V) P.f y (p.invD y w) = p.baseD y w.1 := by
  have hi := (p.inverseAt hy).mdifferentiableAt (by simp)
  have hf := (P.smooth (p.c.symm (p.c y))).mdifferentiableAt (by simp)
  have hb : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) 1 (chartAt B p.s).symm (p.c y).1 := by
    apply contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _)
    rw [p.over y hy]
    exact (chartAt B p.s).map_source (p.lies y hy)
  have he : P.f ∘ p.c.symm =ᶠ[𝓝 (p.c y)]
      (fun w : B × V => (chartAt B p.s).symm w.1) := by
    filter_upwards [p.c.open_target.mem_nhds (p.c.map_source hy)] with w hw
    have h := p.over _ (p.c.map_target hw)
    rw [p.c.right_inv hw] at h
    change P.f (p.c.symm w) = (chartAt B p.s).symm w.1
    rw [h, (chartAt B p.s).left_inv (p.lies _ (p.c.map_target hw))]
  have d := derivativeOverBase (hf.comp (p.c y) hi)
    (hb.mdifferentiableAt (by simp)) he w
  rw [mfderiv_comp (p.c y) hf hi, p.c.left_inv hy, p.over y hy] at d
  exact d

/-- In the preferred tangent chart this is the derivative of a smooth
transition map applied to the fixed coordinate vector w. -/
theorem smoothInvD {y : X} (hy : y ∈ p.c.source) (w : B × V) :
    SmoothTangentAt B V (fun z => p.invD z w) y := by
  let d := chartAt (B × V) y
  have hdy : y ∈ d.source := mem_chart_source _ _
  have hd : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ d (p.c.symm (p.c y)) := by
    rw [p.c.left_inv hy]
    exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hdy
  have hg : ContDiffAt ℝ ∞ (d ∘ p.c.symm) (p.c y) :=
    contMDiffAt_iff_contDiffAt.mp (hd.comp (p.c y) (p.inverseAt hy))
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ (d ∘ p.c.symm)) (p.c y) :=
    hg.fderiv_right (by simp)
  have hw : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (d ∘ p.c.symm) t w) (p.c y) :=
    hdf.clm_apply contDiffAt_const
  have hs := (contMDiffAt_iff_contDiffAt.mpr hw).comp y (p.forwardAt hy)
  unfold SmoothTangentAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [p.c.open_source.mem_nhds hy, d.open_source.mem_nhds hdy] with z hz hdz
  have hd' : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ d (p.c.symm (p.c z)) := by
    rw [p.c.left_inv hz]
    exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hdz
  have h1 := hd'.mdifferentiableAt (by simp)
  have h2 := (p.inverseAt hz).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (d ∘ p.c.symm)
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) (d ∘ p.c.symm) (p.c z) :
        (B × V) →L[ℝ] (B × V)) (p.c z) := modelDerivative (h1.comp (p.c z) h2)
  have eq : fderiv ℝ (d ∘ p.c.symm) (p.c z) =
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) (d ∘ p.c.symm) (p.c z) :
        B × V →L[ℝ] B × V) :=
    derivUnique (𝕜 := ℝ) (E := B × V) (F := B × V)
      (h3.differentiableAt.hasFDerivAt) h3
  rw [mfderiv_comp (p.c z) h1 h2, p.c.left_inv hz] at eq
  exact (congrArg (fun a : B × V →L[ℝ] B × V => a w) eq).symm

/-- Extend a vertical field by zero outside the product patch. -/
def vertLift (y : X) : V →ₗ[ℝ] verticalSpace B V P.f y := by
  classical
  exact if hy : y ∈ p.c.source then
    ((p.invD y).comp (LinearMap.inr ℝ B V)).codRestrict (verticalSpace B V P.f y)
      (by
        intro v
        change bundleD (B := B) (V := V) P.f y (p.invD y (0, v)) = 0
        exact (p.projection hy (0, v)).trans (map_zero (p.baseD y)))
    else 0

theorem vertLift_val {y : X} (hy : y ∈ p.c.source) (v : V) :
    (p.vertLift y v).val = p.invD y (0, v) := by
  unfold vertLift
  rw [dif_pos hy] <;> rfl

theorem smoothVert {y : X} (hy : y ∈ p.c.source) (v : V) :
    SmoothTangentAt B V (fun z => (p.vertLift z v).val) y := by
  have h := p.smoothInvD hy (0, v)
  unfold SmoothTangentAt at h ⊢
  apply h.congr_of_eventuallyEq
  filter_upwards [p.c.open_source.mem_nhds hy] with z hz
  rw [p.vertLift_val hz]

theorem vertLift_bijective {y : X} (hy : y ∈ p.c.source) :
    Function.Bijective (p.vertLift y) := by
  constructor
  · intro v w h
    have he := congrArg (fun a : verticalSpace B V P.f y => a.val) h
    change (p.vertLift y v).val = (p.vertLift y w).val at he
    rw [p.vertLift_val hy v, p.vertLift_val hy w] at he
    exact congrArg Prod.snd ((p.invD_bijective hy).1 he)
  · intro a
    obtain ⟨⟨b, v⟩, h⟩ := (p.invD_bijective hy).2 a.val
    have he := p.projection hy (b, v)
    rw [h] at he
    have hz : bundleD (B := B) (V := V) P.f y a.val = 0 := a.property
    have hb : b = 0 := (p.baseInfo hy).1.1
      (he.symm.trans (hz.trans (map_zero (p.baseD y)).symm))
    subst b
    exact ⟨v, Subtype.ext ((p.vertLift_val hy v).trans h)⟩

def horizontal (y : X) : B →ₗ[ℝ] RealT B V y :=
  (p.invD y).comp (LinearMap.inl ℝ B V)

/-- Applying df determines the horizontal coefficient. Subtracting its
lift leaves precisely a vector in the real vertical kernel. -/
theorem splitting {y : X} (hy : y ∈ p.c.source) :
    Function.Bijective (fun q : verticalSpace B V P.f y × B =>
      q.1.val + p.horizontal y q.2) := by
  let D := bundleD (B := B) (V := V) P.f y
  have hor (b : B) : D (p.horizontal y b) = p.baseD y b := p.projection hy (b, 0)
  have ver (a : verticalSpace B V P.f y) : D a.val = 0 := a.property
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    change a.val + p.horizontal y b = a'.val + p.horizontal y b' at h
    have he := congrArg D h
    simp only [map_add, ver, hor, zero_add] at he
    have hb := (p.baseInfo hy).1.1 he
    subst b'
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro v
    obtain ⟨b, hb⟩ := (p.baseInfo hy).1.2 (D v)
    have hm : v - p.horizontal y b ∈ verticalSpace B V P.f y := by
      change D (v - p.horizontal y b) = 0
      rw [map_sub, hor, hb, sub_self]
    exact ⟨(⟨v - p.horizontal y b, hm⟩, b), sub_add_cancel _ _⟩

end ProductPatch

end ComplexFiberBundle.Geometry.ComplexBundles

end
