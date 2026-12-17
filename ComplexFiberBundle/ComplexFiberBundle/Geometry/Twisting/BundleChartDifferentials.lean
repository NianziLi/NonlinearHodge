import ComplexFiberBundle.Geometry.Twisting.DolbeaultGraphTranslation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Chart calculations for Li–Sheng, Lemma 6.8.
The source definitions chartD in ComplexBundles.ComplexFiberBundle and
bundleD in HolomorphicConnections.InducedPureConnection use mfderiv.
We identify the resulting model derivatives, prove the inverse frame
identities and differentiate the projectability equation. In particular
the bracket with a vertical field already belongs to the vertical kernel. -/

universe u v w z

section ModelCalculus

variable {K : Type*} [NontriviallyNormedField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace K D]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N]

private theorem derivativeInCharts {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(K, E) 𝓘(K, D) f x) :
    HasFDerivAt (fun q : E => (chartAt D (f x)) (f ((chartAt E x).symm q)))
      (mfderiv 𝓘(K, E) 𝓘(K, D) f x : E →L[K] D) ((chartAt E x) x) := by
  let A : E →L[K] D := mfderiv 𝓘(K, E) 𝓘(K, D) f x
  let u : E → D := fun q => (chartAt D (f x)) (f ((chartAt E x).symm q))
  have hd : HasFDerivWithinAt u A (Set.range (id : E → E)) ((chartAt E x) x) :=
    h.hasMFDerivAt.2
  rw [Set.range_id] at hd
  have ha : HasFDerivAt u A ((chartAt E x) x) := hasFDerivWithinAt_univ.mp hd
  exact ha

private theorem smoothInCharts {f : M → N} {x : M}
    (h : ContMDiffAt 𝓘(K, E) 𝓘(K, D) ∞ f x) :
    ContDiffAt K ∞ (fun q : E => (chartAt D (f x)) (f ((chartAt E x).symm q)))
      ((chartAt E x) x) := by
  rw [contMDiffAt_iff] at h
  have hd := h.2
  change ContDiffWithinAt K ∞
    (fun q : E => (chartAt D (f x)) (f ((chartAt E x).symm q)))
    (Set.range (id : E → E)) ((chartAt E x) x) at hd
  rw [Set.range_id, contDiffWithinAt_univ] at hd
  exact hd

end ModelCalculus

theorem inverseChart_tendsto {M : Type*} {E : Type*}
    [TopologicalSpace M] [TopologicalSpace E]
    (c : OpenPartialHomeomorph M E) {y : M} (hy : y ∈ c.source) :
    Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
  have h : Tendsto c.symm (𝓝 (c y)) (𝓝 (c.symm (c y))) :=
    c.symm.continuousAt (c.map_source hy)
  rw [c.left_inv hy] at h
  exact h

section ChartChanges

variable (K : Type*) (E : Type*) [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def chartPush (a y : M) : E →L[K] E :=
  mfderiv 𝓘(K, E) 𝓘(K, E) (chartAt E a) y

def chartPull (a y : M) : E →L[K] E :=
  mfderiv 𝓘(K, E) 𝓘(K, E) (chartAt E a).symm ((chartAt E a) y)

variable [IsManifold 𝓘(K, E) 1 M]

private theorem push_deriv (a y : M) (hy : y ∈ (chartAt E a).source) :
    HasFDerivAt (fun q : E => (chartAt E a) ((chartAt E y).symm q))
      (chartPush K E a y) ((chartAt E y) y) := by
  have hon : ContMDiffOn 𝓘(K, E) 𝓘(K, E) 1 (chartAt E a) (chartAt E a).source := by
    apply contMDiffOn_chart
  have h : ContMDiffAt 𝓘(K, E) 𝓘(K, E) 1 (chartAt E a) y :=
    hon.contMDiffAt ((chartAt E a).open_source.mem_nhds hy)
  exact derivativeInCharts (h.mdifferentiableAt (by simp))

private theorem pull_deriv (a y : M) (hy : y ∈ (chartAt E a).source) :
    HasFDerivAt (fun q : E => (chartAt E y) ((chartAt E a).symm q))
      (chartPull K E a y) ((chartAt E a) y) := by
  let c := chartAt E a
  have hon : ContMDiffOn 𝓘(K, E) 𝓘(K, E) 1 (chartAt E a).symm
      (chartAt E a).target := by
    apply contMDiffOn_chart_symm
  have h : ContMDiffAt 𝓘(K, E) 𝓘(K, E) 1 (chartAt E a).symm ((chartAt E a) y) :=
    hon.contMDiffAt ((chartAt E a).open_target.mem_nhds ((chartAt E a).map_source hy))
  have hd : HasFDerivAt (fun q : E => (chartAt E (c.symm (c y))) (c.symm q))
      (chartPull K E a y) (c y) :=
    derivativeInCharts (h.mdifferentiableAt (by simp))
  rw [c.left_inv hy] at hd
  exact hd

private theorem inverse_derivatives (c d : OpenPartialHomeomorph M E) (y : M)
    (hc : y ∈ c.source) (hd : y ∈ d.source) (A D : E →L[K] E)
    (hA : HasFDerivAt (fun q : E => c (d.symm q)) A (d y))
    (hD : HasFDerivAt (fun q : E => d (c.symm q)) D (c y)) (v : E) :
    A (D v) = v := by
  have hA' : HasFDerivAt (fun q : E => c (d.symm q)) A (d (c.symm (c y))) := by
    rw [c.left_inv hc]
    exact hA
  have ht := inverseChart_tendsto c hc
  have hnear : ∀ᶠ q in 𝓝 (c y), c.symm q ∈ d.source :=
    ht.eventually (show ∀ᶠ x in 𝓝 y, x ∈ d.source from d.open_source.mem_nhds hd)
  have h : HasFDerivAt (id : E → E) (A.comp D) (c y) := by
    apply (hA'.comp (c y) hD).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source hc), hnear] with q hq hq'
    simp only [Function.comp_apply, id_eq, d.left_inv hq', c.right_inv hq]
  have hi : HasFDerivAt (id : E → E) (ContinuousLinearMap.id K E) (c y) := by
    apply hasFDerivAt_id
  exact congrArg (fun L : E →L[K] E => L v) (h.unique hi)

theorem chartPush_pull (a y : M) (hy : y ∈ (chartAt E a).source) (v : E) :
    chartPush K E a y (chartPull K E a y v) = v :=
  inverse_derivatives K E (chartAt E a) (chartAt E y) y hy (mem_chart_source E y)
    (chartPush K E a y) (chartPull K E a y)
    (push_deriv K E a y hy) (pull_deriv K E a y hy) v

theorem chartPull_push (a y : M) (hy : y ∈ (chartAt E a).source) (v : E) :
    chartPull K E a y (chartPush K E a y v) = v :=
  inverse_derivatives K E (chartAt E y) (chartAt E a) y (mem_chart_source E y) hy
    (chartPull K E a y) (chartPush K E a y)
    (pull_deriv K E a y hy) (push_deriv K E a y hy) v

theorem chartPush_self (a : M) (v : E) : chartPush K E a a v = v := by
  let c := chartAt E a
  have ha : a ∈ c.source := mem_chart_source E a
  have h : HasFDerivAt (id : E → E) (chartPush K E a a) (c a) := by
    apply (push_deriv K E a a ha).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source ha)] with q hq
    exact (c.right_inv hq).symm
  have hi : HasFDerivAt (id : E → E) (ContinuousLinearMap.id K E) (c a) := by
    apply hasFDerivAt_id
  exact congrArg (fun L : E →L[K] E => L v) (h.unique hi)

theorem chartPull_self (a : M) (v : E) : chartPull K E a a v = v :=
  (chartPush_self K E a (chartPull K E a a v)).symm.trans
    (chartPush_pull K E a a (mem_chart_source E a) v)

end ChartChanges

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y)

/-- Both coordinate maps are the differentials of the indicated maps. -/
theorem model_differentials (a y : X) (v : B × F) :
    chartD B F a y v = mfderiv 𝓘(ℝ, B × F) 𝓘(ℝ, B × F) (chartAt (B × F) a) y v ∧
    baseDifferential P y v = mfderiv 𝓘(ℝ, B × F) 𝓘(ℝ, B) P.f y v :=
  ⟨rfl, rfl⟩

theorem chartD_center (a : X) (v : B × F) : chartD B F a a v = v :=
  chartPush_self ℝ (B × F) a v

theorem baseFrame_center (s : S) (b : B) : baseFrame (B := B) s s b = b :=
  chartPull_self ℂ B s b

theorem fieldCoords_center (a : X) (R : X → B × F) :
    fieldCoords a R ((chartAt (B × F) a) a) = R a := by
  let c := chartAt (B × F) a
  have e : c.symm (c a) = a := c.left_inv (mem_chart_source (B × F) a)
  exact (congrArg (fun y : X => chartPush ℝ (B × F) a y (R y)) e).trans
    (chartPush_self ℝ (B × F) a (R a))

/-- Agreement with SmoothTangentAt from the bundle definition, in both directions. -/
theorem regularAt_iff (a : X) (R : X → B × F) :
    RegularAt a R ↔ SmoothTangentAt B F R a := by
  let c := chartAt (B × F) a
  let g (y : X) := chartD B F a y (R y)
  change ContDiffAt ℝ ∞ (fun q => g (c.symm q)) (c a) ↔
    ContMDiffAt 𝓘(ℝ, B × F) 𝓘(ℝ, B × F) ∞ g a
  constructor
  · intro h
    rw [contMDiffAt_iff]
    constructor
    · have ha : a ∈ c.source := mem_chart_source (B × F) a
      have hg : Tendsto (fun q => g (c.symm q)) (𝓝 (c a)) (𝓝 (g (c.symm (c a)))) :=
        h.continuousAt
      rw [c.left_inv ha] at hg
      have hc : Tendsto c (𝓝 a) (𝓝 (c a)) := c.continuousAt ha
      change Tendsto g (𝓝 a) (𝓝 (g a))
      apply (hg.comp hc).congr'
      filter_upwards [c.open_source.mem_nhds ha] with y hy
      simp only [Function.comp_apply, c.left_inv hy]
    · exact h.contDiffWithinAt
  · intro h
    exact smoothInCharts h

/-- The actual bundle projection in the two fixed charts centered at a and f(a). -/
def baseCoords (a : X) (q : B × F) : B :=
  (chartAt B (P.f a)) (P.f ((chartAt (B × F) a).symm q))

theorem baseCoords_smooth (a : X) :
    ContDiffAt ℝ ∞ (baseCoords P a) ((chartAt (B × F) a) a) :=
  smoothInCharts (P.smooth a)

theorem baseCoords_fderiv_smooth (a : X) :
    ContDiffAt ℝ ∞ (fderiv ℝ (baseCoords P a)) ((chartAt (B × F) a) a) :=
  (baseCoords_smooth P a).fderiv_right (by simp)

/-- Change both frames in df. The base chart derivative is complex linear,
with scalars restricted to the reals in the chain rule. -/
theorem baseCoords_deriv (a y : X) (hy : y ∈ (chartAt (B × F) a).source)
    (ht : P.f y ∈ (chartAt B (P.f a)).source) (v : B × F) :
    fderiv ℝ (baseCoords P a) ((chartAt (B × F) a) y) (chartD B F a y v) =
      chartPush ℂ B (P.f a) (P.f y) (baseDifferential P y v) := by
  let c := chartAt (B × F) a
  let d := chartAt (B × F) y
  let t := chartAt B (P.f a)
  let s := chartAt B (P.f y)
  let A := chartPull ℝ (B × F) a y
  let D : (B × F) →L[ℝ] B := mfderiv 𝓘(ℝ, B × F) 𝓘(ℝ, B) P.f y
  let T := (chartPush ℂ B (P.f a) (P.f y)).restrictScalars ℝ
  have h₁ : HasFDerivAt (fun q : B × F => d (c.symm q)) A (c y) :=
    pull_deriv ℝ (B × F) a y hy
  have h₂ : HasFDerivAt (fun q : B × F => s (P.f (d.symm q))) D
      (d (c.symm (c y))) := by
    rw [c.left_inv hy]
    exact derivativeInCharts ((P.smooth y).mdifferentiableAt (by simp))
  have h₃ : HasFDerivAt (fun q : B => t (s.symm q)) T
      (s (P.f (d.symm (d (c.symm (c y)))))) := by
    rw [c.left_inv hy, d.left_inv (mem_chart_source (B × F) y)]
    apply HasFDerivAt.restrictScalars
    exact push_deriv ℂ B (P.f a) (P.f y) ht
  have hder : HasFDerivAt (baseCoords P a) (T.comp (D.comp A)) (c y) := by
    apply (h₃.comp (c y) (h₂.comp (c y) h₁)).congr_of_eventuallyEq
    have hc := inverseChart_tendsto c hy
    have hf : Tendsto P.f (𝓝 y) (𝓝 (P.f y)) := (P.smooth y).continuousAt
    have hd : ∀ᶠ q in 𝓝 (c y), c.symm q ∈ d.source :=
      hc.eventually (show ∀ᶠ x in 𝓝 y, x ∈ d.source from
        d.open_source.mem_nhds (mem_chart_source (B × F) y))
    have hs : ∀ᶠ q in 𝓝 (c y), P.f (c.symm q) ∈ s.source :=
      hc.eventually (hf.eventually (show ∀ᶠ x in 𝓝 (P.f y), x ∈ s.source from
        s.open_source.mem_nhds (mem_chart_source B (P.f y))))
    filter_upwards [hd, hs] with q hq hq'
    simp only [Function.comp_apply, d.left_inv hq, s.left_inv hq'] <;> rfl
  change fderiv ℝ (baseCoords P a) (c y) (chartD B F a y v) = _
  rw [hder.fderiv]
  change chartPush ℂ B (P.f a) (P.f y)
    (baseDifferential P y (chartPull ℝ (B × F) a y (chartPush ℝ (B × F) a y v))) = _
  rw [chartPull_push ℝ (B × F) a y hy]

theorem baseCoords_center (a : X) (v : B × F) :
    fderiv ℝ (baseCoords P a) ((chartAt (B × F) a) a) v = baseDifferential P a v := by
  have h := baseCoords_deriv P a a (mem_chart_source (B × F) a)
    (mem_chart_source B (P.f a)) v
  rw [chartD_center, chartPush_self] at h
  exact h

theorem near_base_chart (a : X) :
    ∀ᶠ q in 𝓝 ((chartAt (B × F) a) a),
      P.f ((chartAt (B × F) a).symm q) ∈ (chartAt B (P.f a)).source := by
  have hc := inverseChart_tendsto (chartAt (B × F) a) (mem_chart_source (B × F) a)
  have hf : Tendsto P.f (𝓝 a) (𝓝 (P.f a)) := (P.smooth a).continuousAt
  exact hc.eventually (hf.eventually
    (show ∀ᶠ s in 𝓝 (P.f a), s ∈ (chartAt B (P.f a)).source from
      (chartAt B (P.f a)).open_source.mem_nhds (mem_chart_source B (P.f a))))

/-- The local field projects to the base coordinate vector b. -/
def ProjectsTo (a : X) (R : X → B × F) (b : B) : Prop :=
  ∀ᶠ y in 𝓝 a, baseDifferential P y (R y) =
    baseFrame (B := B) (P.f a) (P.f y) b

theorem vertical_projects (a : X) (U : ∀ x, Fiber P x) :
    ProjectsTo P a (verticalField P U) 0 := by
  unfold ProjectsTo
  refine Filter.Eventually.of_forall ?_
  intro y
  rw [map_zero (baseFrame (B := B) (P.f a) (P.f y))]
  exact (U y).property

theorem sample_projects (L : X → B →ₗ[ℝ] (B × F))
    (hL : ∀ y b, baseDifferential P y (L y b) = b) (a : X) (b : B) :
    ProjectsTo P a (sample P.f L a b) b := by
  unfold ProjectsTo
  exact Filter.Eventually.of_forall (fun y => hL y _)

theorem projectable_coords (a : X) (R : X → B × F) (b : B)
    (h : ProjectsTo P a R b) :
    ∀ᶠ q in 𝓝 ((chartAt (B × F) a) a),
      fderiv ℝ (baseCoords P a) q (fieldCoords a R q) = b := by
  let c := chartAt (B × F) a
  have ha : a ∈ c.source := mem_chart_source (B × F) a
  have hc := inverseChart_tendsto c ha
  unfold ProjectsTo at h
  filter_upwards [c.open_target.mem_nhds (c.map_source ha), near_base_chart P a,
    hc.eventually h] with q hq ht hr
  have hd := baseCoords_deriv P a (c.symm q) (c.symm.map_source hq) ht (R (c.symm q))
  have eq : (chartAt (B × F) a) (c.symm q) = q := c.right_inv hq
  rw [eq, hr] at hd
  exact hd.trans (chartPush_pull ℂ B (P.f a) (P.f (c.symm q)) ht b)

private theorem differentiatedEquation (A : B × F → (B × F) →L[ℝ] B)
    (r : B × F → B × F) (p v : B × F) (b : B)
    (hA : DifferentiableAt ℝ A p) (hr : DifferentiableAt ℝ r p)
    (hc : ∀ᶠ q in 𝓝 p, A q (r q) = b) :
    A p (fderiv ℝ r p v) + fderiv ℝ A p v (r p) = 0 := by
  have h₀ : HasFDerivAt (fun _ : B × F => b) (0 : (B × F) →L[ℝ] B) p := by
    apply hasFDerivAt_const
  have hz : HasFDerivAt (fun q => A q (r q)) (0 : (B × F) →L[ℝ] B) p := by
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hc] with q hq
    simp only [hq]
  have e := (hA.hasFDerivAt.clm_apply hr.hasFDerivAt).unique hz
  have ev := congrArg (fun L : (B × F) →L[ℝ] B => L v) e
  exact ev

/-- Coordinate expression for the ordinary Lie bracket in the tangent
chart. Its arguments at the center are justified by fieldCoords_center. -/
def tangentBracket (a : X) (R T : X → B × F) : B × F :=
  fieldD a T (R a) - fieldD a R (T a)

/-- Differentiate df(U)=0 and df(R)=b in the two fixed charts. Symmetry
of the second derivative cancels the two Hessian terms. -/
theorem tangentBracket_vertical (a : X) (R : X → B × F) (b : B)
    (U : ∀ x, Fiber P x) (sr : RegularAt a R) (pr : ProjectsTo P a R b)
    (su : RegularAt a (verticalField P U)) :
    baseDifferential P a (tangentBracket a R (verticalField P U)) = 0 := by
  let p := (chartAt (B × F) a) a
  let A := fderiv ℝ (baseCoords P a)
  let u := verticalField P U
  have hA : DifferentiableAt ℝ A p :=
    (baseCoords_fderiv_smooth P a).differentiableAt (by simp)
  have hu : ContDiffAt ℝ ∞ (fieldCoords a u) p := su
  have hR : ContDiffAt ℝ ∞ (fieldCoords a R) p := sr
  have h₁ := differentiatedEquation A (fieldCoords a u) p (R a) 0 hA
    (hu.differentiableAt (by simp))
    (projectable_coords P a u 0 (vertical_projects P a U))
  have h₂ := differentiatedEquation A (fieldCoords a R) p (u a) b hA
    (hR.differentiableAt (by simp)) (projectable_coords P a R b pr)
  have eu : fieldCoords a u p = u a := fieldCoords_center a u
  have er : fieldCoords a R p = R a := fieldCoords_center a R
  rw [eu] at h₁
  rw [er] at h₂
  have hs : fderiv ℝ A p (R a) (u a) = fderiv ℝ A p (u a) (R a) :=
    (baseCoords_smooth P a).isSymmSndFDerivAt (by simp) (R a) (u a)
  rw [hs] at h₁
  rw [← baseCoords_center P a, tangentBracket, map_sub, sub_eq_zero]
  exact add_right_cancel (h₁.trans h₂.symm)

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts