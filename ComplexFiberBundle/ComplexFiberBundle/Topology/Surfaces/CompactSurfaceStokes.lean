import ComplexFiberBundle.Topology.Surfaces.SurfaceStokes
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Stokes on compact boundaryless surfaces using oriented chart integration -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SurfaceStokes

local notation "ℙ" => ℝ × ℝ
local notation "e₁" => ((1,0) : ℙ)
local notation "e₂" => ((0,1) : ℙ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℙ X]

/-- A one-form coefficient evaluated after differentiating the inverse
coordinate map. -/
def chartOne (i : X) (a : X → ℙ →L[ℝ] ℂ) (v z : ℙ) : ℂ :=
  a ((chartAt ℙ i).symm z) (mfderiv 𝓘(ℝ,ℙ) 𝓘(ℝ,ℙ) (chartAt ℙ i).symm z v)

/-- Evaluation of the pulled-back top form on the coordinate basis. -/
def chartTwo (i : X) (a : X → ℙ →L[ℝ] ℙ →L[ℝ] ℂ) (z : ℙ) : ℂ :=
  let dx := mfderiv 𝓘(ℝ,ℙ) 𝓘(ℝ,ℙ) (chartAt ℙ i).symm z
  a ((chartAt ℙ i).symm z) (dx e₁) (dx e₂)

/-- The chart coefficient is a smooth compactly supported function on
the plane when the global form has support inside the chart. -/
theorem chartOne_extend {i : X} {a : X → ℙ →L[ℝ] ℂ} {v : ℙ}
    (compact : IsCompact (tsupport a)) (inside : tsupport a ⊆ (chartAt ℙ i).source)
    (smooth : ContDiffOn ℝ 1 (chartOne i a v) (chartAt ℙ i).target) :
    ContDiff ℝ 1 ((chartAt ℙ i).target.indicator (chartOne i a v)) ∧
      HasCompactSupport ((chartAt ℙ i).target.indicator (chartOne i a v)) ∧
      tsupport ((chartAt ℙ i).target.indicator (chartOne i a v)) ⊆ (chartAt ℙ i).target := by
  let e := chartAt ℙ i
  let f := e.target.indicator (chartOne i a v)
  have hc : IsCompact (e '' tsupport a) := compact.image_of_continuousOn (e.continuousOn.mono inside)
  have hs : support f ⊆ e '' tsupport a := by
    intro z hz
    have ht : z ∈ e.target := by
      by_contra hn
      exact hz (by simp [f, hn])
    have ha : e.symm z ∈ support a := by
      change a (e.symm z) ≠ 0
      intro zero
      have hz' : f z = 0 := by
        simp [f, ht, chartOne, e, zero]
        rfl
      exact hz hz'
    exact ⟨e.symm z, subset_closure ha, e.right_inv ht⟩
  have hts : tsupport f ⊆ e '' tsupport a := closure_minimal hs hc.isClosed
  have htarget : tsupport f ⊆ e.target := hts.trans (image_subset_iff.mpr (e.mapsTo.mono_left inside))
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hc.of_isClosed_subset isClosed_closure hts, htarget⟩
  by_cases hz : z ∈ e.target
  · refine (smooth.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (htarget h)))

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- Chart presentation of scalar forms on an oriented surface. The
coordinate exterior derivative and the oriented integration rule are
specified on the chosen charts. No global Stokes identity is included. -/
structure ChartIntegration where
  oneValue : A →ₗ[ℂ] X → ℙ →L[ℝ] ℂ
  oneValue_injective : Function.Injective oneValue
  twoValue : B →ₗ[ℂ] X → ℙ →L[ℝ] ℙ →L[ℝ] ℂ
  twoValue_injective : Function.Injective twoValue
  twoValue_alternating : ∀ b x v, twoValue b x v v = 0
  exterior : A →ₗ[ℂ] B
  integrate : B →ₗ[ℂ] ℂ
  localize : ContMDiffMap 𝓘(ℝ,ℙ) 𝓘(ℝ) X ℝ ∞ → A → A
  localize_value : ∀ w a x, oneValue (localize w a) x = w x • oneValue a x
  chart_smooth : ∀ i a v, ContDiffOn ℝ 1 (chartOne i (oneValue a) v) (chartAt ℙ i).target
  chart_exterior : ∀ i a z, z ∈ (chartAt ℙ i).target →
    chartTwo i (twoValue (exterior a)) z =
      exteriorCoefficient (chartOne i (oneValue a) e₁) (chartOne i (oneValue a) e₂) z
  chart_integral : ∀ i b, tsupport (twoValue b) ⊆ (chartAt ℙ i).source →
    integrate b = ∫ z, (chartAt ℙ i).target.indicator (chartTwo i (twoValue b)) z ∂volume.prod volume

namespace ChartIntegration

variable (C : ChartIntegration (X := X) (A := A) (B := B))

private theorem twoForm_eq_zero (Q : ℙ →L[ℝ] ℙ →L[ℝ] ℂ) (alternating : ∀ v, Q v v = 0)
    (L : ℙ →L[ℝ] ℙ) (onto : Function.Surjective L) (h : Q (L e₁) (L e₂) = 0) :
    Q = 0 := by
  have h' := alternating (L e₁ + L e₂)
  simp only [map_add, add_apply, alternating, h, zero_add, add_zero] at h'
  have expand (v : ℙ) : L v = v.1 • L e₁ + v.2 • L e₂ := by
    have basis : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp
    rw [← map_smul, ← map_smul, ← map_add, basis]
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  obtain ⟨u,rfl⟩ := onto a
  obtain ⟨v,rfl⟩ := onto b
  change Q (L u) (L v) = 0
  rw [expand u, expand v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    alternating, h, h', add_zero, smul_zero]

private theorem twoValue_eq_zero_at [IsManifold 𝓘(ℝ,ℙ) ∞ X] (b : B) (x : X)
    (zero : chartTwo x (C.twoValue b) (chartAt ℙ x x) = 0) :
    C.twoValue b x = 0 := by
  let e := chartAt ℙ x
  let L := mfderiv 𝓘(ℝ,ℙ) 𝓘(ℝ,ℙ) e.symm (e x)
  have hx : x ∈ e.source := mem_chart_source ℙ x
  have differentiable : e.MDifferentiable 𝓘(ℝ,ℙ) 𝓘(ℝ,ℙ) := mdifferentiable_chart x
  have onto : Function.Surjective L := fun v =>
    ⟨mfderiv 𝓘(ℝ,ℙ) 𝓘(ℝ,ℙ) e x v,
      congrArg (fun f : ℙ →L[ℝ] ℙ => f v) (differentiable.symm_comp_deriv hx)⟩
  change C.twoValue b (e.symm (e x)) (L e₁) (L e₂) = 0 at zero
  rw [e.left_inv hx] at zero
  exact twoForm_eq_zero _ (C.twoValue_alternating b x) _ onto zero

/-- A top form on a surface is determined by its chart coefficients. -/
theorem top_ext [IsManifold 𝓘(ℝ,ℙ) ∞ X] (b : B)
    (zero : ∀ i z, z ∈ (chartAt ℙ i).target → chartTwo i (C.twoValue b) z = 0) : b = 0 := by
  apply C.twoValue_injective
  rw [map_zero]
  funext x
  exact C.twoValue_eq_zero_at b x (zero x _ ((chartAt ℙ x).map_source (mem_chart_source ℙ x)))

/-- Exterior differentiation does not enlarge support. -/
theorem exterior_support [IsManifold 𝓘(ℝ,ℙ) ∞ X] (a : A) :
    tsupport (C.twoValue (C.exterior a)) ⊆ tsupport (C.oneValue a) := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra outside
  apply hx
  apply C.twoValue_eq_zero_at (C.exterior a) x
  let e := chartAt ℙ x
  have source : x ∈ e.source := mem_chart_source ℙ x
  have target : e x ∈ e.target := e.map_source source
  have continuousInv := (e.continuousOn_symm (e x) target).continuousAt (e.open_target.mem_nhds target)
  have tendstoInv : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv source] using continuousInv
  have near : C.oneValue a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp outside
  have zero (v : ℙ) : chartOne x (C.oneValue a) v =ᶠ[𝓝 (e x)] (fun _ => 0) := by
    filter_upwards [tendstoInv.eventually near] with z hz
    change C.oneValue a (e.symm z) = 0 at hz
    change C.oneValue a (e.symm z) _ = 0
    rw [hz]
    rfl
  rw [C.chart_exterior x a _ target, exteriorCoefficient, (zero e₁).fderiv_eq, (zero e₂).fderiv_eq]
  simp

/-- A form supported in a single chart has vanishing integral of its
exterior derivative. -/
theorem integral_exterior_of_support [CompactSpace X] [IsManifold 𝓘(ℝ,ℙ) ∞ X] (i : X) (a : A)
    (inside : tsupport (C.oneValue a) ⊆ (chartAt ℙ i).source) :
    C.integrate (C.exterior a) = 0 := by
  let e := chartAt ℙ i
  let α : ℙ → ℂ := e.target.indicator (chartOne i (C.oneValue a) e₁)
  let β : ℙ → ℂ := e.target.indicator (chartOne i (C.oneValue a) e₂)
  have hcompact : IsCompact (tsupport (C.oneValue a)) := isClosed_closure.isCompact
  obtain ⟨hα, cα, sα⟩ := chartOne_extend hcompact inside (C.chart_smooth i a e₁)
  obtain ⟨hβ, cβ, sβ⟩ := chartOne_extend hcompact inside (C.chart_smooth i a e₂)
  rw [C.chart_integral i (C.exterior a) ((C.exterior_support a).trans inside)]
  have hcoef (z : ℙ) :
      e.target.indicator (chartTwo i (C.twoValue (C.exterior a))) z = exteriorCoefficient α β z := by
    by_cases h : z ∈ e.target
    · have near : ∀ᶠ w in 𝓝 z, w ∈ e.target := e.open_target.mem_nhds h
      have eqα : α =ᶠ[𝓝 z] chartOne i (C.oneValue a) e₁ :=
        near.mono fun _ hw => indicator_of_mem hw _
      have eqβ : β =ᶠ[𝓝 z] chartOne i (C.oneValue a) e₂ :=
        near.mono fun _ hw => indicator_of_mem hw _
      rw [indicator_of_mem h, exteriorCoefficient, eqα.fderiv_eq, eqβ.fderiv_eq]
      exact C.chart_exterior i a z h
    · have ha : z ∉ tsupport α := fun hz => h (sα hz)
      have hb : z ∉ tsupport β := fun hz => h (sβ hz)
      rw [indicator_of_notMem h, exteriorCoefficient, fderiv_of_notMem_tsupport ℝ ha,
        fderiv_of_notMem_tsupport ℝ hb]
      simp
  rw [funext hcoef]
  exact integral_exteriorCoefficient hα hβ cα cβ

/-- Stokes for a compact boundaryless surface equipped with its chart
integration rule. The subordinate partition of unity is constructed
from the manifold structure. -/
theorem integral_exterior [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,ℙ) ∞ X]
    (a : A) : C.integrate (C.exterior a) = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,ℙ) X
  let active : Set X := {i | (tsupport (ρ i)).Nonempty}
  have finite : active.Finite := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_of_compact
  let J := finite.toFinset
  have hJ (x : X) : ρ.finsupport x ⊆ J := by
    intro i hi
    refine finite.mem_toFinset.mpr ⟨x, subset_closure ?_⟩
    exact (ρ.mem_finsupport x).mp hi
  have hsum : (∑ i ∈ J, C.localize (ρ i) a) = a := by
    apply C.oneValue_injective
    funext x
    rw [map_sum, Finset.sum_apply]
    simp only [C.localize_value, ← Finset.sum_smul, ρ.sum_finsupport' x (mem_univ x) (hJ x), one_smul]
  have vanish (i : X) : C.integrate (C.exterior (C.localize (ρ i) a)) = 0 := by
    apply C.integral_exterior_of_support i
    have h : C.oneValue (C.localize (ρ i) a) = fun x => ρ i x • C.oneValue a x :=
      funext (C.localize_value (ρ i) a)
    rw [h]
    refine (closure_mono (show support (fun x => ρ i x • C.oneValue a x) ⊆ support (ρ i) from ?_)).trans (hρ i)
    intro x hx
    change ρ i x ≠ 0
    intro zero
    apply hx
    change (ρ i x : ℝ) • C.oneValue a x = 0
    rw [zero]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • (C.oneValue a x v) = 0
    exact zero_smul ℝ _
  calc
    C.integrate (C.exterior a) = C.integrate (C.exterior (∑ i ∈ J, C.localize (ρ i) a)) :=
      congrArg (fun u => C.integrate (C.exterior u)) hsum.symm
    _ = ∑ i ∈ J, C.integrate (C.exterior (C.localize (ρ i) a)) := by rw [map_sum, map_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ => vanish i

end ChartIntegration

end NonlinearHodge.PaperGeometry.SurfaceStokes
