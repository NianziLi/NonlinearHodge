import NonlinearBKNMorphism.Geometry.HarmonicMetric.ActionCoordinates
import NonlinearBKNMorphism.Geometry.HarmonicMetric.InfinitesimalDefect
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

/-!
# Infinitesimal moment map of an invariant anticanonical density

The derivative in the imaginary group direction is linear in the
compact generator. Its differential is the contraction with the
ordinary left action field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


namespace Moment


open NonlinearHodge.PaperGeometry
open private firstAxis secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

variable {H : ComplexManifold.{0}} [Group H.carrier] [MulAction H.carrier Y]
  (ha : MDifferentiable ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
    (fun p : H.carrier × Y => p.1 • p.2))

local notation "T" => H.model
local notation "o" => (1 : H.carrier)
local notation "u" => (chartAt T o o)


variable {J K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  (κ : J →* H.carrier) (hk : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => κ k))
  (n : ℕ) (w : Y → ℝ)
  (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w)
  (hi : ∀ k : J, ∀ y : Y, w (κ k • y) = w y)
  (hm : ModelClass Ω w n)
  (hinv : ∀ (k : J) y v t, val Ω (κ k • y)
    ![D E E (fun z => κ k • z) y v,D E E (fun z => κ k • z) y t] = val Ω y ![v,t])

def dual (y : Y) : K →L[ℝ] ℝ :=
  ((n:ℝ) * (-(4 * Real.pi)⁻¹)) •
    (fderiv ℝ (fun x => ratio (H := H) Ω w x y) u).comp
      ((ContinuousLinearMap.lsmul ℝ ℂ (E := H.model) Complex.I).comp
        (D K H.model (fun k => κ k) 1))

include hk in
theorem tangent (ξ : K) :
    Through ((chartAt T o).symm ⁻¹' Set.range (fun g => κ g)) u
      (D K T (fun g => κ g) 1 ξ) := by
  let a := chartAt K (1 : J)
  let c := chartAt T o
  let f := c ∘ (fun g => κ g) ∘ a.symm
  have hr : (1 : J) ∈ a.source := mem_chart_source _ _
  have hp : o ∈ c.source := mem_chart_source _ _
  have h := (hk 1).mdifferentiableAt (by simp)
  have hf : DifferentiableAt ℝ f (a 1) := by
    have h' := ((mdifferentiableAt_iff (fun g => κ g) 1).mp h).2
    rw [modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at h'
    change DifferentiableAt ℝ ((chartAt T (κ 1)) ∘ (fun g => κ g) ∘ a.symm) (a 1) at h'
    rwa [map_one] at h'
  have hm' : ∀ᶠ z in 𝓝 (a 1), f z ∈ c.symm ⁻¹' Set.range (fun g => κ g) := by
    have hn : ∀ᶠ z in 𝓝 (a 1), κ (a.symm z) ∈ c.source :=
      (a.symm.continuousAt (a.map_source hr)).eventually (by
        rw [a.left_inv hr]
        exact h.continuousAt.eventually (c.open_source.eventually_mem (by simpa only [map_one] using hp)))
    filter_upwards [hn] with z hz
    exact ⟨a.symm z,(c.left_inv hz).symm⟩
  have hd : D K T (fun g => κ g) 1 = fderiv ℝ f (a 1) := by
    unfold D mfderiv
    rw [ite_eq_left h,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    change fderiv ℝ ((chartAt T (κ 1)) ∘ (fun g => κ g) ∘ a.symm) (a 1) = _
    rw [map_one]
  have ht := Through.of_tangent hf hm' ξ
  rwa [hd,← show f (a 1) = u by simp [f,a,c]]

include hΩ ha hk hw hi hinv in
theorem chart_moment (y : Y) (ξ : K) :
    let c := chartAt E y
    let f := (fun z => dual (K := K) Ω κ n w z ξ) ∘ c.symm
    let v := D K T (fun k => κ k) 1 ξ
    ContDiffAt ℝ ∞ f (c y) ∧
    ∀ b, fderiv ℝ f (c y) b = (n:ℝ) * (-(4 * Real.pi)⁻¹ *
      levi (modelLog w y Ω) (c y) ![D T E (fun g : H.carrier => g • y) o v,b]) := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  let c := chartAt E y
  let φ := action (H := H) E y
  let v := D K T (fun k => κ k) 1 ξ
  let m := modelLog w y Ω
  let f := fun x z => ratio (H := H) Ω w x (c.symm z)
  let s := fun z => fderiv ℝ (fun x => f x z) u (Complex.I • v)
  have ht := c.map_source (mem_chart_source E y)
  have hm' : ContDiffAt ℝ ∞ m (φ (u,c y)) := by
    rw [show φ (u,c y) = c y from centered y]
    have h₀ := (density_smooth Ω hΩ y).contDiffAt (c.open_target.mem_nhds ht)
    have h₁ : ContMDiffAt R R ∞ c.symm (c y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds ht)
    have h₂ := contMDiffAt_iff_contDiffAt.mp ((hw _).comp _ h₁)
    simpa only [m,modelLog,logDensity,Function.comp_def,c,add_zero] using! h₀.add h₂
  obtain ⟨hn,he⟩ := germ Ω hΩ ha w y
  have hf (x : T) (hx : x ∈ (chartAt T o).symm ⁻¹' Set.range (fun g => κ g)) (z : E) :
      f x z = 0 := by
    obtain ⟨k,hk'⟩ := hx
    unfold f ratio
    rw [← hk']
    exact defect_zero Ω hΩ w (fun t => κ k • t)
      (fun t => (secondAxis (ha (κ k,t))).1) (hinv k) (hi k) _
  have hφ := smooth ha y
  obtain ⟨hs,heq⟩ := derivative_defect (f := f) (tangent κ hk ξ) hφ hm'
    (jacobian_smooth hφ) hn he hf
  let t := (n:ℝ) * (-(4 * Real.pi)⁻¹)
  refine ⟨hs.const_smul t,?_⟩
  intro b
  have e := heq b
  rw [centered,horizontal ha y,vertical ha y] at e
  change fderiv ℝ (t • s) (c y) b = _
  rw [fderiv_const_smul (hs.differentiableAt (by simp)),smul_apply,
    smul_eq_mul,e]
  exact mul_assoc _ _ _

include hΩ ha hk hw hi hinv in
theorem smooth_dual [FiniteDimensional ℝ K] :
    ContMDiff R 𝓘(ℝ,K →L[ℝ] ℝ) ∞ (dual (K := K) Ω κ n w) := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  intro y
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  have hs : ContDiffAt ℝ ∞ (dual (K := K) Ω κ n w ∘ c.symm) (c y) :=
    MultiComplexRegularity.contDiffAt_clm_of_apply _ _
      (fun ξ => (chart_moment Ω hΩ ha κ hk n w hw hi hinv y ξ).1)
  have hc : ContMDiffAt R R ∞ c y := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  refine ((contMDiffAt_iff_contDiffAt.mpr hs).comp y hc).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.eventually_mem hy] with p hp
  simp only [Function.comp_apply,c.left_inv hp]

include hΩ ha hk hw hi hm hinv in
theorem hamiltonian [FiniteDimensional ℝ K] (y : Y) (ξ : K) (b : E) :
    D E ℝ (fun z => dual (K := K) Ω κ n w z ξ) y b =
      val Ω y ![D K E (fun k => κ k • y) 1 ξ,b] := by
  have ht : MDifferentiableAt R 𝓘(ℝ,ℝ) (fun z => dual (K := K) Ω κ n w z ξ) y :=
    (((smooth_dual Ω hΩ ha κ hk n w hw hi hinv y).clm_apply contMDiffAt_const)).mdifferentiableAt
      (by simp)
  have he := (chart_moment Ω hΩ ha κ hk n w hw hi hinv y ξ).2 b
  rw [deriv_inChart ht,hm] at he
  have hf : MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,E) (fun g : H.carrier => g • y) :=
    fun g => (firstAxis (ha (g,y))).1
  have h := mfderiv_comp 1
    ((smooth_of_complex (holomorphic_smooth hf) (κ 1)).mdifferentiableAt (by simp))
    ((hk 1).mdifferentiableAt (by simp))
  have e : D K E (fun k => κ k • y) 1 ξ =
      D T E (fun g : H.carrier => g • y) (κ 1) (D K T (fun k => κ k) 1 ξ) :=
    DFunLike.congr_fun h ξ
  rw [e,map_one]
  exact he

end Moment
end NonlinearBKNMorphism.Polarized.Principal
