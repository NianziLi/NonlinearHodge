import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseFlowVariation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}

omit [CompactSpace Y] [T2Space Y] in
theorem smooth_dc {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    SmoothCovectorField (fun c : Patch n Y => dc (u ∘ c.param)) := by
  have hd := smooth_rotate (smooth_differential hu)
  constructor
  · intro c hc z hz
    exact (contDiffAt_const (c := (-(2:ℝ)⁻¹))).smul (hd.1 c hc z hz)
  · intro c d h₁ h₂ z hz hi v
    change (-(2:ℝ)⁻¹) * (rotate (differential u) d (changeParam c d z)
      (fderiv ℝ (changeParam c d) z v)) = (-(2:ℝ)⁻¹) * (rotate (differential u) c z v)
    rw [hd.2 c d h₁ h₂ z hz hi v]

/-- The gradient part of a holomorphic flow is holomorphic at a cscK
metric. Its contraction has precisely the exterior derivative of the
contraction of the original field. -/
theorem holomorphic_gradient (ho : Kahler om)
    (hc : ∃ r : ℝ, ∀ c : Patch n Y, ∀ z ∈ c.dom, scalar (om c) z = r)
    (F : HolFlow n Y) :
    ∃ (Z : holFields E Y) (f : Y → ℝ),
      SmoothPotential (n := n) f ∧
      (∀ c z, z ∈ c.dom → ∀ v, om c z (patchField Z c z) (Complex.I • v) =
        fderiv ℝ (f ∘ c.param) z v) ∧
      ∀ c z, z ∈ c.dom → ∀ v w,
        localExterior (fun t => om c t (patchField Z c t)) z v w =
        localExterior (fun t => om c t (F.W c t)) z v w := by
  obtain ⟨u,hu,he⟩ := potential_of_flow ho F
  obtain ⟨V,hV,hd⟩ := smoothCovectorDual ho _ (smooth_dc hu)
  let f := fun y => (2:ℝ)⁻¹ * u y
  have hf : SmoothPotential (n := n) f :=
    ⟨continuous_const.mul hu.1,fun c => contDiffOn_const.mul (hu.2 c)⟩
  have hg (c : Patch n Y) (z : E) (hz : z ∈ c.dom) (v : E) :
      om c z (V.val c z) (Complex.I • v) = fderiv ℝ (f ∘ c.param) z v := by
    have hu' := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
    have hf' : fderiv ℝ (f ∘ c.param) z = (2:ℝ)⁻¹ • fderiv ℝ (u ∘ c.param) z :=
      (hu'.hasFDerivAt.const_smul (2:ℝ)⁻¹).fderiv
    rw [hd c z hz,dc_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,hf',
      smul_apply,smul_eq_mul]
    ring
  have hE (c : Patch n Y) (z : E) (hz : z ∈ c.dom) (v w : E) :
      localExterior (fun t => om c t (V.val c t)) z v w =
      localExterior (fun t => om c t (F.W c t)) z v w := by
    have h : (fun t => om c t (V.val c t)) =ᶠ[𝓝 z] dc (u ∘ c.param) :=
      (c.openDom.eventually_mem hz).mono (hd c)
    have e := congrArg (fun T : Bilinear n => T v w)
      (dc_exterior ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)))
    change localExterior (dc (u ∘ c.param)) z v w = curv (u ∘ c.param) z v w at e
    rw [← he c z hz v w,localExterior,h.fderiv_eq]
    rw [localExterior,curv_apply] at e
    exact e
  have hh : ∀ c, ContDiffOn ℂ ∞ (V.val c) c.dom := by
    refine holomorphic_variation (η := fun s => pull (F.φ s) om) (t := 0)
      (u := f) (by simp) (by rw [pull_zero]; exact ho)
      (smooth_pull_zero ho F) ?_ V.property.1
      (fun c z hz => (hV c z hz).contDiffWithinAt) hf.2 ?_ ?_
    · obtain ⟨r,hr⟩ := hc
      exact fun t _ => ⟨r,fun c z hz => hr (move (F.φ t) c) z hz⟩
    · rw [pull_zero]
      exact hg
    · intro c z hz v w
      rw [pull_zero]
      change HasDerivAt _ (localExterior (fun t => om c t (V.val c t)) z v w) 0
      rw [hE c z hz]
      exact derivative_pull ho F c z hz v w
  obtain ⟨Z,hZ,_⟩ := field_of_patches V.val V.property.1 hh
  refine ⟨Z,f,hf,?_,?_⟩
  · intro c z hz v
    rw [hZ c z hz]
    exact hg c z hz v
  · intro c z hz v w
    have h : (fun t => om c t (patchField Z c t)) =ᶠ[𝓝 z] fun t => om c t (V.val c t) :=
      (c.openDom.eventually_mem hz).mono (fun t ht => congrArg (om c t) (hZ c t ht))
    rw [localExterior,h.fderiv_eq]
    exact hE c z hz v w

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
