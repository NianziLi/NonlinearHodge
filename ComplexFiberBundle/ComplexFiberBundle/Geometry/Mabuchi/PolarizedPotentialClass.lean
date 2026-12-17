import ComplexFiberBundle.Geometry.Mabuchi.SmoothLichnerowicz
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKReconstructedForms
import ComplexFiberBundle.Geometry.Mabuchi.InducedOrbitGeodesics

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open ChernCircle InducedOrbit

theorem ddc_smul_real {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (r : ℝ) (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (v w : Coord n) :
    ddc (r • u) c x v w = r * ddc u c x v w := by
  let f := u ∘ c.param
  have hn := c.openDom.mem_nhds hx
  have he : fderiv ℝ ((r • u) ∘ c.param) =ᶠ[𝓝 x] r • fderiv ℝ f := by
    filter_upwards [hn] with y hy
    have hd : DifferentiableAt ℝ f y :=
      ((hu.2 c).contDiffAt (c.openDom.mem_nhds hy)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.const_smul r).fderiv
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    ((hu.2 c).contDiffAt hn).fderiv_right (by simp)
  have hf := hs.differentiableAt (by simp)
  unfold ddc
  rw [he.fderiv_eq,(hf.hasFDerivAt.const_smul r).fderiv]
  simp only [f,smul_apply,smul_eq_mul]
  ring

theorem potential_double {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    SmoothPotential (n := n) ((2:ℝ) • u) :=
  ⟨hu.1.const_smul (2:ℝ),fun c => (hu.2 c).const_smul (2:ℝ)⟩

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι}

/-- Among Kähler forms the potential class used for the Mabuchi orbit
is exactly the real Chern class used for polarized families. -/
theorem potential_iff_chern (ho : Kahler om) (hL : InChernClass L om) {η : Forms n Y} :
    PotentialClass om η ↔ Kahler η ∧ InChernClass L η := by
  constructor
  · rintro ⟨_,hη,u,hu,he⟩
    obtain ⟨f,hf,hf'⟩ := chern_metric ho hL
    refine ⟨hη,fun i => f i + u,0,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro i c x hx hi
      exact (hf.1 i c x hx hi).add ((hu.2 c).contDiffAt (c.openDom.mem_nhds hx))
    · intro i j y hi hj
      simp only [Pi.add_apply,hf.2 i j y hi hj]
      ring
    · intro c _ x _
      exact contDiffAt_const
    · intro c d _ _ x _ _ v
      rfl
    · intro i c x hx hi v w
      have h : ddc (f i + u) c x v w = ddc (f i) c x v w + ddc u c x v w :=
        curvature_add (hf.1 i c x hx hi) ((hu.2 c).contDiffAt (c.openDom.mem_nhds hx)) v w
      rw [he c x hx,h,hf' i c x hx hi,sub_self]
      simp [localExterior,altJet]
  · rintro ⟨hη,hηL⟩
    obtain ⟨p,hp,_,he⟩ := smooth_polarized_potentials (E := ℝ) (D := univ)
      (η := fun _ _ => η) isOpen_univ ho hL (fun _ _ _ => hη)
      (fun _ _ _ => hηL) (fun c => (hη.1 c).1.comp contDiffOn_snd fun _ h => h.2)
    have hu := hp 0 0 trivial
    exact ⟨ho,hη,_,potential_double hu,fun c x hx v w =>
      (he 0 0 trivial c x hx v w).trans (congrArg (om c x v w + ·)
        (ddc_smul_real hu 2 c x hx v w).symm)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
