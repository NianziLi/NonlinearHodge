import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicLineFlow
noncomputable section
open Filter Set MeasureTheory
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {om : Forms n Y} {H : LineAtlas n Y ι}
  {F : HolFlow n Y} {f : ι → Y → ℝ}

theorem read_param_c (c : Patch n Y) {x} (hx : x ∈ c.dom) :
    reader c (c.param x) = x := by
  obtain ⟨r,hr⟩ := c.inverse
  have h := readSpec c (show c.param x ∈ chartSet c from ⟨x,hx,rfl⟩)
  rw [← (hr _ h.1).1,h.2.1,(hr x hx).1]

def motion (F : HolFlow n Y) (c : Patch n Y) (t : ℝ) (x : Coord n) :=
  reader c ((F.φ t).e (c.param x))

theorem motion_zero (F : HolFlow n Y) (c : Patch n Y) {x} (hx : x ∈ c.dom) :
    motion F c 0 x = x := by
  rw [motion,F.zero,read_param_c c hx]

theorem motion_derivative (F : HolFlow n Y) (c : Patch n Y) {x} (hx : x ∈ c.dom) :
    HasDerivAt (fun t => motion F c t x) (F.W c x) 0 := by
  have hv := F.velocity c 0 (c.param x) (by rw [F.zero]; exact ⟨x,hx,rfl⟩)
  rw [F.zero,read_param_c c hx] at hv
  exact hv

theorem motion_near (F : HolFlow n Y) (c : Patch n Y) {x} (hx : x ∈ c.dom) :
    ∀ᶠ t in 𝓝 (0:ℝ), (F.φ t).e (c.param x) ∈ chartSet c := by
  exact (F.continuous_curve _).continuousAt (c.openImage.mem_nhds
    (show (F.φ 0).e (c.param x) ∈ chartSet c by rw [F.zero];exact ⟨x,hx,rfl⟩))

theorem motion_transition (F : HolFlow n Y) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    (fun t => motion F d t (g x)) =ᶠ[𝓝 (0:ℝ)] g ∘ fun t => motion F c t x := by
  have ht : Tendsto (fun t => motion F c t x) (𝓝 (0:ℝ)) (𝓝 x) := by
    have hh := (motion_derivative F c hx).continuousAt.tendsto
    rw [motion_zero F c hx] at hh
    exact hh
  have hh := hg.continuousAt (d.openDom.mem_nhds hy)
  filter_upwards [ht.eventually he,ht hh,motion_near F c hx] with t he' hm hi
  have hq : d.param (g (motion F c t x)) = (F.φ t).e (c.param x) :=
    he'.symm.trans (readSpec c hi).2.1
  have hr : (F.φ t).e (d.param (g x)) = d.param (g (motion F c t x)) :=
    (congrArg (F.φ t).e he.self_of_nhds.symm).trans hq.symm
  exact (congrArg (reader d) hr).trans (read_param_c d hm)

theorem field_law (F : HolFlow n Y) : PoissonFieldLaw F.W := by
  intro c d x g hx hy hg he
  have h₀ : HasFDerivAt g (fderiv ℝ g x) (motion F c 0 x) := by
    rw [motion_zero F c hx]
    exact (hg.restrictScalars ℝ).hasFDerivAt
  have h := h₀.comp_hasDerivAt (0:ℝ) (motion_derivative F c hx)
  have h' := motion_transition F c d x g hx hy hg he
  have hh := (motion_derivative F d hy).congr_of_eventuallyEq h'.symm
  exact h.unique hh

theorem flowField (F : HolFlow n Y) :
    ∃ V : holomorphicFields n Y, ∀ c x, x ∈ c.dom → V.val c x = F.W c x := by
  classical
  let u := fun c : Patch n Y => c.dom.indicator (F.W c)
  have hu (c : Patch n Y) (x) (hx : x ∈ c.dom) : u c x = F.W c x := indicator_of_mem hx _
  refine ⟨⟨u,⟨?_,?_,?_⟩,?_⟩,hu⟩
  · intro c d x g hx hy hg he
    rw [hu c x hx,hu d _ hy]
    exact field_law F c d x g hx hy hg he
  · exact fun c => (F.hol c).continuousOn.congr (fun x hx => hu c x hx)
  · exact fun c x hx => indicator_of_notMem hx _
  intro c x hx
  have he : u c =ᶠ[𝓝 x] F.W c := (c.openDom.eventually_mem hx).mono (hu c)
  have hc := (F.hol c).contDiffAt (c.openDom.mem_nhds hx)
  refine ⟨(hc.restrict_scalars ℝ).congr_of_eventuallyEq he,fun a => ?_⟩
  rw [he.fderiv_eq]
  rw [((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (F.W c) x) Complex.I a

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
