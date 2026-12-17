import ComplexFiberBundle.Geometry.HodgeVariation.BlockComplexCharts

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
open SurfaceMarking
variable {B : Opens W} {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold 𝓘(ℝ,Plane) ∞ S]

local notation "A" => W × Plane
local notation "X" => B × S

namespace BlockStructure

variable (F : BlockStructure B S) (C : ∀ p, F.Patch p)

/-- Keeping the marked point fixed gives a holomorphic section of the
complex family because the complex structure is block diagonal. -/
theorem constant_sections (s : S) :
    letI := (F.charts C).totalCharts
    ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,W × ℂ) 1 (fun z : B => (z,s)) := by
  let H := F.charts C
  let _ := H.totalCharts
  intro b
  let p := (b,s)
  let z := chartAt Plane s s
  let e := (C p).c
  let g := fun u : W => (u,z)
  have hp : g b.val ∈ e.source := (C p).mem
  have ha : AnalyticAt ℂ (e ∘ g) b.val := by
    apply analytic_near
    have ht : ContinuousAt g b.val := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually (e.open_source.eventually_mem hp)] with u hu
    have hd : HasFDerivAt g (ContinuousLinearMap.inl ℝ W Plane) u :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    obtain ⟨hs,_,h⟩ := (C p).regular (g u) hu
    have hh := (hs.differentiableAt (by simp)).hasFDerivAt.comp u hd
    apply differentiable_intertwines hh.differentiableAt
    intro v
    rw [hh.fderiv]
    have hj : productJ (F.J p.2) (g u) (v,0) = (Complex.I • v,0) := by
      rw [productJ_apply]
      simp
    have hk := h (v,0)
    rw [hj] at hk
    exact hk
  have hr : ContDiffAt ℂ 1 (H.E p ∘ (fun z : B => (z,s)) ∘ (chartAt W b).symm)
      (chartAt W b b) := by
    apply (ha.contDiffAt (n := 1)).congr_of_eventuallyEq
    filter_upwards [(chartAt W b).open_target.eventually_mem
      ((chartAt W b).map_source (mem_chart_source _ _))] with t ht
    exact congrArg (fun y : W => e (y,z)) ((chartAt W b).right_inv ht)
  exact contMDiffAt_iff.mpr ⟨continuousAt_id.prodMk continuousAt_const,hr.contDiffWithinAt⟩

/-- The induced central chart realizes the prescribed vertical tensor. -/
theorem marking_intertwines (b : B) :
    letI := (F.charts C).fiberCharts b
    ∀ (s : S) (v : Plane),
      let f := chartAt ℂ (mark B S b s) ∘ mark B S b ∘ (chartAt Plane s).symm
      let z := chartAt Plane s s
      fderiv ℝ f z (F.J s (b.val,z) v) = Complex.I • fderiv ℝ f z v := by
  let H := F.charts C
  let _ := H.fiberCharts b
  intro s v
  let p := (b,s)
  let z := chartAt Plane s s
  let f := chartAt ℂ (mark B S b s) ∘ mark B S b ∘ (chartAt Plane s).symm
  let e := (C p).c
  let g := fun y : Plane => (b.val,y)
  have he : f =ᶠ[𝓝 z] Prod.snd ∘ e ∘ g := by
    filter_upwards [(chartAt Plane s).open_target.eventually_mem
      ((chartAt Plane s).map_source (mem_chart_source _ _))] with t ht
    exact congrArg (fun y => (e (b.val,y)).2) ((chartAt Plane s).right_inv ht)
  have hd : HasFDerivAt g (ContinuousLinearMap.inr ℝ W Plane) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  obtain ⟨hs,_,h⟩ := (C p).regular (g z) (C p).mem
  have hh := ((hs.differentiableAt (by simp)).hasFDerivAt.comp z hd).snd
  have hd' := (hh.congr_of_eventuallyEq he).fderiv
  change fderiv ℝ f z (F.J s (b.val,z) v) = Complex.I • fderiv ℝ f z v
  rw [hd']
  have hj : productJ (F.J p.2) (g z) (0,v) = (0,F.J s (b.val,z) v) := by
    rw [productJ_apply]
    exact Prod.ext (smul_zero _) rfl
  have hk := h (0,v)
  rw [hj] at hk
  exact congrArg Prod.snd hk

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
