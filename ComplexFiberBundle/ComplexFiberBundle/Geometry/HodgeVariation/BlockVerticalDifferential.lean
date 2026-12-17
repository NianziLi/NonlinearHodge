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

/-- Restricting a holomorphic coordinate of the total space to the marked
fiber gives the Cauchy–Riemann equation in every initial surface chart. -/
theorem vertical_cr {f : B × S → ℂ} {b : B} {s : S}
    (h : letI := (F.charts C).totalCharts
         ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,ℂ) 1 f (b,s))
    (x : S) (hx : s ∈ (chartAt Plane x).source) (w : Plane) :
    let D := fderiv ℝ ((fun t => f (b,t)) ∘ (chartAt Plane x).symm) (chartAt Plane x s)
    D (F.J x (b.val,chartAt Plane x s) w) = Complex.I • D w := by
  let H := F.charts C
  let _ := H.totalCharts
  let p := (b,s)
  let q := (b,x)
  let z := chartAt Plane x s
  let g := f ∘ (H.E p).symm
  let a := (C p).c
  let u := modelChart p ∘ (modelChart q).symm
  let i := fun t : Plane => (b.val,t)
  have hp : p ∈ (modelChart p).source := (modelChart_source p p).mpr (mem_chart_source _ _)
  have hq : p ∈ (modelChart q).source := (modelChart_source q p).mpr hx
  have he : u (i z) = modelChart p p := congrArg (modelChart p) ((modelChart q).left_inv hq)
  have di : HasFDerivAt i (ContinuousLinearMap.inr ℝ W Plane) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  obtain ⟨du,hdu⟩ := model_change (p := q) (q := p) (y := p) hq hp
  have da : ContDiffAt ℝ ∞ a (u (i z)) := by
    rw [he]
    exact ((C p).regular _ (C p).mem).1
  have dg : DifferentiableAt ℂ g (a (u (i z))) := by
    rw [he]
    have hc : ContDiffAt ℂ 1 g (H.E p p) := by
      have h₁ := (contMDiffAt_iff.mp h).2
      simp only [modelWithCornersSelf_coe,range_id] at h₁
      exact contDiffWithinAt_univ.mp h₁
    exact hc.differentiableAt (by norm_num)
  have dg' := dg.hasFDerivAt.restrictScalars ℝ
  have dh : HasFDerivAt (g ∘ a ∘ u ∘ i)
      (((fderiv ℂ g (a (u (i z)))).restrictScalars ℝ).comp
        ((fderiv ℝ a (u (i z))).comp ((fderiv ℝ u (i z)).comp (ContinuousLinearMap.inr ℝ W Plane)))) z :=
    dg'.comp z ((da.differentiableAt (by simp)).hasFDerivAt.comp z (du.hasFDerivAt.comp z di))
  have hc : ((fun t => f (b,t)) ∘ (chartAt Plane x).symm) =ᶠ[𝓝 z] g ∘ a ∘ u ∘ i := by
    have ht : Tendsto (chartAt Plane x).symm (𝓝 z) (𝓝 s) := by
      have ht := ((chartAt Plane x).symm.continuousAt ((chartAt Plane x).map_source hx)).tendsto
      rw [(chartAt Plane x).left_inv hx] at ht
      exact ht
    have h₁ : Tendsto (fun t => (b,(chartAt Plane x).symm t)) (𝓝 z) (𝓝 p) :=
      tendsto_const_nhds.prodMk_nhds ht
    filter_upwards [h₁.eventually ((H.E p).open_source.eventually_mem (H.mem p))] with t ht'
    have hi : (modelChart q).symm (i t) = (b,(chartAt Plane x).symm t) :=
      Prod.ext ((chartAt W b).left_inv (mem_chart_source _ _)) rfl
    change f (b,(chartAt Plane x).symm t) = f ((H.E p).symm (H.E p ((modelChart q).symm (i t))))
    rw [hi,(H.E p).left_inv ht']
  have hu : fderiv ℝ u (i z) (0,F.J x (b.val,z) w) =
      productJ (F.J s) (u (i z)) (fderiv ℝ u (i z) (0,w)) := by
    rw [he]
    change fderiv ℝ (modelChart p ∘ (modelChart q).symm) (modelChart q p)
      (0,F.J x (b.val,z) w) = productJ (F.J s) (modelChart p p)
        (fderiv ℝ (modelChart p ∘ (modelChart q).symm) (modelChart q p) (0,w))
    rw [hdu,hdu,productJ_apply]
    exact Prod.ext (smul_zero _).symm (F.change x s s hx (mem_chart_source _ _) b w)
  have hr := ((C p).regular (u (i z)) (by rw [he]; exact (C p).mem)).2.2
  dsimp only
  rw [(dh.congr_of_eventuallyEq hc).fderiv]
  let L := fderiv ℂ g (a (u (i z)))
  let T := fderiv ℝ a (u (i z))
  change L (T (fderiv ℝ u (i z) (0,F.J x (b.val,z) w))) =
    Complex.I • L (T (fderiv ℝ u (i z) (0,w)))
  change ∀ v, T (productJ (F.J s) (u (i z)) v) = Complex.I • T v at hr
  rw [hu,hr,map_smul]

theorem coordinates_intertwine {κ : Type*} {U : Set W}
    (d : W → κ → OpenPartialHomeomorph S ℂ)
    (hd : letI := (F.charts C).totalCharts
          ∀ i (u : B), u.val ∈ U → ∀ s, s ∈ (d u.val i).source →
            ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,ℂ) 1 (fun y : B × S => d y.1.val i y.2) (u,s))
    (i : κ) (u : B) (hu : u.val ∈ U) (s : S) (hs : s ∈ (d u.val i).source)
    (x : S) (hx : s ∈ (chartAt Plane x).source) (v : Plane) :
    let D := fderiv ℝ (d u.val i ∘ (chartAt Plane x).symm) (chartAt Plane x s)
    D (F.J x (u.val,chartAt Plane x s) v) = Complex.I • D v :=
  F.vertical_cr C (hd i u hu s hs) x hx v

theorem coordinates_intertwine_on {κ : Type*} {U : Set W}
    (d : W → κ → OpenPartialHomeomorph S ℂ)
    (hUB : U ⊆ (B : Set W))
    (hd : letI := (F.charts C).totalCharts
          ∀ i (u : B), u.val ∈ U → ∀ s, s ∈ (d u.val i).source →
            ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,ℂ) 1 (fun y : B × S => d y.1.val i y.2) (u,s))
    (i : κ) (u : W) (hu : u ∈ U) (s : S) (hs : s ∈ (d u i).source)
    (x : S) (hx : s ∈ (chartAt Plane x).source) (v : Plane) :
    let D := fderiv ℝ (d u i ∘ (chartAt Plane x).symm) (chartAt Plane x s)
    D (F.J x (u,chartAt Plane x s) v) = Complex.I • D v :=
  F.coordinates_intertwine C d hd i ⟨u,hUB hu⟩ hu s hs x hx v

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
