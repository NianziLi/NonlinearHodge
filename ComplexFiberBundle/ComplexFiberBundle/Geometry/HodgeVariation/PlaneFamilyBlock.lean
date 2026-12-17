import ComplexFiberBundle.Geometry.HodgeVariation.SurfaceProjectionFamily
import ComplexFiberBundle.Geometry.HodgeVariation.BlockComplexCharts

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Opens W} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

local notation "V" => Fin 2 → ℝ

theorem axes_transition (a : ComplexAtlas S) (x y s : S)
    (hx : s ∈ ((surfaceAtlas a).c x).source)
    (hy : s ∈ ((surfaceAtlas a).c y).source) (v : Plane) :
    letI := smoothCharts S
    fderiv ℝ ((surfaceAtlas a).c y ∘ ((surfaceAtlas a).c x).symm)
      ((surfaceAtlas a).c x s) (axes v) =
    axes (fderiv ℝ (chartAt Plane y ∘ (chartAt Plane x).symm) (chartAt Plane x s) v) := by
  let _ := smoothCharts S
  let p := chartAt Plane x s
  let f := chartAt Plane y ∘ (chartAt Plane x).symm
  have hf : ContDiffAt ℝ ∞ f p :=
    (change_direct (show s ∈ (chartAt ℂ x).source from hx)
      (show s ∈ (chartAt ℂ y).source from hy) (a x y s hx hy) (a y x s hy hx)).smooth
  have hd : HasFDerivAt f (fderiv ℝ f p) (axes.symm (axes p)) := by
    rw [axes.symm_apply_apply]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have he := axes.hasFDerivAt.comp (axes p) (hd.comp (axes p) axes.symm.hasFDerivAt)
  change fderiv ℝ (axes ∘ f ∘ axes.symm) (axes p) (axes v) = axes (fderiv ℝ f p v)
  rw [he.fderiv]
  change axes (fderiv ℝ f p (axes.symm (axes v))) = _
  rw [axes.symm_apply_apply]

/-- A complex structure on the real surface tangent bundle, given in
the principal atlas, determines a block structure for the marked atlas. -/
theorem block_of_planeFamily (a : ComplexAtlas S)
    (j : S → W × V → V →L[ℝ] V)
    (hJ : letI := smoothCharts S
          ∀ x, ContDiffOn ℝ ∞ (planeFamily j x) (↑B ×ˢ (chartAt Plane x).target))
    (hB : letI := smoothCharts S
          ∀ x, ∀ p ∈ (↑B ×ˢ (chartAt Plane x).target : Set (W × Plane)), ∀ b w,
            fderiv ℝ (fun u => planeFamily j x (u,p.2)) p.1 (Complex.I • b) w =
              planeFamily j x p (fderiv ℝ (fun u => planeFamily j x (u,p.2)) p.1 b w))
    (hsq : ∀ t ∈ (B : Set W), ∀ x, ∀ z ∈ ((surfaceAtlas a).c x).target,
      ∀ v, j x (t,z) (j x (t,z) v) = -v)
    (hc : ∀ t ∈ (B : Set W), ∀ x y s,
      s ∈ ((surfaceAtlas a).c x).source → s ∈ ((surfaceAtlas a).c y).source → ∀ v,
      let L := fderiv ℝ ((surfaceAtlas a).c y ∘ ((surfaceAtlas a).c x).symm)
        ((surfaceAtlas a).c x s)
      L (j x (t,(surfaceAtlas a).c x s) v) =
        j y (t,(surfaceAtlas a).c y s) (L v)) :
    letI := smoothCharts S
    ∃ F : BlockStructure B S, F.J = planeFamily j := by
  let _ := smoothCharts S
  refine ⟨⟨planeFamily j,hJ,?_,hB,?_⟩,rfl⟩
  · intro x p hp v
    have hz : axes p.2 ∈ ((surfaceAtlas a).c x).target := by
      change axes.symm (axes p.2) ∈ (chartAt Plane x).target
      rw [axes.symm_apply_apply]
      exact hp.2
    apply axes.injective
    rw [planeFamily_axes,planeFamily_axes,hsq p.1 hp.1 x _ hz,map_neg]
  · intro x y s hx hy b v
    let L := fderiv ℝ (chartAt Plane y ∘ (chartAt Plane x).symm) (chartAt Plane x s)
    let K := fderiv ℝ ((surfaceAtlas a).c y ∘ ((surfaceAtlas a).c x).symm)
      ((surfaceAtlas a).c x s)
    have he (v : Plane) : K (axes v) = axes (L v) := axes_transition a x y s hx hy v
    apply axes.injective
    change axes (L (planeFamily j x (b.val,chartAt Plane x s) v)) =
      axes (planeFamily j y (b.val,chartAt Plane y s) (L v))
    rw [← he,planeFamily_axes,planeFamily_axes,← he]
    exact hc b.val b.property x y s hx hy (axes v)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end