import ComplexFiberBundle.Geometry.HodgeVariation.RelativeTransition
import ComplexFiberBundle.Geometry.HodgeVariation.BlockFiberCharts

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

section

omit [FiniteDimensional ℂ W]

/-- The ordinary real product chart, before solving for complex coordinates. -/
abbrev modelChart (p : X) : OpenPartialHomeomorph X A :=
  (chartAt W p.1).prod (chartAt Plane p.2)

omit [NormedSpace ℂ W] [IsManifold 𝓘(ℝ,Plane) ∞ S] in
theorem modelChart_source (p y : X) : y ∈ (modelChart p).source ↔
    y.2 ∈ (chartAt Plane p.2).source := by
  exact ⟨fun h => h.2,fun h => ⟨⟨trivial,trivial⟩,h⟩⟩

theorem modelChart_smooth (p : X) {y : X} (hy : y ∈ (modelChart p).source) :
    ContMDiffAt ((𝓘(ℝ,W)).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,A) ∞ (modelChart p) y := by
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
  have a : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (chartAt W p.1) y.1 :=
    contMDiffOn_chart.contMDiffAt ((chartAt W p.1).open_source.mem_nhds hy.1)
  have b : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (chartAt Plane p.2) y.2 :=
    contMDiffOn_chart.contMDiffAt ((chartAt Plane p.2).open_source.mem_nhds hy.2)
  exact (a.comp (f := Prod.fst (α := B) (β := S)) y contMDiffAt_fst).prodMk
    (b.comp (f := Prod.snd (α := B) (β := S)) y contMDiffAt_snd)

theorem modelChart_symm_smooth (p : X) {z : A} (hz : z ∈ (modelChart p).target) :
    ContMDiffAt 𝓘(ℝ,A) ((𝓘(ℝ,W)).prod 𝓘(ℝ,Plane)) ∞ (modelChart p).symm z := by
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
  exact ((contMDiffOn_chart_symm.contMDiffAt
    ((chartAt W p.1).open_target.mem_nhds hz.1)).comp z contMDiffAt_fst).prodMk
    ((contMDiffOn_chart_symm.contMDiffAt
      ((chartAt Plane p.2).open_target.mem_nhds hz.2)).comp z contMDiffAt_snd)

theorem model_change {p q y : X} (hp : y ∈ (modelChart p).source)
    (hq : y ∈ (modelChart q).source) :
    DifferentiableAt ℝ (modelChart q ∘ (modelChart p).symm) (modelChart p y) ∧
    ∀ v : A, fderiv ℝ (modelChart q ∘ (modelChart p).symm) (modelChart p y) v =
      (v.1,fderiv ℝ (chartAt Plane q.2 ∘ (chartAt Plane p.2).symm)
        (chartAt Plane p.2 y.2) v.2) := by
  let D := chartAt Plane q.2 ∘ (chartAt Plane p.2).symm
  have hd : DifferentiableAt ℝ D (chartAt Plane p.2 y.2) := by
    have h₁ : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (chartAt Plane p.2).symm
        (chartAt Plane p.2 y.2) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt Plane p.2).open_target.mem_nhds
        ((chartAt Plane p.2).map_source hp.2))
    have h₂ : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (chartAt Plane q.2)
        ((chartAt Plane p.2).symm (chartAt Plane p.2 y.2)) := by
      rw [(chartAt Plane p.2).left_inv hp.2]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Plane q.2).open_source.mem_nhds hq.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)).differentiableAt (by simp)
  have he : (modelChart q ∘ (modelChart p).symm) =ᶠ[𝓝 (modelChart p y)]
      (fun z : A => (z.1,D z.2)) := by
    filter_upwards [(modelChart p).open_target.eventually_mem
      ((modelChart p).map_source hp)] with z hz
    have h := congrArg Prod.fst ((modelChart p).right_inv hz)
    exact Prod.ext h rfl
  have hh : HasFDerivAt (fun z : A => (z.1,D z.2))
      ((ContinuousLinearMap.fst ℝ W Plane).prod
        ((fderiv ℝ D (chartAt Plane p.2 y.2)).comp (ContinuousLinearMap.snd ℝ W Plane)))
      (modelChart p y) := hasFDerivAt_fst.prodMk
        (hd.hasFDerivAt.comp (f := Prod.snd (α := W) (β := Plane)) (modelChart p y) hasFDerivAt_snd)
  have ht := hh.congr_of_eventuallyEq he
  exact ⟨ht.differentiableAt, fun v => DFunLike.congr_fun ht.fderiv v⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
