import ComplexFiberBundle.Geometry.HodgeVariation.NormalizeRegularTrial

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ι κ σ : Type} {D : CurveDisks X ι}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Λ : Type*} {V : Λ → Set X} {M : Cover D B κ}
set_option maxHeartbeats 2400000

namespace DiskMotion.Cover.Embeddings
variable (E : M.Embeddings)

/-- A total representative of the inverse to inclusion on the moving base. -/
def retract (q : B × X) : E.base × X :=
  (if h : q.1 ∈ E.V then ⟨q.1,h⟩ else E.origin,q.2)

theorem retract_apply (q : B × X) (hq : q.1 ∈ E.V) :
    E.retract q = (⟨q.1,hq⟩,q.2) := by
  simp only [retract,dite_eq_left hq]

theorem retract_inclusion (q : E.base × X) : E.retract (E.parameterInclusion q) = q :=
  E.retract_apply (q.1.val,q.2) q.1.property

variable [CompleteSpace B]

theorem chart_regular (i : κ) (y : E.base × X) (hy : y ∈ (E.totalChart i).source) :
    letI := E.totalCharts
    ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1 (E.totalChart i) y := by
  let _ := E.totalCharts
  let j := M.pick y.2
  have hj := E.total_mem j y (M.pick_mem y.2)
  have ht := E.total_transition j i y hj hy
  exact contMDiffAt_iff.mpr ⟨(E.totalChart i).continuousAt hy,ht.contDiffAt.contDiffWithinAt⟩

theorem retract_chart_regular (i : κ) (z : B × ℂ) (hz : z ∈ (E.totalChart i).target) :
    letI := E.totalCharts
    ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1 (E.retract ∘ (E.chart i).symm) z := by
  let _ := E.totalCharts
  let y := (E.totalChart i).symm z
  let j := M.pick y.2
  have hi := (E.totalChart i).map_target hz
  have hj := E.total_mem j y (M.pick_mem y.2)
  have ht := E.total_transition i j _ hi hj
  rw [(E.totalChart i).right_inv hz] at ht
  have he : ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1 (E.totalChart i).symm z :=
    contMDiffAt_iff.mpr ⟨(E.totalChart i).continuousAt_symm hz,ht.contDiffAt.contDiffWithinAt⟩
  apply he.congr_of_eventuallyEq
  filter_upwards [(E.totalChart i).open_target.eventually_mem hz] with w hw
  rw [Function.comp_apply,← E.total_cancel i hw,E.retract_inclusion]

end DiskMotion.Cover.Embeddings

namespace DiskRefinement
variable [FiniteDimensional ℂ B]

/-- Affine changes of the second coordinate preserve both holomorphic
directions in the actual moving total atlas near the central fiber. -/
theorem target_regular (F : DiskRefinement D M.index M.U V σ) (E : M.Embeddings)
    (i : σ) (x : X) (hx : x ∈ (F.disks.d i).inner 2) :
    letI := E.totalCharts
    letI := FiniteDimensional.completeSpace ℂ B
    let N := F.targetFamily E
    (∀ᶠ z in 𝓝 (E.origin,x), ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1
      (N.E i ∘ E.parameterInclusion) z) ∧
    ∀ᶠ w in 𝓝 ((0:B),F.disks.e i x), ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1
      (E.retract ∘ (N.E i).symm) w := by
  let _ := E.totalCharts
  let _ := FiniteDimensional.completeSpace ℂ B
  let j := F.index i
  let f (z : B × ℂ) := (z.1,F.φ i z.2)
  let g (z : B × ℂ) := (z.1,(F.φ i).symm z.2)
  have hm : (E.origin,x) ∈ (E.totalChart j).source := E.total_mem j _ (F.inner_mem i hx).1
  have hf : AnalyticAt ℂ f (E.totalChart j (E.origin,x)) :=
    analyticAt_fst.prod ((analyticAt_snd.sub analyticAt_const).mul analyticAt_const)
  have hg : AnalyticAt ℂ g (0,F.disks.e i x) := by
    unfold g
    simp only [F.φ_symm_apply]
    exact analyticAt_fst.prod ((analyticAt_snd.mul analyticAt_const).add analyticAt_const)
  have he : g (0,F.disks.e i x) = E.totalChart j (E.origin,x) := by
    change ((0:B),(F.φ i).symm (F.disks.e i x)) = E.chart j (0,x)
    rw [F.chart_apply,(F.φ i).symm_apply_apply,E.formula,map_zero,zero_mul,add_zero]
  have h₁ := RelativeCover.post (K := B × ℂ) (r := f) (e := E.totalChart j)
    hf (((E.totalChart j).open_source.eventually_mem hm).mono (E.chart_regular j))
  have h₂ := RelativeCover.pre (K := B × ℂ) (r := g) (x := (0,F.disks.e i x))
    (e := E.retract ∘ (E.chart j).symm) hg (by
      rw [he]
      exact ((E.totalChart j).open_target.eventually_mem ((E.totalChart j).map_source hm)).mono
        (E.retract_chart_regular j))
  exact ⟨h₁,h₂⟩

end DiskRefinement
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
