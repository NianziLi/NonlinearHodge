import ComplexFiberBundle.Geometry.HodgeVariation.GroupCoordinateProduct

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → G} {x : E}

/-- Holomorphicity at a point, read in the given group atlas. -/
def HolInGroup (u : E → G) (x : E) : Prop :=
  ContinuousAt u x ∧ DifferentiableAt ℂ (L.coord (u x) ∘ u) x

theorem hol_const (x : E) (a : G) : L.HolInGroup (fun _ => a) x :=
  ⟨continuousAt_const,differentiableAt_const _⟩

theorem hol_chart {a : G} {f : E → Coord L.dim} (hf : DifferentiableAt ℂ f x)
    (ha : f x ∈ (L.coord a).target) :
    L.HolInGroup ((L.coord a).symm ∘ f) x :=
  ⟨((L.coord a).continuousAt_symm ha).comp hf.continuousAt,
    (L.change_diff a _ ha (L.mem _)).comp x hf⟩

variable {L}

theorem HolInGroup.inv (hu : L.HolInGroup u x) :
    L.HolInGroup (fun y => (u y)⁻¹) x := by
  refine ⟨L.contInv.continuousAt.comp hu.1,?_⟩
  apply ((L.holInv (u x)).comp x (f := L.coord (u x) ∘ u) hu.2).congr_of_eventuallyEq
  filter_upwards [hu.1 ((L.coord (u x)).open_source.mem_nhds (L.mem _))] with y hy
  simp only [Function.comp_apply,(L.coord (u x)).left_inv (show u y ∈ _ from hy)]

theorem HolInGroup.mul (hu : L.HolInGroup u x) (hv : L.HolInGroup v x) :
    L.HolInGroup (fun y => u y * v y) x := by
  refine ⟨L.contMul.continuousAt.comp (f := fun y => (u y,v y)) (hu.1.prodMk hv.1),?_⟩
  apply ((L.holMul (u x) (v x)).comp x
    (f := fun y => (L.coord (u x) (u y),L.coord (v x) (v y))) (hu.2.prodMk hv.2)).congr_of_eventuallyEq
  filter_upwards [hu.1 ((L.coord (u x)).open_source.mem_nhds (L.mem _)),
    hv.1 ((L.coord (v x)).open_source.mem_nhds (L.mem _))] with y hy hy'
  simp only [Function.comp_apply,(L.coord (u x)).left_inv (show u y ∈ _ from hy),
    (L.coord (v x)).left_inv (show v y ∈ _ from hy')]

theorem HolInGroup.in_chart (hu : L.HolInGroup u x) {a : G} (ha : u x ∈ (L.coord a).source) :
    DifferentiableAt ℂ (L.coord a ∘ u) x := by
  have hm := L.mem (u x)
  have hd := L.change_diff (u x) a ((L.coord _).map_source hm)
    (by rwa [(L.coord _).left_inv hm])
  apply (hd.comp x (f := L.coord (u x) ∘ u) hu.2).congr_of_eventuallyEq
  filter_upwards [hu.1 ((L.coord (u x)).open_source.mem_nhds hm)] with y hy
  exact congrArg (L.coord a) ((L.coord (u x)).left_inv (show u y ∈ _ from hy)).symm

variable (L)

def divisionMap (a b : G) (q : Coord L.dim × Coord L.dim) : Coord L.dim :=
  L.coord (a⁻¹*b) (((L.coord 1).symm q.1 * a)⁻¹ * ((L.coord 1).symm q.2 * b))

theorem division_hol (a b : G) :
    DifferentiableAt ℂ (L.divisionMap a b) (L.coord 1 1,L.coord 1 1) := by
  let o := (L.coord 1 1,L.coord 1 1)
  have ho : L.coord 1 1 ∈ (L.coord 1).target := (L.coord 1).map_source (L.mem _)
  have hu := (L.hol_chart (x := o) (f := Prod.fst) differentiableAt_fst ho).mul (L.hol_const o a)
  have hv := (L.hol_chart (x := o) (f := Prod.snd) differentiableAt_snd ho).mul (L.hol_const o b)
  apply (hu.inv.mul hv).in_chart (a := a⁻¹*b)
  simp only [o,Function.comp_apply,(L.coord 1).left_inv (L.mem 1),one_mul]
  exact L.mem _

theorem division_diagonal (a b : G) (u : Coord L.dim) :
    L.divisionMap a b (u,u) = L.coord (a⁻¹*b) (a⁻¹*b) := by
  simp only [divisionMap,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
