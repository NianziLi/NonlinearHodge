import NonlinearBKNMorphism.Geometry.HodgeVariation.HolomorphicCocycleRows
import NonlinearBKNMorphism.Geometry.HodgeVariation.SolveHolomorphicOverlapEquations
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {ι : Type} [Fintype ι]

variable {J : ι → Type*} [∀ i, Fintype (J i)]
  {P : ∀ i, J i → Piece E} {Q : ι → Patching E}
  {D : (ι → DiskAlgebra) →L[ℂ] E}

def assemble (Q : ι → Patching E) : E →L[ℂ] (ι → DiskAlgebra) :=
  ContinuousLinearMap.pi fun i => (Q i).project

namespace Row
variable (r : Row ι E)
  (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
  (ha : ∀ i, (Q i).A = ∑ j, (P i j).patch.A)
  (hd : r.Equation D)

include hu ha hd in
theorem row_formula (z : ↥r.K) :
    evaluation (r.read.comp (remainder (assemble Q) D) - r.correction (Q r.i)) z =
      (∑ k, r.jump (P r.i k) z) + r.g z • ((eval (r.w z)).comp (Q r.j).project) := by
  ext v
  have hs := r.sub z.property
  have hu' : (∑ k, r.jump (P r.i k) z) v =
      r.read v z - (Q r.i).A v ⟨z.val,hs⟩ := by
    rw [ha,sum_apply,sum_apply,ContinuousMap.sum_apply]
    have he (k : J r.i) : r.jump (P r.i k) z v =
        (P r.i k).χ z.val * r.read v z - (P r.i k).patch.A v ⟨z.val,hs⟩ := by
      change (P r.i k).χ z.val * (r.read v z - (P r.i k).data z.val v) =
        _ - ((P r.i k).data z.val v * (P r.i k).χ z.val)
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hu r.i z.val hs,one_mul]
  change r.read (v - D (assemble Q v)) z - solver ((Q r.i).B v) ⟨z.val,hs⟩ =
    (∑ k, r.jump (P r.i k) z) v + r.g z * eval (r.w z) ((Q r.j).project v)
  rw [hu',map_sub,ContinuousMap.sub_apply,hd,eval_mem hs]
  change r.read v z - ((Q r.i).A v ⟨z.val,hs⟩ - solver ((Q r.i).B v) ⟨z.val,hs⟩ -
    r.g z * eval (r.w z) ((Q r.j).project v)) - _ = _
  ring

include hu ha hd in
theorem compact_row (hj : ∀ k, r.Compatible (P r.i k)) :
    IsCompactOperator (r.read.comp (remainder (assemble Q) D)) := by
  let R := r.read.comp (remainder (assemble Q) D)
  let C := r.correction (Q r.i)
  have he : Continuous (evaluation (R - C)) := by
    rw [show evaluation (R-C) =
      (fun z => (∑ k, r.jump (P r.i k) z) + r.g z • ((eval (r.w z)).comp (Q r.j).project))
      from funext (r.row_formula hu ha hd)]
    apply Continuous.add
    · exact continuous_finsetSum _ (fun k _ => r.jump_continuous _ (hj k))
    · have hc : Continuous (fun x => eval (r.w x)) :=
        continuous_iff_continuousAt.mpr (fun x => (eval_hol (r.inner x)).continuousAt.comp
          (f := r.w) r.w.continuous.continuousAt)
      exact r.g.continuous.smul (hc.clm_comp continuous_const)
  have h := (compact_evaluation _ he).add (r.compact_correction (Q r.i))
  change IsCompactOperator (⇑(R-C+C)) at h
  rw [sub_add_cancel] at h
  exact h

end Row

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
