import ComplexFiberBundle.Geometry.HodgeVariation.HiggsRightSpeed
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {f g : ℂ → G} {t : ℂ}

variable [FiniteDimensional ℂ Z]

def chartAdjointMap (H : Charts G Z η) (e : η) (q : Z × Z) : Z :=
  adjointAt H e ((H.c e).symm q.1) q.2

omit [IsTopologicalGroup G] in
theorem chartAdjoint_diff (hc : ComplexSemisimple H e) (v : Z) :
    DifferentiableAt ℂ (chartAdjointMap H e) (H.c e 1,v) := by
  let B := Module.finBasis ℂ Z
  let T (i : Fin (Module.finrank ℂ Z)) (q : Z × Z) :=
    B.coord i q.2 • ComplexSemisimple.actionCurve H e (B i) q.1
  have he : chartAdjointMap H e = fun q => ∑ i, T i q := by
    funext q
    let A := adjointAt H e ((H.c e).symm q.1)
    have hh := congrArg A (B.sum_repr q.2)
    simp only [map_sum,map_smul] at hh
    exact hh.symm
  rw [he]
  apply DifferentiableAt.fun_sum
  intro i _
  have h₁ : DifferentiableAt ℂ (fun q : Z × Z => B.coord i q.2) (H.c e 1,v) :=
    (B.coord i).toContinuousLinearMap.differentiableAt.comp _ differentiableAt_snd
  have h₂ : DifferentiableAt ℂ
      (fun q : Z × Z => ComplexSemisimple.actionCurve H e (B i) q.1) (H.c e 1,v) :=
    (hc.actionCurve_diff (B i)).comp (H.c e 1,v) (f := Prod.fst) differentiableAt_fst
  exact h₁.smul h₂

omit [IsTopologicalGroup G] in
theorem chartAdjoint_derivative (hc : ComplexSemisimple H e) (v a b : Z) :
    fderiv ℂ (chartAdjointMap H e) (H.c e 1,v) (a,b) =
      tangentBracket H e a v + b := by
  rw [pair_derivative (chartAdjoint_diff hc v)]
  have he : (fun u => chartAdjointMap H e (H.c e 1,u)) = id := by
    funext u
    simp only [chartAdjointMap,(H.c e).left_inv hc.identityChart,hc.adjoint_unit,
      ContinuousLinearMap.id_apply,id_eq]
  rw [he,fderiv_id]
  rfl

theorem RightArc.adjoint_velocity (hf : RightArc H e f t)
    (hc : ComplexSemisimple H e) {v : ℂ → Z} (hv : DifferentiableAt ℂ v t) :
    HasDerivAt (fun s => adjointAt H e (f s) (v s))
      (tangentBracket H e (rightSpeed H e f t) (adjointAt H e (f t) (v t)) +
        adjointAt H e (f t) (deriv v t)) t := by
  let A := adjointAt H e (f t)
  let q := fun s => (rightChart H e f t s,A (v s))
  have hd : DifferentiableAt ℂ (chartAdjointMap H e) (q t) := by
    unfold q
    rw [right_at_center]
    exact chartAdjoint_diff hc _
  have he : HasDerivAt q (rightSpeed H e f t,A (deriv v t)) t :=
    hf.diff.hasDerivAt.prodMk (A.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt)
  have hm := hd.hasFDerivAt.comp_hasDerivAt t he
  have hval : q t = (H.c e 1,A (v t)) := Prod.ext (right_at_center H e f t) rfl
  rw [hval,chartAdjoint_derivative hc] at hm
  apply hm.congr_of_eventuallyEq
  filter_upwards [hf.near hc] with s hs
  change adjointAt H e (f s) (v s) = adjointAt H e ((H.c e).symm (rightChart H e f t s))
      (adjointAt H e (f t) (v s))
  rw [hs,hc.adjoint_product,ContinuousLinearMap.comp_apply,hc.adjoint_inverse]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
