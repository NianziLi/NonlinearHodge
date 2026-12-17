import ComplexFiberBundle.Geometry.HodgeVariation.CenteredGroupCoordinates

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.Energy.HiggsJets
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  [FiniteDimensional ℂ Z] {n : ℕ}

theorem axis_adj (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z) (g : G) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    adjIn (axisChart H e B) B g = (adjointAt H e g).toLinearMap := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let c := H.c e 1
  let T := B.equivFun.toContinuousLinearEquiv
  let I := T.toContinuousLinearMap
  let J := T.symm.toContinuousLinearMap
  let a := fun w => J w + c
  have da : HasFDerivAt a J 0 := J.hasFDerivAt.add_const c
  have dg : HasFDerivAt (conjugateChart H e g) (adjointAt H e g) (a 0) := by
    simp only [a,map_zero,zero_add]
    exact hc.conjugate_derivative g
  have db : HasFDerivAt (innerIn (axisChart H e B) g)
      (I.comp ((adjointAt H e g).comp J)) 0 :=
    I.hasFDerivAt.comp _ ((dg.comp _ da).sub_const c)
  apply LinearMap.ext
  intro v
  change B.equivFun.symm
    (fderiv ℂ (innerIn (axisChart H e B) g) 0 (B.equivFun v)) = adjointAt H e g v
  rw [db.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change B.equivFun.symm
    (B.equivFun (adjointAt H e g (B.equivFun.symm (B.equivFun v)))) = _
  rw [B.equivFun.symm_apply_apply,B.equivFun.symm_apply_apply]

theorem axis_orbit (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z)
    (v : Z) (l : Z →ₗ[ℂ] ℂ) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∃ D : Axis n →L[ℂ] ℂ,
      HasFDerivAt (orbitIn (axisChart H e B) B v l) D 0 ∧
        ∀ u : Z, D (B.equivFun u) = l (tangentBracket H e u v) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let c := H.c e 1
  let J := B.equivFun.toContinuousLinearEquiv.symm.toContinuousLinearMap
  let a := fun w => J w + c
  let D := fderiv ℂ (actionCurve H e v) c
  have da : HasFDerivAt a J 0 := J.hasFDerivAt.add_const c
  have dv : HasFDerivAt (actionCurve H e v) D (a 0) := by
    simp only [a,map_zero,zero_add]
    exact (hc.actionCurve_diff v).hasFDerivAt
  refine ⟨l.toContinuousLinearMap.comp (D.comp J),?_,?_⟩
  · apply (l.toContinuousLinearMap.hasFDerivAt.comp _ (dv.comp _ da)).congr_of_eventuallyEq
    filter_upwards with w
    unfold orbitIn
    rw [hc.axis_adj]
    rfl
  · intro u
    change l (D (B.equivFun.symm (B.equivFun u))) = _
    rw [B.equivFun.symm_apply_apply]
    rfl

def groupFrame (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    GroupFrame G Z n := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨axisChart H e B,hc.identityChart,axis_center H e B,?_,hc.axis_mult B,
    hc.axis_inv B,B,hc.axis_orbit B⟩
  intro g w hw hg
  exact axis_output B ((GroupAt.const H g w).mul (hc.axis_input B differentiableAt_id hw) hc) hg

theorem groupFrame_adj (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z)
    (g : G) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (hc.groupFrame B).Ad g = (adjointAt H e g).toLinearMap :=
  hc.axis_adj B g

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
