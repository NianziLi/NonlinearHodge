import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHodgeSplit
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B G E Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (D : HilbertDeformation (𝕜 := ℂ) G E Y) (C : B →L[ℂ] Y)

/-- The horizontal displacement solving the inhomogeneous normal equation. -/
def displacement : B →L[ℂ] E :=
  D.Normal.subtypeL.comp (D.normalResidual.symm.toContinuousLinearMap.comp C)

omit [CompleteSpace G] [CompleteSpace B] in
theorem displacement_eq (b : B) : D.residual (displacement D C b) = C b :=
  D.normalResidual.apply_symm_apply (C b)

/-- Constant splitting of the full tangent into vertical gauge, base,
vertical harmonic representatives and the normal complement. -/
def splitting : (G × ((B × D.Harmonic) × D.Normal)) ≃L[ℂ] (B × E) where
  toFun p := (p.2.1.1, D.coordinates (p.1,(p.2.1.2,p.2.2)) - displacement D C p.2.1.1)
  invFun q :=
    let t := D.coordinates.symm (q.2 + displacement D C q.1)
    (t.1,((q.1,t.2.1),t.2.2))
  map_add' p q := by
    dsimp only [Prod.fst_add,Prod.snd_add]
    rw [show (p.1 + q.1,(p.2.1.2 + q.2.1.2,p.2.2 + q.2.2)) =
      (p.1,(p.2.1.2,p.2.2)) + (q.1,(q.2.1.2,q.2.2)) from rfl,map_add,map_add]
    refine Prod.ext rfl ?_
    exact add_sub_add_comm _ _ _ _
  map_smul' z p := by
    refine Prod.ext rfl ?_
    change D.coordinates (z • (p.1,(p.2.1.2,p.2.2))) - displacement D C (z • p.2.1.1) =
      z • (D.coordinates (p.1,(p.2.1.2,p.2.2)) - displacement D C p.2.1.1)
    rw [map_smul,map_smul,smul_sub]
  left_inv p := by simp
  right_inv q := by
    change (q.1,D.coordinates (D.coordinates.symm (q.2 + displacement D C q.1)) -
      displacement D C q.1) = q
    rw [ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel_right]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def preSlice : ((B × D.Harmonic) × D.Normal) →L[ℂ] B × E :=
  (splitting D C).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ G ((B × D.Harmonic) × D.Normal))

omit [CompleteSpace B] in
theorem preSlice_apply (p : (B × D.Harmonic) × D.Normal) :
    preSlice D C p = (p.1.1, (D.harmonicInclusion p.1.2 + (p.2 : E)) - displacement D C p.1.1) := by
  change (_,D.coordinates (0,(p.1.2,p.2)) - _) = _
  rw [D.coordinates_apply,map_zero,zero_add]
  rfl

omit [CompleteSpace B] in
theorem normal_derivative (p : (B × D.Harmonic) × D.Normal) :
    C (preSlice D C p).1 + D.residual (preSlice D C p).2 = D.normalResidual p.2 := by
  have hz : D.residual (D.harmonicInclusion p.1.2) = 0 := p.1.2.val.property
  rw [preSlice_apply]
  simp only [map_sub,map_add,hz,zero_add,displacement_eq,D.normalResidual_apply]
  abel

def vertical (A : G × (B × E) → E) (p : G × (B × E)) : B × E :=
  (p.2.1,A p)

def verticalDerivative : G × (B × E) →L[ℂ] B × E :=
  ((ContinuousLinearMap.fst ℂ B E).comp (ContinuousLinearMap.snd ℂ G (B × E))).prod
    (D.gauge.coprod (ContinuousLinearMap.snd ℂ B E))

omit [CompleteSpace B] in
theorem verticalDerivative_apply (p : G × ((B × D.Harmonic) × D.Normal)) :
    verticalDerivative (B := B) D (p.1,preSlice D C p.2) = splitting D C p := by
  change ((preSlice D C p.2).1,D.gauge p.1 + (preSlice D C p.2).2) =
    (p.2.1.1,D.coordinates (p.1,(p.2.1.2,p.2.2)) - displacement D C p.2.1.1)
  rw [preSlice_apply,D.coordinates_apply]
  refine Prod.ext rfl ?_
  dsimp only
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
