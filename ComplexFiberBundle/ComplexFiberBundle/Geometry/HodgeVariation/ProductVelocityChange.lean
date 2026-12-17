import ComplexFiberBundle.Geometry.HodgeVariation.ProductVelocityGerm

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C C' : GeometricChart plots} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}
    {r r' : S}
    (k : ProductGerm H T C a B b r) (k' : ProductGerm H T C' a' B' b' r')

theorem transition_inverse (hr : ParamStable plots) (hc : C.c a = C'.c a') :
    Function.LeftInverse (fderiv ℂ (C'.transition C) a'.val)
      (fderiv ℂ (C.transition C') a.val) := by
  have hx : a.val ∈ C.overlap C' := ⟨a,⟨a',hc.symm⟩,rfl⟩
  have h := (C'.differentiableAt_transition C hr (C.transition_mem C' hx)).hasFDerivAt.comp
    a.val (C.differentiableAt_transition C' hr hx).hasFDerivAt
  rw [C.transition_apply C' a a' hc] at h
  have e : id =ᶠ[𝓝 a.val] C'.transition C ∘ C.transition C' :=
    ((C.open_overlap C').eventually_mem hx).mono fun _ hy => (C.transition_inv C' hy).symm
  have hd := (h.congr_of_eventuallyEq e).unique (hasFDerivAt_id _)
  exact fun v => DFunLike.congr_fun hd v

def sourceTransition (hr : ParamStable plots) (hc : C.c a = C'.c a') :
    Coord C.D.dim ≃L[ℂ] Coord C'.D.dim :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℂ (C.transition C') a.val)
    (fderiv ℂ (C'.transition C) a'.val) (transition_inverse hr hc)
    (transition_inverse hr hc.symm)

include k k' in
theorem velocity_mem (hc : C.c a = C'.c a') (v : ↥(verticalTangent B s b)) :
    fderiv ℂ (B.transition B') b.val v.val ∈ verticalTangent B' s b' := by
  have hx : (B.c b).1 = s := by
    change (chartPoint B b).val.1 = s
    rw [← k.center]
    exact (T.τ ⟨(H (C.c a)).val,k.mem⟩).2.property
  obtain ⟨F,hF,hp⟩ := tangent_transition B B' b b' (k.same_center k' hc) hx
  change fderiv ℂ (projectionIn B' s) b'.val _ = 0
  rw [← hF,hp]
  exact v.property

/-- The actual de Rham fiber tangent is transported complex linearly,
using the derivative of the ambient quotient transition. -/
def fiberTransition (k : ProductGerm H T C a B b r) (k' : ProductGerm H T C' a' B' b' r')
    (hc : C.c a = C'.c a') :
    ↥(verticalTangent B s b) ≃ₗ[ℂ] ↥(verticalTangent B' s b') where
  toFun v := ⟨_, k.velocity_mem k' hc v⟩
  invFun v := ⟨_, k'.velocity_mem k hc.symm v⟩
  left_inv v := Subtype.ext (transition_inverse (classifying_stable L _) (k.same_center k' hc) v.val)
  right_inv v := Subtype.ext (transition_inverse (classifying_stable L _) (k'.same_center k hc.symm) v.val)
  map_add' v w := Subtype.ext (map_add (fderiv ℂ (B.transition B') b.val) v.val w.val)
  map_smul' z v := Subtype.ext (map_smul (fderiv ℂ (B.transition B') b.val) z v.val)

theorem fiberTransition_apply (hc : C.c a = C'.c a') (v : ↥(verticalTangent B s b)) :
    (k.fiberTransition k' hc v).val = fderiv ℂ (B.transition B') b.val v.val := rfl

/-- The complex-linear component of the real comparison differential,
with the normalization used in the twisted Simpson formula. -/
def complexComponent (v : Coord C.D.dim) : ↥(verticalTangent B s b) :=
  (1 / Real.sqrt 2 : ℝ) •
    ((k.E v).2 - Complex.I • ((k.E (Complex.I • v)).2 : ↥(verticalTangent B s b)))

theorem normal_change {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (F : V ≃ₗ[ℂ] W) (x y : V) :
    (1 / Real.sqrt 2 : ℝ) • (F x - Complex.I • F y) =
      F ((1 / Real.sqrt 2 : ℝ) • (x - Complex.I • y)) := by
  have h : F ((1 / Real.sqrt 2 : ℝ) • (x - Complex.I • y)) =
      (1 / Real.sqrt 2 : ℝ) • F (x - Complex.I • y) :=
    (F.restrictScalars ℝ).map_smul _ _
  rw [h,map_sub,map_smul]

theorem complexComponent_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (v : Coord C.D.dim) :
    k'.complexComponent (sourceTransition hr hc v) =
      k.fiberTransition k' hc (k.complexComponent v) := by
  have he (w : Coord C.D.dim) :
      ((k'.E (sourceTransition hr hc w)).2 : ↥(verticalTangent B' s b')) =
        k.fiberTransition k' hc (k.E w).2 :=
    Subtype.ext (k.velocity_change k' hr hc w)
  unfold complexComponent
  rw [← map_smul (sourceTransition hr hc) Complex.I,he,he]
  exact normal_change (k.fiberTransition k' hc) (k.E v).2 (k.E (Complex.I • v)).2

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
