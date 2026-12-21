module
public import NonlinearBKNMorphism.Geometry.Vertical.Pullback

/-!
# The pullback Hermitian metric

Both the independence of lifts in the metric and compatibility with the
pullback connection are proved in a local frame. Complex conjugation
is needed for the second argument of the metric.
-/
@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical

variable {A B ι : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {C : Chart A} {D : Horizontal C} (R : D.RealStructure)

theorem Horizontal.RealStructure.bar_mul (a : A) (X : Fields A) :
    R.bar (a • X) = R.conj a • R.bar X := by
  ext b
  obtain ⟨c,rfl⟩ := R.conj.surjective b
  rw [R.action, smul_apply, smul_apply, R.action, smul_eq_mul, smul_eq_mul, map_mul]

namespace SectionChart
variable {R} (P : SectionChart C B ι) (g : Horizontal.RelativeForm R)

def pullMetric (w u : ι → B) : B := P.r (g.hermitian (P.extend w) (P.extend u))

variable [Fintype ι]

theorem restrict_metric_zero_left (W U : C.V) (hw : P.restrict W = 0) :
    P.r (g.hermitian W U) = 0 := by
  apply P.vanish_induction (Q := fun Y => P.r (g.hermitian Y U) = 0) _ _ _ W hw
  · simp [Horizontal.RelativeForm.hermitian]
  · intro X Y hx hy
    rw [g.hermitian_add_left, map_add, hx, hy, add_zero]
  · intro a Y ha
    simp only [Horizontal.RelativeForm.hermitian, Submodule.coe_smul_of_tower,
      map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, ha, zero_mul, smul_zero]

theorem restrict_metric_zero_right (hc : ∀ a, P.r a = 0 → P.r (R.conj a) = 0)
    (W U : C.V) (hu : P.restrict U = 0) :
    P.r (g.hermitian W U) = 0 := by
  apply P.vanish_induction (Q := fun Y => P.r (g.hermitian W Y) = 0) _ _ _ U hu
  · simp [Horizontal.RelativeForm.hermitian]
  · intro X Y hx hy
    rw [g.hermitian_add_right, map_add, hx, hy, add_zero]
  · intro a Y ha
    simp only [Horizontal.RelativeForm.hermitian, Submodule.coe_smul_of_tower, R.bar_mul,
      map_smul, smul_eq_mul, map_mul, hc a ha, zero_mul, smul_zero]

/-- Agreement with the restricted metric for any two lifts. -/
theorem pullMetric_eq (hc : ∀ a, P.r a = 0 → P.r (R.conj a) = 0)
    (W U : C.V) :
    P.pullMetric g (P.restrict W) (P.restrict U) = P.r (g.hermitian W U) := by
  let X := P.extend (P.restrict W)
  let Y := P.extend (P.restrict U)
  have hx := P.restrict_metric_zero_left g (X - W) Y (by simp [X])
  have hy := P.restrict_metric_zero_right g hc W (Y - U) (by simp [Y])
  calc
    _ = P.r (g.hermitian ((X - W) + W) Y) := by rw [sub_add_cancel]; rfl
    _ = P.r (g.hermitian W Y) := by rw [g.hermitian_add_left, map_add, hx, zero_add]
    _ = P.r (g.hermitian W ((Y - U) + U)) := by rw [sub_add_cancel]
    _ = _ := by rw [g.hermitian_add_right, map_add, hy, zero_add]

variable (F : D.FiberConnection)

/-- Corollary 2.21(i). No holomorphicity of the section is required. -/
theorem pullback_hermitian (hs : g.Symplectic) (hf : g.FiberCompatible F)
    (hc : ∀ a, P.r a = 0 → P.r (R.conj a) = 0)
    (v vbar : Fields B) (hv : R.bar (P.L v) = P.L vbar) (w u : ι → B) :
    v (P.pullMetric g w u) = P.pullMetric g (P.pullback F v w) u +
      P.pullMetric g w (P.pullback F vbar u) := by
  have h := congrArg P.r
    (g.vert_conn_metric F hs hf (P.L v) (P.extend w) (P.extend u))
  rw [P.chain, map_add, hv, ← P.pullMetric_eq g hc (D.connection F (P.L v) _) (P.extend u),
    ← P.pullMetric_eq g hc (P.extend w) (D.connection F (P.L vbar) _),
    restrict_extend, restrict_extend] at h
  exact h

/-- Corollary 2.21(ii). In a holomorphic frame the Chern conditions are
compatibility with the pulled-back metric and componentwise ∂̄. -/
theorem pullback_chern (hs : g.Symplectic) (hf : g.FiberCompatible F)
    (hd : D.FiberDolbeault F) (hc : ∀ a, P.r a = 0 → P.r (R.conj a) = 0)
    (bar : Fields B → Fields B) (real : ∀ v, R.bar (P.L v) = P.L (bar v))
    (anti : Submodule B (Fields B)) (hu : ∀ v ∈ anti, P.L v ∈ C.anti)
    (z : ι → A) (hol : ∀ i X, X ∈ C.anti → X (z i) = 0)
    (frame : ∀ W : C.V, ∀ i, P.frame W i = W.val (z i)) :
    (∀ v w u, v (P.pullMetric g w u) = P.pullMetric g (P.pullback F v w) u +
      P.pullMetric g w (P.pullback F (bar v) u)) ∧
    (∀ v ∈ anti, ∀ w, P.pullback F v w = fun i => v (w i)) :=
  ⟨fun v => P.pullback_hermitian g F hs hf hc v _ (real v),
    fun v hv => P.pullback_dbar_holomorphic F hd z hol frame v (hu v hv)⟩

end SectionChart
end NonlinearBKNMorphism.Vertical
