import NonlinearBKNMorphism.Geometry.HarmonicMetric.TransportFields
import NonlinearBKNMorphism.Geometry.HarmonicMetric.HiggsProjection

/-!
# The Higgs equations after centering and unitarizing

The initial Higgs field is holomorphic in the total space, in coordinates
where the Dolbeault lift has zero vertical coefficient. The change of
coordinates only needs to be smooth over the base. Real commutator
naturality and projection to type (0,1) yield the equations in the
resulting nonholomorphic total chart.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace NonlinearBKNMorphism.HarmonicMetric.Gauge

set_option maxHeartbeats 900000

universe u
variable {B E : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℝ E] {U : Set B} (F : Gauge U E) (σ : B → E)
  (ho : IsOpen U) (hσ : ∀ t ∈ U, ContDiffAt ℝ ∞ σ t)
  {x : B × E} (hx : x.1 ∈ U)


variable (T : FieldForm B E) (hT : ∀ v, DifferentiableAt ℂ (T v) x)

include hσ hx hT in
theorem mixed_deriv (v w : B) :
    (base (F.verticalField σ T w) v +
      vbracket (F.horizontal σ v) (F.verticalField σ T w)) (F.forward σ x) =
        F.map x.1 (fderiv ℂ (T w) x (v,0)) := by
  have h := F.deriv_commutator σ hσ hx v 0
    (differentiableAt_const (0:E)) ((hT w).restrictScalars ℝ)
  simp only [fderiv_fun_const,Pi.zero_apply,zero_apply,sub_zero,
    (hT w).fderiv_restrictScalars ℝ] at h
  have split (e : E) (A : (B × E) →L[ℝ] E) : A (v,e) = A (v,0) + A (0,e) := by
    rw [← map_add]
    simp
  rw [split] at h
  simp only [base,horizontal,verticalField,vbracket,act,Pi.add_apply,Pi.sub_apply]
  rw [← add_sub_assoc]
  exact h

include hσ hx hT in
theorem mixed_vanish (v w : B) :
    let y := F.forward σ x
    let H := F.horizontal σ
    let Z := F.verticalField σ T
    (base (Z w) v + vbracket (H v) (Z w)) y +
      Complex.I • (base (Z w) (Complex.I • v) + vbracket (H (Complex.I • v)) (Z w)) y = 0 := by
  dsimp only
  rw [F.mixed_deriv σ hσ hx T hT, F.mixed_deriv σ hσ hx T hT,
    show (Complex.I • v,(0:E)) = Complex.I • (v,(0:E)) by simp, map_smul,
    map_smul,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]

include hσ hx hT in
theorem vertical_commute
    (hc : ∀ v w, fderiv ℂ (T w) x (0,T v x) - fderiv ℂ (T v) x (0,T w x) = 0)
    (v w : B) :
    vbracket (F.verticalField σ T v) (F.verticalField σ T w) (F.forward σ x) = 0 := by
  have h := F.deriv_commutator σ hσ hx 0 0
    ((hT v).restrictScalars ℝ) ((hT w).restrictScalars ℝ)
  rw [(hT v).fderiv_restrictScalars ℝ,(hT w).fderiv_restrictScalars ℝ] at h
  exact h.trans ((congrArg (F.map x.1) (hc v w)).trans (map_zero _))

include hσ ho hx hT in
theorem higgs_equations
    (hc : ∀ v w, fderiv ℂ (T w) x (0,T v x) - fderiv ℂ (T v) x (0,T w x) = 0) :
    let y := F.forward σ x
    let G := part01 (F.horizontal σ)
    let Z := F.verticalField σ T
    (∀ v w, (dbar (G w) v - dbar (G v) w + vbracket (G v) (G w)) y = 0) ∧
    (∀ v w, (dbar (Z w) v + vbracket (G v) (Z w)) y = 0) ∧
    (∀ v w, vbracket (Z v) (Z w) y = 0) := by
  have h (v : B) : DifferentiableAt ℝ (F.horizontal σ v) (F.forward σ x) :=
    F.transport_diff σ hσ hx v (differentiableAt_const (0:E))
  exact ⟨curvature_part01 h
    (fun v => F.transport_complex σ ho hσ hx v (differentiableAt_const (0:E)))
    (F.flat_horizontal σ hσ hx),
    mixed_part01 h (fun v => F.transport_complex σ ho hσ hx 0 (hT v))
      (F.mixed_vanish σ hσ hx T hT),F.vertical_commute σ hσ hx T hT hc⟩

end NonlinearBKNMorphism.HarmonicMetric.Gauge
