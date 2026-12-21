import NonlinearBKNMorphism.Geometry.Correspondence.ChernShiftLift

/-!
# Harmonicity of a modeled fiber metric on a flat bundle

The shifted Chern connection is compared with the unshifted one by
equality of actual horizontal lifts. Flatness is tested in local parallel
coordinates. Integrability is tested by the three vertical brackets of
the Simpson pair. No vanishing is assumed in the comparison.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift.Fiber

universe u

variable {S X Y : ComplexManifold.{u}} {F : FlatBundle S X Y}
  {m : ModelForm Y} {g : FiberForm F}
  {a : UnitaryAtlas F m g} {b U : Coefficient S X}

/-- The adjoint sign convention cancels the real part of the Higgs field. -/
theorem theta_sum (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    theta F b x v + conjugateTheta b x v = Complex.I • b x v := by
  unfold theta conjugateTheta
  rw [lift_difference,← sub_eq_add_neg,← smul_sub,one_div,
    show ∀ u w : X.model, u + w - (u - w) = w + w from by intros; abel,
    ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul]

theorem total_eq (hb : projects a b) (hu : IsHiggsChern a b U)
    (x : X.carrier) (v : S.model) :
    U x v + theta F b x v + conjugateTheta b x v = F.horizontal x v := by
  rw [unshifted_unique hb hu,unshifted_apply,add_assoc,theta_sum,sub_add_cancel]

theorem partial_eq (hb : projects a b) (hu : IsHiggsChern a b U)
    (x : X.carrier) (v : S.model) :
    Simpson.part10 (fun w => U x w) v + theta F b x v = F.horizontal x v := by
  have hs : Simpson.part10 (fun w => U x w) v + Simpson.part01 (fun w => U x w) v =
      U x v := by
    simp only [Simpson.part10,Simpson.part01,← smul_add]
    rw [show ∀ u w : X.model, u - w + (u + w) = u + u from by intros; abel,
      ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul]
  rw [hu.2.1,dolbeaultCorrection] at hs
  rw [← total_eq hb hu x v,← hs]
  abel

/-- The shifted Chern partial is the unshifted partial minus theta.
Both partials may be specified by their defining Chern properties. -/
theorem shifted_partial_eq (hb : projects a b) (hu : IsHiggsChern a b U)
    {C : Coefficient S X} (hc : IsChern a C)
    (x : X.carrier) (v : S.model) :
    C x v = Simpson.part10 (fun w => U x w) v - theta F b x v := by
  rw [chern_unique a hc (projects_chern a hb)]
  have h : F.horizontal x v - chernLift F b x v = (2 : ℂ) • theta F b x v := by
    unfold theta
    rw [one_div,smul_smul,mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul]
  rw [two_smul,← partial_eq hb hu] at h
  rw [← sub_sub_cancel (Simpson.part10 (fun w => U x w) v + theta F b x v)
    (chernLift F b x v),h]
  abel

theorem simpson_eq (hb : projects a b) (hu : IsHiggsChern a b U)
    {C : Coefficient S X} (hc : IsChern a C)
    (x : X.carrier) (v : S.model) :
    C x v + (2 : ℂ) • theta F b x v =
      Simpson.part10 (fun w => U x w) v + theta F b x v ∧
    Simpson.part01 (fun w => U x w) v + conjugateTheta b x v = 0 := by
  rw [shifted_partial_eq hb hu hc,hu.2.1,dolbeaultCorrection,two_smul]
  constructor <;> abel

/-- Flatness of the sum, expressed by local holomorphic parallel charts. -/
def FlatTotal (F : FlatBundle S X Y) (b U : Coefficient S X) : Prop :=
  ∃ D : X.carrier → S.model →L[ℂ] X.model,
    (∀ x v, D x v = U x v + theta F b x v + conjugateTheta b x v) ∧
    (∀ x v, dProj F x (D x v) = v) ∧
    ∀ x : X.carrier, ∃ e : OpenPartialHomeomorph X.carrier (S.carrier × Y.carrier),
      x ∈ e.source ∧ ParallelChart S X Y F.proj D e

theorem flat_total (hb : projects a b) (hu : IsHiggsChern a b U) :
    FlatTotal F b U :=
  ⟨F.horizontal,fun x v => (total_eq hb hu x v).symm,F.splitting,F.localProducts⟩

/-- Flatness and the (2,0), (1,1), (0,2) equations on the given bundle. -/
def Harmonic (F : FlatBundle S X Y) (b U : Coefficient S X) : Prop :=
  FlatTotal F b U ∧
  ∀ x u v, (curvatureTensor F b x u v).1 = 0 ∧
    (curvatureTensor F b x u v).2.1 = 0 ∧ (curvatureTensor F b x u v).2.2 = 0

/-- Compare with the first paper's harmonicity at the very same metric.
This holds for every coefficient supplied by the chosen real bundle. -/
theorem harmonic_iff (valid : Applicable a) (hb : projects a b) (hu : IsHiggsChern a b U) :
    isHarmonic F m g a valid ↔ Harmonic F b U := by
  change curvatureTensor F (simpsonCoefficient a valid) = 0 ↔ _
  rw [projection_unique a (simpsonCoefficient_projects a valid) hb]
  constructor
  · intro h
    refine ⟨flat_total hb hu,?_⟩
    intro x u v
    rw [h]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨_,h⟩
    funext x u v
    obtain ⟨h20,h11,h02⟩ := h x u v
    exact Prod.ext h20 (Prod.ext h11 h02)

/-- No Chern lift or representative has to be supplied separately. -/
theorem harmonic_iff_unique (a : UnitaryAtlas F m g) (valid : Applicable a) :
    isHarmonic F m g a valid ↔ ∃! U,
      IsHiggsChern a (simpsonCoefficient a valid) U ∧
      Harmonic F (simpsonCoefficient a valid) U := by
  have hb := simpsonCoefficient_projects a valid
  constructor
  · intro h
    have hu := unshifted_chern hb
    exact ⟨_,⟨hu,(harmonic_iff valid hb hu).mp h⟩,fun _ h' => unshifted_unique hb h'.1⟩
  · rintro ⟨U,⟨hu,h⟩,_⟩
    exact (harmonic_iff valid hb hu).mpr h

end NonlinearBKNMorphism.HarmonicMetric.ChernShift.Fiber
