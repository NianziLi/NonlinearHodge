import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalHiggsDescent
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralSectionExponential

/-!
# First-order comparison for a principal bundle, Lemma 2.35

The derivative of the section minus its horizontal lift lies in the actual
vertical tangent space. Its two type components and the value of the
Higgs field are transported by the same quotient map to the adjoint fiber.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

/-- The complex linear identification along a local section. -/
def iotaSection : verticalSpace D (i.sec s) ≃ₗ[ℂ] adFiber D s :=
  qP D (based D s i)

theorem iotaSection_fundamental (a : G.model) :
    iotaSection D s i (fundamentalEquiv D (i.sec s) a) = adClass D (based D s i) a :=
  qP_fundamental D (based D s i) a

theorem exponential_vertical (a : G.model) :
    mfderiv L J (exponentialSection D s i) (s,0) (0,a) =
      (fundamentalEquiv D (i.sec s) a).val := by
  refine (exponentialSection_velocity D s i 0 a).trans ?_
  exact (congrArg (fun v : TangentSpace J (i.sec s) => v + verticalVelocity D (i.sec s) a)
    (mfderiv B J i.sec s).map_zero).trans
      ((zero_add _).trans (fundamentalEquiv_apply D (i.sec s) a).symm)

/-- Subtracting the horizontal lift from the actual derivative. -/
def sectionVelocity (v : S.model) : verticalSpace D (i.sec s) :=
  ⟨mfderiv B J i.sec s v - chartVelocity D s i v (horizontalPart D Ω s i v).val,by
    have h := (principalSectionDerivative D Ω s i v).trans
      (verticalVelocity_eq D (i.sec s) (sectionForm D Ω s i v))
    exact (congrArg (fun a : E => a ∈ verticalSpace D (i.sec s)) h).mpr (orbit_mem D _ _)⟩

theorem sectionVelocity_fundamental (v : S.model) :
    sectionVelocity D Ω s i v = fundamentalEquiv D (i.sec s) (sectionForm D Ω s i v) :=
  Subtype.ext ((principalSectionDerivative D Ω s i v).trans
    (fundamentalEquiv_apply D (i.sec s) _).symm)

/-- The two type components in the vertical tangent space before taking the quotient. -/
def sectionType (t : Bool) (v : S.model) : verticalSpace D (i.sec s) :=
  let a := sectionVelocity D Ω s i v
  let b := sectionVelocity D Ω s i (Complex.I • v)
  if t then (2 : ℂ)⁻¹ • (a - Complex.I • b) else (2 : ℂ)⁻¹ • (a + Complex.I • b)

theorem sectionType_fundamental (t : Bool) (v : S.model) :
    sectionType D Ω s i t v = fundamentalEquiv D (i.sec s) (formCoefficient D Ω s i t v) := by
  cases t <;> simp only [sectionType,sectionVelocity_fundamental,formCoefficient,splitC,
    Bool.false_eq_true,ite_false,ite_true,coeff10,coeff01,map_add,map_sub,map_smul]

theorem iotaSection_type (t : Bool) (v : S.model) :
    iotaSection D s i (sectionType D Ω s i t v) =
      adClass D (based D s i) (formCoefficient D Ω s i t v) := by
  rw [sectionType_fundamental,iotaSection_fundamental]

/-- The three identities in the adjoint bundle fiber. -/
theorem principal_first_order (T : InvariantHiggs D) (v : S.model) :
    iotaSection D s i (sectionType D Ω s i true v) =
        adClass D (based D s i) (formCoefficient D Ω s i true v) ∧
    iotaSection D s i (sectionType D Ω s i false v) =
        adClass D (based D s i) (formCoefficient D Ω s i false v) ∧
    iotaSection D s i (T.field (i.sec s) v) = toAdForm D T s v :=
  ⟨iotaSection_type D Ω s i true v,iotaSection_type D Ω s i false v,
    qP_field D T (based D s i) v⟩

/-- The section conditions expressed directly in the pullback vertical bundle. -/
def IsHiggsSectionAt (T : InvariantHiggs D) : Prop :=
  ∀ v, sectionType D Ω s i false v = 0 ∧ T.field (i.sec s) v = 0

theorem principal_higgsSection_iff (T : InvariantHiggs D) :
    IsHiggsSectionAt D Ω s i T ↔
      (∀ v, formCoefficient D Ω s i false v = 0) ∧ toAdForm D T s = 0 := by
  have h (v : S.model) :
      (sectionType D Ω s i false v = 0 ∧ T.field (i.sec s) v = 0) ↔
      (formCoefficient D Ω s i false v = 0 ∧ toAdForm D T s v = 0) := by
    rw [sectionType_fundamental,(fundamentalEquiv D (i.sec s)).map_eq_zero_iff,
      ← (principal_first_order D Ω s i T v).2.2,(iotaSection D s i).map_eq_zero_iff]
  exact (forall_congr' h).trans ⟨fun e => ⟨fun v => (e v).1,LinearMap.ext fun v => (e v).2⟩,
    fun ⟨h₁,h₂⟩ v => ⟨h₁ v,by rw [h₂]; rfl⟩⟩

end NonlinearBKNMorphism.ClassicalBundles.Principal
