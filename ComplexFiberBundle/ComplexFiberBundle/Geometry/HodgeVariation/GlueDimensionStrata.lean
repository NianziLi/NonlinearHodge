import ComplexFiberBundle.Geometry.HodgeVariation.CurveDimensionStrata

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f)

namespace Strata
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Evaluate a family of maps on its corresponding level sets. -/
def assemble (D : X → ℕ) (h : ∀ d, {x : X // D x = d} → Z) (x : X) :=
  h (D x) ⟨x,rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem assemble_eq (D : X → ℕ) (h : ∀ d, {x : X // D x = d} → Z)
    (d : ℕ) (x : {x : X // D x = d}) : assemble D h x.val = h d x := by
  rcases x with ⟨x,rfl⟩
  rfl

theorem continuous_assemble {D : X → ℕ} (hD : IsLocallyConstant D)
    (h : ∀ d, {x : X // D x = d} → Z) (hc : ∀ d, Continuous (h d)) :
    Continuous (assemble D h) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ho : IsOpen {z : X | D z = D x} := (hD.isClopen_fiber (D x)).isOpen
  let V := h (D x) ⁻¹' U
  have op : IsOpen (Subtype.val '' V) :=
    (ho.isOpenMap_subtype_val) _ (hU.preimage (hc _))
  apply mem_of_superset (op.mem_nhds (show x ∈ Subtype.val '' V from ⟨⟨x,rfl⟩,hx,rfl⟩))
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_preimage,assemble_eq D h (D x) y]
  exact hy

/-- Glue homeomorphisms of the clopen dimension strata without choosing
any order or enumeration of the connected components. -/
theorem glue_homeomorph {D : X → ℕ} {E : Z → ℕ}
    (hD : IsLocallyConstant D) (hE : IsLocallyConstant E)
    (e : ∀ d, {x : X // D x = d} ≃ₜ {z : Z // E z = d}) :
    ∃ g : X ≃ₜ Z, ∀ d (x : {x : X // D x = d}), g x.val = (e d x).val := by
  let f := fun d x => (e d x).val
  let r := fun d z => ((e d).symm z).val
  have left : Function.LeftInverse (assemble E r) (assemble D f) := by
    intro x
    change assemble E r (e (D x) ⟨x,rfl⟩).val = x
    rw [assemble_eq E r (D x) (e (D x) ⟨x,rfl⟩)]
    exact congrArg Subtype.val ((e (D x)).symm_apply_apply ⟨x,rfl⟩)
  have right : Function.RightInverse (assemble E r) (assemble D f) := by
    intro z
    change assemble D f ((e (E z)).symm ⟨z,rfl⟩).val = z
    rw [assemble_eq D f (E z) ((e (E z)).symm ⟨z,rfl⟩)]
    exact congrArg Subtype.val ((e (E z)).apply_symm_apply ⟨z,rfl⟩)
  let g : X ≃ₜ Z :=
    { toFun := assemble D f
      invFun := assemble E r
      left_inv := left
      right_inv := right
      continuous_toFun := continuous_assemble hD f fun d =>
        continuous_subtype_val.comp (e d).continuous
      continuous_invFun := continuous_assemble hE r fun d =>
        continuous_subtype_val.comp (e d).symm.continuous }
  exact ⟨g,assemble_eq D f⟩

end Strata

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
