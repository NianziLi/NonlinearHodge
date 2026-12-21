import NonlinearBKNMorphism.Geometry.Correspondence.FieldTransport

/-!
# Recovering actual vector fields on a covered region

No compatibility is required of arbitrary elements of the ambient
Lie algebra. For related fields the recovered values agree with the
intrinsic field, independently of which patch was chosen. This gives
a real linear realization for all horizontal and vertical generators
and identifies the relevant brackets as actual manifold brackets.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

open VectorField Set Global
open scoped Manifold

variable {ι : Type v} {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace X] [ChartedSpace M X]

private def original (A : fields U ι) : B := A.property.choose

private theorem projectable_symbol [Nontrivial F] (i : ι) (hx : x ∈ U) (a b : B)
    (Z : ι → functions U) :
    original (projectable a b Z) = a := by
  let A := projectable a b Z
  have h := A.property
  have e : op a b Z = op h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose :=
    h.choose_spec.choose_spec.choose_spec
  exact (unique i hx e).1.symm

variable [Nontrivial F]

def realSymbol (i : ι) (hx : x ∈ U) : fields U ι →ₗ[ℝ] B where
  toFun := original
  map_add' A D := by
    obtain ⟨a,b,Z,hA⟩ := A.property
    obtain ⟨c,d,W,hD⟩ := D.property
    have ha : A = projectable a b Z := Subtype.ext hA
    have hd : D = projectable c d W := Subtype.ext hD
    rw [ha,hd,projectable_add,projectable_symbol i hx,projectable_symbol i hx,projectable_symbol i hx]
  map_smul' r A := by
    obtain ⟨a,b,Z,hA⟩ := A.property
    have ha : A = projectable a b Z := Subtype.ext hA
    rw [ha,projectable_smul,projectable_symbol i hx,projectable_symbol i hx]
    rfl

namespace ChartFamily

variable (c : ChartFamily M X U ι)

def Covers (p : X) := ∃ i t, t ∈ U ∧ c.p i t = p

omit [Nontrivial F] in
theorem covers (i : ι) {t : B × F} (ht : t ∈ U) : c.Covers (c.p i t) :=
  ⟨i,t,ht,rfl⟩

omit [Nontrivial F] in
theorem covers_open : IsOpen {p | c.Covers p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨i,t,ht,rfl⟩
  have hs := c.mem i ht
  have hq : (U : Set (B × F)) ∈ 𝓝 ((c.p i).symm (c.p i t)) := by
    rw [(c.p i).left_inv hs]
    exact U.isOpen.mem_nhds ht
  filter_upwards [(c.inverse ht i).continuousAt.preimage_mem_nhds hq,
    (c.p i).open_target.mem_nhds ((c.p i).map_source hs)] with y hy h
  exact ⟨i,_,hy,(c.p i).right_inv h⟩

def recoverAt (i : ι) (ht : x ∈ U) (p : X) : fields U ι →ₗ[ℝ] M := by
  classical
  by_cases h : c.Covers p
  · let j := h.choose
    let t := h.choose_spec.choose
    exact {
      toFun A := D (B × F) M (c.p j) t (realSymbol i ht A,(parts A j).val t)
      map_add' A D' := by
        rw [map_add]
        exact map_add (D (B × F) M (c.p j) t)
          (realSymbol i ht A,(parts A j).val t) (realSymbol i ht D',(parts D' j).val t)
      map_smul' r A := by
        rw [map_smul]
        exact map_smul (D (B × F) M (c.p j) t) r (realSymbol i ht A,(parts A j).val t) }
  · exact 0

def recover (i : ι) (ht : x ∈ U) : fields U ι →ₗ[ℝ] ((y : X) → TangentSpace 𝓘(ℝ,M) y) where
  toFun A y := c.recoverAt i ht y A
  map_add' _ _ := funext fun y => map_add (c.recoverAt i ht y) _ _
  map_smul' _ _ := funext fun y => map_smul (c.recoverAt i ht y) _ _

variable {c} {a b : B} {Z W : ι → functions U}
    {R T : (y : X) → TangentSpace 𝓘(ℝ,M) y} {p : X}

theorem Related.recovered (h : c.Related R a Z) (i : ι) (ht : x ∈ U) (hp : c.Covers p) :
    c.recover i ht (projectable a b Z) p = R p := by
  change c.recoverAt i ht p (projectable a b Z) = _
  rw [recoverAt,dite_eq_left hp]
  let j := hp.choose
  let t := hp.choose_spec.choose
  have he : t ∈ U ∧ c.p j t = p := hp.choose_spec.choose_spec
  change D (B × F) M (c.p j) t
    (original (projectable a b Z),(parts (projectable a b Z) j).val t) = _
  rw [projectable_symbol i ht,parts_projectable,h j t he.1,he.2]

theorem Related.germ (h : c.Related R a Z) (i : ι) (ht : x ∈ U) (hp : c.Covers p) :
    c.recover i ht (projectable a b Z) =ᶠ[𝓝 p] R :=
  (c.covers_open.eventually_mem hp).mono fun _ hy => h.recovered i ht hy

theorem Related.bracket_recovered [IsManifold 𝓘(ℝ,M) ∞ X] [CompleteSpace M]
    [CompleteSpace (B × F)] (h : c.Related R a Z) (h' : c.Related T b W)
    (i : ι) (ht : x ∈ U) (hp : c.Covers p) :
    let ρ := c.recover i ht
    ρ ⁅projectable a 0 Z,projectable b 0 W⁆ p = mlieBracket 𝓘(ℝ,M)
      (ρ (projectable a 0 Z)) (ρ (projectable b 0 W)) p := by
  dsimp only
  rw [bracket_lie]
  exact ((h.lie h').recovered (b := 0) i ht hp).trans
    ((h.germ i ht hp).mlieBracket_vectorField_eq (h'.germ i ht hp)).symm

end ChartFamily

end NonlinearBKNMorphism.Coupling.LocalField
