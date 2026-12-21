import NonlinearBKNMorphism.Geometry.HodgeVariation.HarmonicPeriodPotentials
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped ContinuousMap unitInterval ContDiff Manifold
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {S : Type*} [TopologicalSpace S]

/-- Real characters of the ordinary fundamental group. -/
abbrev SurfaceCharacters (s : S) := Additive (FundamentalGroup S s) →+ ℝ

/-- Descend a real period to homotopy classes. Mathlib uses the
multiplication order opposite to traversal, which reverses the sum. -/
def characterOfPeriod {s : S} (v : ↥(realPeriodSpace s)) : SurfaceCharacters s := by
  let F : Path.Homotopic.Quotient s s → ℝ :=
    Quotient.lift (s := Path.Homotopic.setoid s s) v.val v.property.1
  refine AddMonoidHom.mk' (fun p => F (FundamentalGroup.toPath p.toMul)) ?_
  intro a b
  change F (b.toMul.toPath.trans a.toMul.toPath) = F a.toMul.toPath + F b.toMul.toPath
  generalize a.toMul.toPath = u
  generalize b.toMul.toPath = w
  induction u using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction w using Path.Homotopic.Quotient.ind with
    | mk q => exact (v.property.2 q p).trans (add_comm _ _)

def periodOfCharacter {s : S} (χ : SurfaceCharacters s) : ↥(realPeriodSpace s) := by
  let L := fun p : Path s s =>
    Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  refine ⟨fun p => χ (L p),?_,?_⟩
  · intro p q h
    exact congrArg (fun c => χ (Additive.ofMul (FundamentalGroup.fromPath c)))
      (Path.Homotopic.Quotient.eq.mpr h)
  · intro p q
    exact (map_add χ (L q) (L p)).trans (add_comm _ _)

/-- The period space used by the family and the fundamental group
character space agree as real vector spaces. -/
def periodCharacterEquiv (s : S) :
    ↥(realPeriodSpace s) ≃ₗ[ℝ] SurfaceCharacters s where
  toFun := characterOfPeriod
  invFun := periodOfCharacter
  left_inv := fun _ => rfl
  right_inv χ := by
    apply AddMonoidHom.ext
    intro a
    change (Quotient.lift (s := Path.Homotopic.setoid s s)
      (periodOfCharacter χ).val (periodOfCharacter χ).property.1) a.toMul.toPath =
        χ (Additive.ofMul (FundamentalGroup.fromPath a.toMul.toPath))
    generalize a.toMul.toPath = u
    induction u using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  map_add' u v := by
    apply AddMonoidHom.ext
    intro a
    change characterOfPeriod (u + v) (Additive.ofMul (FundamentalGroup.fromPath a.toMul.toPath)) =
      (characterOfPeriod u + characterOfPeriod v) (Additive.ofMul (FundamentalGroup.fromPath a.toMul.toPath))
    generalize a.toMul.toPath = c
    induction c using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  map_smul' a u := by
    apply AddMonoidHom.ext
    intro b
    change characterOfPeriod (a • u) (Additive.ofMul (FundamentalGroup.fromPath b.toMul.toPath)) =
      (a • characterOfPeriod u) (Additive.ofMul (FundamentalGroup.fromPath b.toMul.toPath))
    generalize b.toMul.toPath = c
    induction c using Path.Homotopic.Quotient.ind with
    | mk p => rfl

def characterTransport [PathConnectedSpace S] (s y : S) :
    SurfaceCharacters s ≃ₗ[ℝ] SurfaceCharacters y := by
  let e := MulEquiv.toAdditive (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s y)
  exact {
    toFun := fun χ => χ.comp e.symm.toAddMonoidHom
    invFun := fun χ => χ.comp e.toAddMonoidHom
    left_inv := fun χ => by ext p; exact congrArg χ (e.symm_apply_apply p)
    right_inv := fun χ => by ext p; exact congrArg χ (e.apply_symm_apply p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-- A single base point and the positive dimension of the real character
space suffice for the every-base-point basis used in HasGenus. -/
theorem hasGenusOfCharacterRank [PathConnectedSpace S] (s : S) {g : ℕ} (hg : 0 < g)
    (hr : Module.finrank ℝ (SurfaceCharacters s) = 2*g) : HasGenus S g := by
  refine ⟨inferInstance,fun y => ?_⟩
  have h : Module.finrank ℝ (realPeriodSpace y) = 2*g :=
    (periodCharacterEquiv y).finrank_eq.trans ((characterTransport s y).finrank_eq.symm.trans hr)
  let _ := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ (realPeriodSpace y) by omega)
  let b := Module.finBasisOfFinrankEq ℝ (realPeriodSpace y) h
  refine ⟨fun i => (b i).val,fun i => (b i).property,?_⟩
  intro χ hχ
  let v : ↥(realPeriodSpace y) := ⟨χ,hχ⟩
  have eval (p : Path y y) (c : Fin (2*g) → ℝ) :
      (b.equivFun.symm c).val p = ∑ i, c i * (b i).val p := by
    rw [b.equivFun_symm_apply]
    simp [Finset.sum_apply]
  refine ⟨b.equivFun v,fun p => ?_,?_⟩
  · rw [← eval,b.equivFun.symm_apply_apply]
  · intro c hc
    apply b.equivFun.symm.injective
    rw [b.equivFun.symm_apply_apply]
    apply Subtype.ext
    funext p
    rw [eval]
    exact (hc p).symm

/-- Forget the regularity of the marking isotopy on the closed cylinder.
Only joint continuity of the restriction to the cylinder is used. -/
theorem homotopicOfSmoothCylinder {Z : Type*} [TopologicalSpace Z]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (ℝ × ℝ) S] [ChartedSpace E Z]
    {f g : C(S,Z)} (F : ℝ × S → Z)
    (hF : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ × ℝ))) 𝓘(ℝ, E) ∞
      F {z : ℝ × S | z.1 ∈ Set.Icc (0 : ℝ) 1})
    (h0 : ∀ s, F (0,s) = f s) (h1 : ∀ s, F (1,s) = g s) :
    ContinuousMap.Homotopic f g := by
  let i : I × S → ℝ × S := fun w => (w.1.val,w.2)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact ⟨⟨⟨F ∘ i,hF.continuousOn.comp_continuous hi (fun w => w.1.property)⟩,h0,h1⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
