import ComplexFiberBundle.Geometry.HodgeVariation.HodgeLocalDiffeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.FoliatedProductReadout

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)




/-- The indicated smooth Dolbeault fiber is the actual preimage
of s in the relative quotient. -/
abbrev Central := {z : Family N J c K k φ α // sourceBase N J c K k φ α z = s}

/-- Move between the fiber as a preimage and the fiber as a
disjoint union of the fixed-curve smooth Higgs quotients. -/
def centerIndex :
    Central N J c K k φ α ≃ FamilyAt N J c K k φ α ⟨s,N.mem⟩ where
  toFun z :=
    let hz : z.val.2.1 = (⟨s,N.mem⟩ : ↥N.domain) := Subtype.ext z.property
    hz ▸ (⟨z.val.1,z.val.2.2⟩ : FamilyAt N J c K k φ α z.val.2.1)
  invFun t := ⟨Marked.insert _ _ K k ⟨s,N.mem⟩ t,rfl⟩
  left_inv := by
    rintro ⟨⟨δ,u,z⟩,he⟩
    have e : u = (⟨s,N.mem⟩ : ↥N.domain) := Subtype.ext he
    subst u
    rfl
  right_inv _ := rfl

/-- Use the actual transport on the fixed marked curve for the
initial value. This constructs the central normalization from the
prescribed map on the original fiber. -/
def centralCharacter
    (Hₛ : Central N J c K k φ α ≃ FiberSpace L (curveCoordinates A) s) :
    Marked.AtBase J c K k (φ ⟨s,N.mem⟩) ≃ FiberSpace L (curveCoordinates A) s :=
  (Marked.fiberUnion J c K k (φ := φ)
    (Y := fun u : ↥N.domain => CurveFiber f u.val) α ⟨s,N.mem⟩).symm.trans
      ((centerIndex N J c K k φ α).symm.trans Hₛ)

variable {Y : Δ → Type*}
    (χ : ∀ δ b, Marked.GoodFiber (ℂ × Z) (J δ b) (c b) K k ≃ Y δ)
    (Hₛ : Central N J c K k φ α ≃ FiberSpace L (curveCoordinates A) s)

abbrev readCharacter :=
  normalizedCharacter J c K k (φ ⟨s,N.mem⟩) (centralCharacter N J c K k φ α Hₛ) χ

omit [TopologicalSpace B] in
theorem character_center (z : Central N J c K k φ α) :
    character J c K k (readCharacter N J c K k φ α χ Hₛ)
      (toJoint N J c K k φ α z.val) = Hₛ z := by
  obtain ⟨t,rfl⟩ := (centerIndex N J c K k φ α).symm.surjective z
  let u : ↥N.domain := ⟨s,N.mem⟩
  let a := Marked.fiberUnion J c K k (φ := φ)
    (Y := fun v : ↥N.domain => CurveFiber f v.val) α u
  change readCharacter N J c K k φ α χ Hₛ (φ u) (a t) = _
  unfold readCharacter
  rw [normalized_center]
  change Hₛ ((centerIndex N J c K k φ α).symm (a.symm (a t))) = _
  rw [a.symm_apply_apply]

omit [TopologicalSpace B] in
/-- The actual comparison on the distinguished fiber, with values
in the de Rham moduli space itself, equals the prescribed Hodge map. -/
theorem comparison_center :
    comparisonOn N J c K k φ α (readCharacter N J c K k φ α χ Hₛ) ⟨s,N.mem⟩ = Hₛ := by
  apply Equiv.ext
  intro z
  let F := localMap N J c K k φ α (readCharacter N J c K k φ α χ Hₛ)
  let y : Part L A N.domain := ⟨(Hₛ z).val,by rw [(Hₛ z).property];exact N.mem⟩
  have e : F z.val = y := by
    apply (flatProduct N L).τ.injective
    rw [show (flatProduct N L).τ y = _ from (flatProduct N L).normal (Hₛ z)]
    refine (in_marking N J c K k φ α _ z.val).trans ?_
    exact Prod.ext (Subtype.ext z.property) (character_center N J c K k φ α χ Hₛ z)
  exact Subtype.ext (congrArg (fun v : Part L A N.domain => v.val) e)
end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
