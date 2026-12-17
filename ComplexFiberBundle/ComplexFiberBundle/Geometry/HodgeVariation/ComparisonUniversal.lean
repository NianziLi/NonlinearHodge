import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonNaturality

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
    {E Z ι κ η Δ B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)


abbrev familyAtlas := fun a (u : ↥N.domain) => markedPullbackAtlas (α u).symm (J a (φ u))
abbrev familyCharts := fun u : ↥N.domain => markedCurveCharts (α u).symm (c (φ u))

abbrev Family :=
  Marked.Total (familyAtlas N J φ α) (familyCharts N c φ α) K k

abbrev FamilyAt :=
  Marked.AtBase (familyAtlas N J φ α) (familyCharts N c φ α) K k

/-- The type index of the principal bundle is retained. -/
def indexByBase : Family N J c K k φ α ≃ Σ u : ↥N.domain, FamilyAt N J c K k φ α u where
  toFun z := ⟨z.2.1,z.1,z.2.2⟩
  invFun z := Marked.insert _ _ K k z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

def toJoint : Family N J c K k φ α → Marked.Total J c K k :=
  Marked.pullback J c K k (φ := φ) (Y := fun u : ↥N.domain => CurveFiber f u.val) α

variable (χ : ∀ b, Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s)

def character (z : Marked.Total J c K k) : FiberSpace L (curveCoordinates A) s :=
  χ z.2.1 ⟨z.1,z.2.2⟩

def fixed (u : ↥N.domain) :
    FamilyAt N J c K k φ α u ≃ FiberSpace L (curveCoordinates A) s :=
  (Marked.fiberUnion J c K k (φ := φ)
    (Y := fun u : ↥N.domain => CurveFiber f u.val) α u).trans (χ (φ u))

def markedProduct : Family N J c K k φ α ≃ (↥N.domain × FiberSpace L (curveCoordinates A) s) :=
  (indexByBase N J c K k φ α).trans
    ((Equiv.sigmaCongrRight (fixed N J c K k φ α χ)).trans (Equiv.sigmaEquivProd _ _))

/-- The comparison in the chosen neighborhood is constructed from
two actual pullbacks. Neither it nor its inverse is an input. -/
def localMap : Family N J c K k φ α ≃ Part L A N.domain :=
  (markedProduct N J c K k φ α χ).trans (flatProduct N L).τ.symm

theorem in_marking (z : Family N J c K k φ α) :
    (flatProduct N L).τ (localMap N J c K k φ α χ z) =
      (z.2.1,character J c K k χ (toJoint N J c K k φ α z)) :=
  (flatProduct N L).τ.apply_symm_apply _

theorem over_base (z : Family N J c K k φ α) :
    (localMap N J c K k φ α χ z).val.val.1 = z.2.1.val := by
  exact ((flatProduct N L).base_eq (localMap N J c K k φ α χ z)).symm.trans
    (congrArg (fun p => p.1.val) (in_marking N J c K k φ α χ z))

theorem marked_class [LocallyPathConnectedSpace (CurveFiber f s)]
    (ha : ∀ u, (⟨N.marking.between ⟨s,N.mem⟩ u,(N.marking.between ⟨s,N.mem⟩ u).continuous⟩ :
        C(CurveFiber f s,CurveFiber f u.val)).Homotopic ⟨α u,(α u).continuous⟩)
    (z : Family N J c K k φ α) :
    let y : FiberSpace L (curveCoordinates A) z.2.1.val :=
      ⟨(localMap N J c K k φ α χ z).val,over_base N J c K k φ α χ z⟩
    flatValue y = pullClass (LieCharts.ofComplex e L) (α z.2.1).symm
      (flatValue (character J c K k χ (toJoint N J c K k φ α z))) := by
  intro y
  apply (marked_naturality N z.2.1 _ (ha z.2.1) y _).mp
  exact congrArg Prod.snd (in_marking N J c K k φ α χ z)

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
