import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonRestricted
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonForward
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonBase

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



variable (χ : ∀ b, Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s)
    (M : ComplexBase ↥N.domain) (T : ComplexBase B)

def sourceBase (z : Family N J c K k φ α) : S := z.2.1.val

/-- The fixed-curve map, obtained by taking the universal character
and pulling the flat class back to the marked curve. -/
def comparisonOn (u : ↥N.domain) :
    {z : Family N J c K k φ α // sourceBase N J c K k φ α z = u.val} ≃
      FiberSpace L (curveCoordinates A) u.val :=
  withinPart (localMap N J c K k φ α χ) (sourceBase N J c K k φ α)
    (over_base N J c K k φ α χ) u

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hsemi : SemisimpleGroup G)
    (hM : ComplexBase.Hol M (Common.base A) (Subtype.val : ↥N.domain → S))
    (hφ : ComplexBase.Hol M T φ)
    (hχ : ProductReadout J c K k χ T ∞)
    (sections : HolomorphicSections A (sourcePlots N J c K k φ α M)
      (sourceBase N J c K k φ α))
    (regular : ∀ u : ↥N.domain, FixedRegular (sourceBase N J c K k φ α)
      (sourcePlots N J c K k φ α M) u.val (comparisonOn N J c K k φ α χ u))

include genus hsemi hM hφ hχ sections regular in
/-- No assumption on how the fixed-fiber inverses vary with the curve.
Injectivity and surjectivity use the two inverse identities on the
fixed fiber and lifts of arbitrary base directions. -/
theorem local_diffeomorphism :
    SmoothInCharts (localMap N J c K k φ α χ) (sourcePlots N J c K k φ α M) := by
  intro C x R y hy
  let H := localMap N J c K k φ α χ
  let p := sourceBase N J c K k φ α
  let u := (C.c x).2.1
  have hp : BasePlot A C.D (fun t => p (C.c t)) := source_projection N J c K k φ α M hM C
  have hs := coordinate_section A p sections (source_stable N J c K k φ α M) C x
  obtain ⟨F,hF,dF,eF⟩ := localMap_smooth N J c K k φ α χ M T ∞ hφ hχ C hp x R y hy
  have he : Presents (fun z => (H z).val) C R x F := by
    filter_upwards [eF] with z hz
    obtain ⟨a,b,ha,hb,h⟩ := hz
    exact ⟨a,b,ha,hb,h.symm⟩
  have hinj : Function.Injective (fun z => (H z).val) := fun _ _ h => H.injective (Subtype.ext h)
  have hb := branch_derivative (fun z => (H z).val) C R x y genus hsemi p
    (over_base N J c K k φ α χ) hinj (comparisonOn N J c K k φ α χ u)
    (fun _ => rfl) (regular u) rfl hs hy.symm hF dF he
  obtain ⟨g,hg,dg,eg⟩ := smooth_inverse_in_charts H C x R y F hF dF he hb
  exact ⟨F,g,hF,hg,dF,dg,hb,he,eg⟩

include genus hsemi hM hφ hχ sections regular in
theorem local_homeomorphism
    (hD : ∀ z, ∃ C : GeometricChart (sourcePlots N J c K k φ α M), z ∈ range C.c) :
    letI := familyTopology (sourcePlots N J c K k φ α M)
    ∃ e : Family N J c K k φ α ≃ₜ Part L A N.domain,
      e.toEquiv = localMap N J c K k φ α χ ∧
      (∀ z, (e z).val.val.1 = z.2.1.val) ∧
      (∀ z, (flatProduct N L).τ (e z) =
        (z.2.1,character J c K k χ (toJoint N J c K k φ α z))) ∧
      SmoothInCharts e.toEquiv (sourcePlots N J c K k φ α M) := by
  letI := familyTopology (sourcePlots N J c K k φ α M)
  have hs := local_diffeomorphism N J c K k φ α χ M T genus hsemi hM hφ hχ sections regular
  obtain ⟨e,he⟩ := homeomorphism_in_part (localMap N J c K k φ α χ) hs hD
  have eq (z) : e z = localMap N J c K k φ α χ z := congrArg (fun E => E z) he
  refine ⟨e,he,fun z => ?_,fun z => ?_,he.symm ▸ hs⟩
  · rw [eq]
    exact over_base N J c K k φ α χ z
  · rw [eq]
    exact in_marking N J c K k φ α χ z

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
