import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonChain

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
/-- The derivative of the actual pulled-back Hodge comparison in
every holomorphic de Rham trivialization, at arbitrary points of
the overlap of the two neighborhoods. The displayed representative
is the composite map on a whole neighborhood of the point. -/
theorem total_differential {s₀ : S} (P : HolProduct L A s₀)
    (C : GeometricChart (sourcePlots N J c K k φ α M)) (x : C.D.Pts)
    (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts)
    (hx : (C.c x).2.1.val ∈ P.U)
    (hy : P.project ⟨(localMap N J c K k φ α χ (C.c x)).val,by
      rw [over_base];exact hx⟩ = chartPoint R y) :
    let r := (C.c x).2.1.val
    let H := localMap N J c K k φ α χ
    ∃ (Z : Coord C.D.dim → Coord (A.baseDimension r) × Coord R.D.dim)
      (e : Coord C.D.dim ≃ₗ[ℝ] (Coord (A.baseDimension r) × ↥(HolProduct.velocities R s₀ y))),
      Z x.val = (0,y.val) ∧ DifferentiableAt ℝ Z x.val ∧
      (∀ v, fderiv ℝ Z x.val v = ((e v).1,(e v).2.val)) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (a : C.D.Pts) (b : R.D.Pts)
        (ha : (H (C.c a)).val.val.1 ∈ P.U),
        a.val = z ∧ (P.τ ⟨(H (C.c a)).val,ha⟩).2.val = chartPoint R b ∧
        Z z = ((Common.base A).c r (P.τ ⟨(H (C.c a)).val,ha⟩).1.val,b.val) :=
  HolProduct.compose_differential genus hsemi (localMap N J c K k φ α χ) P
    (local_diffeomorphism N J c K k φ α χ M T genus hsemi hM hφ hχ sections regular)
    C x R y (over_base N J c K k φ α χ (C.c x)) hx hy

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
