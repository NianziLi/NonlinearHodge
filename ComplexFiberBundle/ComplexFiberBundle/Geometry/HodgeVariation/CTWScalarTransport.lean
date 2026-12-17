import ComplexFiberBundle.Geometry.HodgeVariation.CTWSliceCharacter
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s : S}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    (g : ProductGerm.FiberCoordinates B s b)
variable {E Z ι κ η Δ Y : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → Y → Type*} [∀ a t, TopologicalSpace (V a t)]
    (J : ∀ a t, Atlas (V a t) E (CurveFiber f s) G ι)
    (c : Y → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (χ : ∀ t, Marked.AtBase J c K k t ≃ FiberSpace L (curveCoordinates A) s)
    (T : ComplexBase Y)


open JointReal
section
local notation "F₀" => (ℂ × Z)
omit [TopologicalSpace Y] [IsTopologicalGroup G]


variable {a : ℂ} (ha : a ≠ 0)

/-- Scaling the Higgs form commutes with recoding its holomorphic
charts on the same relative curve, including on each bundle class. -/
theorem recode_scalar {U : Type*} [TopologicalSpace U] {M : ComplexBase U}
    {X : U → Type*} [∀ u, TopologicalSpace (X u)]
    {κ' : Type*} {V : Δ → U → Type*} [∀ t u, TopologicalSpace (V t u)]
    (A : ∀ t u, Atlas (V t u) E (X u) G ι)
    {d : ∀ u, κ → OpenPartialHomeomorph (X u) ℂ}
    {d' : ∀ u, κ' → OpenPartialHomeomorph (X u) ℂ}
    (h : Rechart.Change M d d') (x : Marked.Total A d K k) :
    h.total A K k (scaleTotal A d K k ha x) = scaleTotal A d' K k ha (h.total A K k x) := by
  obtain ⟨δ,t,u⟩ := x
  apply congrArg (Sigma.mk δ)
  apply congrArg (Sigma.mk t)
  apply Subtype.ext
  apply Subtype.ext
  change h.classes F₀ (A δ t) K k (scaleClass ha u.val.val) =
    scaleClass ha (h.classes F₀ (A δ t) K k u.val.val)
  exact Quot.inductionOn u.val.val fun _ => rfl

variable (N : MarkedNeighborhood A s) (φ : ↥N.domain → Y)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)

/-- Pulling the actual bundle back by the marking keeps the scale
on its Higgs tensor. -/
theorem joint_scalar (x : Family N J c K k φ α) :
    toJoint N J c K k φ α
      (scaleTotal (familyAtlas N J φ α) (familyCharts N c φ α) K k ha x) =
      scaleTotal J c K k ha (toJoint N J c K k φ α x) := by
  obtain ⟨δ,t,u⟩ := x
  apply congrArg (Sigma.mk δ)
  apply congrArg (Sigma.mk (φ t))
  apply Subtype.ext
  apply Subtype.ext
  exact marked_scalar ha (α t).symm u.val.val

end

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
