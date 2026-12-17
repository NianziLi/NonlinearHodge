import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 5.23(ii), line 2061.

For smooth projective complex varieties, take X and Y to be their
analytifications. The product atlas gives the analytic product. The graph
argument holds for arbitrary complex manifolds in the paper's library.
Projectivity enters the subsequent algebraization step.
-/

open Set NonlinearHodge.PaperGeometry IsManifold
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.FlatBundles

universe u

section Equations

variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Local defining equations on an open neighborhood of a point. A map
into a finite-dimensional complex vector space packages a finite system
of scalar holomorphic equations. -/
structure LocalHolomorphicEquations (I : ModelWithCorners ℂ E H)
    (S : Set M) (p : M) where
  V : Type u
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℂ V]
  [finiteV : FiniteDimensional ℂ V]
  U : Set M
  open_U : IsOpen U
  mem_U : p ∈ U
  F : M → V
  holomorphic : ∀ q ∈ U, MDifferentiableAt I 𝓘(ℂ, V) F q
  zero_iff : ∀ q ∈ U, F q = 0 ↔ q ∈ S

/-- The local zero-locus criterion for a reduced closed analytic subspace.
Closedness supplies an open complement, where the unit equation suffices. -/
def IsClosedAnalyticSubspace (I : ModelWithCorners ℂ E H) (S : Set M) : Prop :=
  IsClosed S ∧ ∀ p ∈ S, Nonempty (LocalHolomorphicEquations I S p)

/-- Pulling back the diagonal along two holomorphic maps. Hausdorffness
makes the equalizer closed. In a common chart the defining equation is
the difference of the two coordinate maps. -/
theorem isClosedAnalyticSubspace_equalizer {I : ModelWithCorners ℂ E H}
    {Y : ComplexManifold.{u}} {a b : M → Y.carrier}
    (ha : MDifferentiable I 𝓘(ℂ, Y.model) a)
    (hb : MDifferentiable I 𝓘(ℂ, Y.model) b) :
    IsClosedAnalyticSubspace I {p | a p = b p} := by
  refine ⟨isClosed_eq ha.continuous hb.continuous, ?_⟩
  intro p hp
  change a p = b p at hp
  let e := chartAt Y.model (a p)
  let U := (a ⁻¹' e.source) ∩ (b ⁻¹' e.source)
  have hpa : a p ∈ e.source := mem_chart_source Y.model (a p)
  have hpb : b p ∈ e.source := by
    rw [← hp]
    exact hpa
  have he (y : Y.carrier) (hy : y ∈ e.source) :
      MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) e y := by
    have hs : ContMDiffAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) 1 e y :=
      contMDiffAt_of_mem_maximalAtlas
        (subset_maximalAtlas (chart_mem_atlas Y.model (a p))) hy
    exact hs.mdifferentiableAt one_ne_zero
  refine ⟨{
    V := Y.model
    normV := Y.normModel
    spaceV := Y.complexModel
    finiteV := Y.finiteModel
    U := U
    open_U := (e.open_source.preimage ha.continuous).inter
      (e.open_source.preimage hb.continuous)
    mem_U := ⟨hpa, hpb⟩
    F := fun q => e (a q) - e (b q)
    holomorphic := ?_
    zero_iff := ?_ }⟩
  · intro q hq
    change a q ∈ e.source ∧ b q ∈ e.source at hq
    have h₁ := (he (a q) hq.1).comp q (ha q)
    have h₂ := (he (b q) hq.2).comp q (hb q)
    first
    | exact h₁.sub h₂
    | exact ⟨h₁.1.sub h₂.1, DifferentiableWithinAt.sub h₁.2 h₂.2⟩
  · intro q hq
    change a q ∈ e.source ∧ b q ∈ e.source at hq
    change e (a q) - e (b q) = 0 ↔ a q = b q
    rw [sub_eq_zero]
    constructor
    · intro h
      exact e.injOn hq.1 hq.2 h
    · intro h
      exact congrArg e h

end Equations

/-- The graph of a holomorphic map is a closed analytic subspace of the
product. It is the inverse image of the diagonal under (x,z) ↦ (ψ x,z). -/
theorem holomorphicGraph_isClosedAnalyticSubspace {X Y : ComplexManifold.{u}}
    (ψ : ComplexManifold.HolomorphicMap X Y) :
    IsClosedAnalyticSubspace ((𝓘(ℂ, X.model)).prod 𝓘(ℂ, Y.model))
      (Set.range fun x : X.carrier => (x, ψ x)) := by
  have hgraph : (Set.range fun x : X.carrier => (x, ψ x)) =
      {p : X.carrier × Y.carrier | ψ p.1 = p.2} := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hp
      change ψ p.1 = p.2 at hp
      exact ⟨p.1, Prod.ext rfl hp⟩
  rw [hgraph]
  let I := (𝓘(ℂ, X.model)).prod 𝓘(ℂ, Y.model)
  have hfst : MDifferentiable I 𝓘(ℂ, X.model)
      (Prod.fst : X.carrier × Y.carrier → X.carrier) := mdifferentiable_fst
  have hsnd : MDifferentiable I 𝓘(ℂ, Y.model)
      (Prod.snd : X.carrier × Y.carrier → Y.carrier) := mdifferentiable_snd
  exact isClosedAnalyticSubspace_equalizer (Y := Y)
    (ψ.holomorphic.comp hfst) hsnd

end ComplexFiberBundle.Geometry.FlatBundles
