import ComplexFiberBundle.Geometry.PeriodMaps.PeriodSubsheaf

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


open NonlinearHodge.PaperGeometry
open RelativeDifferential


def linComb {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    (a b : R) (u v : M) := a • u + b • v

private theorem map_linComb {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (L : M →ₗ[R] N) (a b : R) (u v : M) :
    L (linComb a b u v) = linComb a b (L u) (L v) := by
  simp only [linComb,map_add,map_smul]

variable (V : Opens S)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
private theorem scalar_rep (A : ↥((ring_O E).sectionRing V)) :
    ∃ a : S → ℂ, ∀ s : ↥V, (A.val s).val = ↑a :=
  ⟨_,fun s => scalarSectionsEquiv_germ E V A s⟩

omit [T2Space X] in
/-- The identified kernel module carries the ordinary scalar operations
on relative one-forms. This formula holds at every point of every
adapted chart for arbitrary holomorphic coefficients on the open set. -/
theorem periodsEquiv_coeff (A B : ↥((ring_O E).sectionRing V))
    (u v : Omega D E f (preOpen hf.continuous V)) :
    let P := periodsEquiv hf family surj dim V
    let w := P.symm (linComb A B (P u) (P v))
    ∀ x (c : RelativeCurve.Projection D E f x) z (hz : f z ∈ V),
      z ∈ c.c.source →
        w.coeff x c z =
          analyticValue E (f z) (A.val ⟨f z,hz⟩) * u.coeff x c z +
          analyticValue E (f z) (B.val ⟨f z,hz⟩) * v.coeff x c z := by
  obtain ⟨a,hA⟩ := scalar_rep (E := E) V A
  obtain ⟨b,hB⟩ := scalar_rep (E := E) V B
  have ha (s : S) (hs : s ∈ V) : analyticGerms E s ↑a :=
    (hA ⟨s,hs⟩) ▸ (A.val ⟨s,hs⟩).property
  have hb (s : S) (hs : s ∈ V) : analyticGerms E s ↑b :=
    (hB ⟨s,hs⟩) ▸ (B.val ⟨s,hs⟩).property
  obtain ⟨p',rfl⟩ := dRel_surjective hf surj dim _ u
  obtain ⟨r',rfl⟩ := dRel_surjective hf surj dim _ v
  refine Quotient.inductionOn₂ p' r' ?_
  intro p r
  let P := periodsEquiv hf family surj dim V
  let U := dRel hf _ (LocalPrimitives.form p)
  let W := dRel hf _ (LocalPrimitives.form r)
  let t := combinePrimitives D E hf V a b ha hb p r
  let Z := dRel hf _ (LocalPrimitives.form t)
  have h : P.symm (linComb A B (P U) (P W)) = Z := by
    apply P.injective
    rw [Equiv.apply_symm_apply]
    apply inclusion_injective hf family V
    refine (map_linComb (inclusion hf family V) A B (P U) (P W)).trans ?_
    unfold P
    rw [periodsEquiv_apply,periodsEquiv_apply,periodsEquiv_apply]
    apply Subtype.ext
    funext s
    have h₁ : (⟨↑a,ha s.val s.property⟩ : AnalyticStalk E s.val) = A.val s :=
      Subtype.ext (hA s).symm
    have h₂ : (⟨↑b,hb s.val s.property⟩ : AnalyticStalk E s.val) = B.val s :=
      Subtype.ext (hB s).symm
    have he := combinePrimitives_periods D E family hf surj dim V a b ha hb p r s
    rw [h₁,h₂] at he
    exact he.symm
  dsimp only
  intro x c z hz hc
  change (P.symm (linComb A B (P U) (P W))).coeff x c z = _ * U.coeff x c z + _ * W.coeff x c z
  rw [h,analyticValue_rep (hA ⟨f z,hz⟩),analyticValue_rep (hB ⟨f z,hz⟩)]
  obtain ⟨d⟩ := RelativeCurve.Projection.exists_chart hf (surj z) dim
  rw [Z.change x c z d z hz hc d.mem,U.change x c z d z hz hc d.mem,
    W.change x c z d z hz hc d.mem]
  have ht : Z.coeff z d z = a (f z) * U.coeff z d z + b (f z) * W.coeff z d z := by
    change differentiated t z d z =
      a (f z) * differentiated p z d z + b (f z) * differentiated r z d z
    rw [differentiated_apply p d hz d.mem,differentiated_apply r d hz d.mem,
      differentiated_apply t d hz d.mem]
    exact combinePrimitives_dz D E hf V a b ha hb p r z hz d
  rw [ht]
  ring

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
