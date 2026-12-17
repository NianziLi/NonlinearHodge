import ComplexFiberBundle.Geometry.WeilCriterion.WeilFlatCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilAdjointCharacters
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacterDifferential
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacterWindingDetection

/-! # The Weil criterion with actual differentials of characters -/

noncomputable section

open TopologicalSpace Topology ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open CoverDolbeault AdaptedFrames FlatCharts

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable {G : ComplexManifold} [Group G.carrier]
  {X E V P W H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [Module (MonoidAlgebra ℂ G.carrier) P] [Module (MonoidAlgebra ℂ G.carrier) W]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) W]
  [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) W]
  [TopologicalSpace X] [ChartedSpace E X]
  {B Total : ComplexManifold} [ChartedSpace ℂ B.carrier]
  {ι κ : Type} {f : X → B.carrier} {U : OpenCover X ι}
  {k : Atlas (E := E) (B := ℂ) f U V}
  {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G.carrier}
  {baseChange : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → P}

variable {I T L : Type} [Fintype T] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)] [LocallyPathConnectedSpace G.carrier]
  (p : Multiplicative (T → ℂ) × L →* G.carrier)
  (cover : IsCoveringMap p) (onto : Function.Surjective p)
  [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
  (c : FundamentalGroup G.carrier (1 : G.carrier))
  (degree : T → ℤ) (remakDegree : I → ℤ)
  (τ : P →ₗ[MonoidAlgebra ℂ G.carrier] W)
  (C : ActionCharts k O g baseChange (fun i j s v => τ (shift i j s v)))

variable [Module (MonoidAlgebra ℂ G.carrier) H]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) H]
  [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) H]

local notation "Principal" => ConnectionForms O g baseChange shift
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)

/-- Corollaries 1.5 and 3.24 from the Remak criterion for the adjoint
bundle, the degree criterion for the selected character lines,
and Ramanathan's character degree formula. The coordinate characters
of the torus quotient detect torsion directly on the product cover. -/
theorem flatSplitting_iff_weil_torusCharacters
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (hτ : Function.Injective τ)
    (ad : P →ₗ[MonoidAlgebra ℂ G.carrier] H)
    (weil : Nonempty (ConnectionForms O g baseChange (fun i j s v => ad (shift i j s v))) ↔
      ∀ j, remakDegree j = 0)
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g baseChange shift)
    {K : Type} [Group K] [TopologicalSpace K]
    (q : ((T → ℂˣ) × K) →* G.carrier) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    (center : (T → ℂ) →L[ℂ] G.model)
    (tangent : HasMFDerivAt 𝓘(ℂ, T → ℂ) J(G) (fun z => q (centralExponential z)) 0 center)
    (adjointKernel : ∀ v, ad v = 0 → frames.lieFrame v ∈ Set.range center)
    (hol : ∀ i, MDifferentiable J(G) 𝓘(ℂ,ℂ)
      (fun g => (torusQuotientCharacter q quotient.surjective i g : ℂ)))
    (lineCriterion : ∀ i, Nonempty (ConnectionForms O g baseChange
      (fun j k b v => characterDifferentialInForms bundle frames
        (torusQuotientCharacter q quotient.surjective i) (hol i) (shift j k b v))) ↔ degree i = 0)
    (ramanathan : ∀ i, degree i =
      characterWindingHom p cover onto (continuousTorusQuotientCharacter q quotient i) (Additive.ofMul c)) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c := by
  let dχ := fun i => characterDifferentialInForms bundle frames
    (torusQuotientCharacter q quotient.surjective i) (hol i)
  have separation (v : P) (hv : ad v = 0) (hχ : ∀ i, dχ i v = 0) : v = 0 := by
    have hz := torusQuotientCharacter_differential_separates_range q quotient.surjective center
      tangent (fun i => hol i 1) (frames.lieFrame v) (adjointKernel v hv) hχ
    exact frames.lieFrame.injective (hz.trans (map_zero frames.lieFrame).symm)
  have torsionDegree : (∀ i, degree i = 0) ↔ IsOfFinOrder c := by
    simp only [ramanathan]
    exact (isOfFinOrder_iff_torusCharacterWinding_zero q quotient r p cover onto
      coverFormula c).symm
  exact (exists_flat_iff_globalSplitting inverseHol).trans
    (D.hasGlobalSplitting_iff_forms.trans ((connectionForms_iff_of_semisimple τ hτ).symm.trans
      ((principalForms_iff_adjoint_and_character_degree ad dχ separation degree lineCriterion).trans
        (and_congr weil torsionDegree))))

end NonlinearHodge.PaperGeometry.Weil
