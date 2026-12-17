import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechIndependence
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilGeometricCharacters
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak

/-! # The nonlinear Weil criterion on a surface cover

The same integral cycle tests the principal lifting obstruction and the
Chern cocycles of the character lines. No comparison with a separately
defined algebraic degree of those lines is needed. The indecomposable
vector bundle criterion is supplied only on the chosen Remak factors.
-/

noncomputable section

open TopologicalSpace Topology ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open CoverDolbeault AdaptedFrames FlatCharts Remak

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)

section Surface

variable {S κ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype κ]

/-- Cover data for the geometric calculation. The cycle may be any
nonzero integral multiple of the oriented fundamental class. -/
structure CurveCover (O : κ → Opens S) (change : κ → κ → S → ℂ →L[ℂ] ℂ) where
  frames : CurveFrames O change
  covers : ∀ s, ∃ i, s ∈ O i
  discs : ∀ i, ∃ R, (frames.chart i).target = Metric.ball 0 R
  doubles : ∀ i j, ((O i : Set S) ∩ O j).Nonempty → SimplyConnectedSpace ↥((O i : Set S) ∩ O j)
  triples : ∀ i j k, IsPreconnected ((O i : Set S) ∩ (O j : Set S) ∩ (O k : Set S))
  trace : SurfaceTrace O

variable {O : κ → Opens S} {change : κ → κ → S → ℂ →L[ℂ] ℂ} (F : CurveCover O change)

include F in
theorem CurveCover.pair (i j : κ) : IsPreconnected ((O i : Set S) ∩ O j) := by
  simpa only [Set.inter_assoc, Set.inter_self] using F.triples i j j

include F in
theorem CurveCover.single (i : κ) : IsPreconnected (O i : Set S) := by
  simpa only [Set.inter_self] using F.pair i i

end Surface

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable {G B Total : ComplexManifold} [Group G.carrier]
  [ChartedSpace ℂ B.carrier] [LocallyPathConnectedSpace G.carrier]
  {κ P H : Type} [Fintype κ]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [Module (MonoidAlgebra ℂ G.carrier) P]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
  {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G.carrier}
  {change : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → P}

section Character

variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace L] {p : L →* G.carrier}

/-- From a character's principal shift to its winding on the surface.
The line degree criterion and the character degree comparison are both
proved here, using the Hodge projection for the base. -/
theorem characterForms_iff_winding_zero
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g change shift) (F : CurveCover O change)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames F.frames)
    (hodge : HodgeProjectionSurjective O)
    (A : LiftedTransitions p O g) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (χ : G.carrier →ₜ* ℂˣ) (hol : MDifferentiable J(G) IC (fun x => (χ x : ℂ))) :
    Nonempty (ConnectionForms O g change (fun i j s v =>
      characterDifferentialInForms bundle frames χ.toMonoidHom hol (shift i j s v))) ↔
      characterWindingHom p cover onto χ
        (Additive.ofMul (A.cechCharacteristic cover onto F.trace)) = 0 := by
  let hc := characterTransition_hol gHol χ hol
  let logs := A.characterLogs cover χ hc
  have h := character_isLogShift bundle frames F.frames gHol χ hol law logs (fun _ _ _ => rfl)
  rw [← A.degree_eq_characterWinding cover onto F.trace χ hc]
  exact (logs.forms_iff_chernExact F.frames F.discs F.pair hodge h).trans
    (logs.degree_eq_zero_iff F.trace F.triples).symm

end Character

variable [FiniteDimensional ℂ P]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [Module (MonoidAlgebra ℂ G.carrier) H] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) H]
  [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) H]
  {I T L K : Type} [Fintype I] [Fintype T]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)]
  [Group K] [TopologicalSpace K]

/-- The principal part of Corollary 3.24. The characteristic element
is computed from arbitrary continuous lifts on the same open cover. -/
theorem principalForms_iff_weil_cech
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g change shift) (F : CurveCover O change)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames F.frames)
    (hodge : HodgeProjectionSurjective O)
    (ad : P →ₗ[MonoidAlgebra ℂ G.carrier] H)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {V' : I → Type} [∀ a, NormedAddCommGroup (V' a)] [∀ a, NormedSpace ℂ (V' a)]
    [∀ a, FiniteDimensional ℂ (V' a)]
    {adj : Remak.Bundle O V} {factors : ∀ a, Remak.Bundle O (V' a)}
    (split : Remak.Decomposition adj factors)
    (coord : Remak.EndCoordinates F.frames adj g (fun i j s v => ad (shift i j s v)))
    (degree : I → ℤ)
    (weil : ∀ a, Nonempty (Remak.Forms F.frames (factors a)) ↔ degree a = 0)
    (p : Multiplicative (T → ℂ) × L →* G.carrier)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (A : LiftedTransitions p O g)
    (q : ((T → ℂˣ) × K) →* G.carrier) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    (center : (T → ℂ) →L[ℂ] G.model)
    (tangent : HasMFDerivAt 𝓘(ℂ, T → ℂ) J(G) (fun z => q (centralExponential z)) 0 center)
    (adjointKernel : ∀ v, ad v = 0 → frames.lieFrame v ∈ Set.range center)
    (hol : ∀ i, MDifferentiable J(G) IC
      (fun g => (torusQuotientCharacter q quotient.surjective i g : ℂ))) :
    Nonempty (ConnectionForms O g change shift) ↔
      (∀ a, degree a = 0) ∧ IsOfFinOrder (A.cechCharacteristic cover onto F.trace) := by
  let dχ := fun i => characterDifferentialInForms bundle frames
    (torusQuotientCharacter q quotient.surjective i) (hol i)
  have separation (v : P) (hv : ad v = 0) (hχ : ∀ i, dχ i v = 0) : v = 0 := by
    have hz := torusQuotientCharacter_differential_separates_range q quotient.surjective center
      tangent (fun i => hol i 1) (frames.lieFrame v) (adjointKernel v hv) hχ
    exact frames.lieFrame.injective (hz.trans (map_zero frames.lieFrame).symm)
  refine (principalForms_iff_adjoint_and_characters ad dχ separation).trans
    (and_congr (Remak.adjointForms_iff split coord degree weil) ?_)
  rw [isOfFinOrder_iff_torusCharacterWinding_zero q quotient r p cover onto coverFormula]
  exact forall_congr' (fun i => characterForms_iff_winding_zero bundle frames F gHol law hodge
    A cover onto (continuousTorusQuotientCharacter q quotient i) (hol i))

end NonlinearHodge.PaperGeometry.Weil
