import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.WeilHodgeProjection
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilEffectiveAction
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIndecomposable
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtlasInverse

/-! # Corollaries 1.5 and 3.24 for the original tangent splitting

The sufficient direction only evaluates the infinitesimal action.
The base cohomology input is the real dimension bound on Čech H¹.
The determinant degrees and the Weil test are derived for each summand
using Serre separation and the local kernel projection construction.
Recovery uses the full finite-dimensional space of holomorphic fiber
fields, separation by evaluations and faithfulness of the group action.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open CoverDolbeault AdaptedFrames FlatCharts

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)

variable {G B Total : ComplexManifold} [Group G.carrier]
  [ChartedSpace ℂ B.carrier] [LocallyPathConnectedSpace G.carrier]
  {κ P H : Type} [Fintype κ]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [Module (MonoidAlgebra ℂ G.carrier) P]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
  {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G.carrier}
  {change : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → P}


section Lifts

variable {L : Type} [Group L] [TopologicalSpace L]
  (F : CurveCover O change)
  (p : L →* G.carrier) (cover : IsCoveringMap p) (onto : Function.Surjective p)

omit [LocallyPathConnectedSpace G.carrier] in
/-- Choose continuous lifts using only the simply connected overlaps. -/
def CurveCover.lifts
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s) :
    LiftedTransitions p O g :=
  (LiftedTransitions.nonempty_of_simplyConnected cover onto F.doubles
    (fun i j => (gHol i j).continuousOn) cocycle).some

variable [IsTopologicalGroup L] [SimplyConnectedSpace L]

/-- The characteristic element in the chosen surface model. -/
def CurveCover.characteristic
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s) :
    FundamentalGroup G.carrier (1 : G.carrier) :=
  (F.lifts p cover onto gHol cocycle).cechCharacteristic cover onto F.trace

omit [LocallyPathConnectedSpace G.carrier] in
theorem CurveCover.characteristic_eq
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)
    (A : LiftedTransitions p O g) :
    F.characteristic p cover onto gHol cocycle = A.cechCharacteristic cover onto F.trace :=
  LiftedTransitions.cechCharacteristic_change _ cover onto F.trace A F.pair

end Lifts

variable [FiniteDimensional ℂ P]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [Module (MonoidAlgebra ℂ G.carrier) H] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) H]
  [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) H]
  {I T L K : Type} [Fintype I] [Fintype T]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)]
  [Group K] [TopologicalSpace K]


variable {Y : ComplexManifold} {X E W ι : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Module (MonoidAlgebra ℂ G.carrier) W] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) W]
  {f : X → B.carrier} {U : OpenCover X ι} {k : Atlas (E := E) (B := ℂ) f U Y.model}

set_option maxHeartbeats 800000 in
/-- Corollary 3.24. The final clause gives Corollary 1.5 for an
effective action with a finite-dimensional space of fiber fields. -/
theorem corollary_3_24
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g change shift) (F : CurveCover O change)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames F.frames)
    [CompactSpace B.carrier] [ConnectedSpace B.carrier]
    [FiniteDimensional ℝ (CechHodge.holomorphicH1 O)]
    (dim : Module.finrank ℝ (CechHodge.holomorphicH1 O) ≤ Module.finrank ℝ (CechHodge.realH1 O))
    (ad : P →ₗ[MonoidAlgebra ℂ G.carrier] H)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {V' : I → Type} [∀ a, NormedAddCommGroup (V' a)] [∀ a, NormedSpace ℂ (V' a)]
    [∀ a, FiniteDimensional ℂ (V' a)]
    {adj : Remak.Bundle O V} {factors : ∀ a, Remak.Bundle O (V' a)}
    (split : Remak.Decomposition adj factors)
    (coord : Remak.EndCoordinates F.frames adj g (fun i j s v => ad (shift i j s v)))
    (ind : ∀ a, Remak.Indecomposable (factors a))
    (duality : ∀ a, Remak.SerreSeparation F.frames (factors a))
    (p : Multiplicative (T → ℂ) × L →* G.carrier)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)
    (q : ((T → ℂˣ) × K) →* G.carrier) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    (center : (T → ℂ) →L[ℂ] G.model)
    (tangent : HasMFDerivAt 𝓘(ℂ, T → ℂ) J(G) (fun z => q (centralExponential z)) 0 center)
    (adjointKernel : ∀ v, ad v = 0 → frames.lieFrame v ∈ Set.range center)
    (hol : ∀ i, MDifferentiable J(G) IC
      (fun g => (torusQuotientCharacter q quotient.surjective i g : ℂ)))
    (τ : P →ₗ[MonoidAlgebra ℂ G.carrier] W)
    (C : ActionCharts k O g change (fun i j s v => τ (shift i j s v))) :
    let numerical := (∀ a, (factors a).degree F = 0) ∧
      IsOfFinOrder (F.characteristic p cover onto gHol cocycle)
    let flat := ∃ σ : k.HolomorphicLift, FlatInCharts σ
    (∀ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (numerical → flat) ∧
    (∀ [FiniteDimensional ℂ W] [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) W]
      [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier],
      C.FiberFields →
      (∀ y : Y.carrier, MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y)) →
      ∀ ev : Y.carrier → W →L[ℂ] Y.model,
        (∀ y v, ev y (τ v) =
          mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 (frames.lieFrame v)) →
        (k.holomorphicSequence.HasGlobalSplitting ↔ numerical)) := by
  have hodge := CechHodge.hodgeProjectionSurjective F.frames F.covers F.single dim
  let degree := fun a => (factors a).degree F
  have weil := fun a => Remak.atiyah_weil F (factors a) (ind a) (duality a) hodge
  have principal := principalForms_iff_weil_cech bundle frames F gHol law hodge ad split
    coord degree weil p cover onto (F.lifts p cover onto gHol cocycle)
    q quotient r coverFormula center tangent adjointKernel hol
  have automatic : ∀ σ : k.HolomorphicLift, FlatInCharts σ :=
    fun σ => holomorphicLift_flat σ k.inverseHol_of_atlas
  refine ⟨automatic, ?_, ?_⟩
  · intro h
    obtain ⟨a⟩ := principal.mpr h
    exact ⟨C.globalLift (a.map τ), automatic _⟩
  · intro _ _ _ _ D act ev represents
    have hτ := infinitesimal_injective_of_faithful bundle frames.lieFrame τ act ev represents
    exact D.hasGlobalSplitting_iff_forms.trans
      ((connectionForms_iff_of_semisimple τ hτ).symm.trans principal)

end NonlinearHodge.PaperGeometry.Weil
