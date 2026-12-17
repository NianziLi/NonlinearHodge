import ComplexFiberBundle.Geometry.WeilCriterion.WeilCorollary
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAllSummands

/-! # Necessary conditions from an arbitrary holomorphic connection

These arguments require no Hodge dimension estimate, Serre duality,
adapted filtration or indecomposability assumption. The torsion calculation
only needs the character lines of the principal bundle.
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


attribute [local instance] characterCoefficientModule characterCoefficientTower

variable [FiniteDimensional ℂ P]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Module (MonoidAlgebra ℂ G.carrier) H] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) H]
  {T L K : Type}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)]
  [Group K] [TopologicalSpace K]


/-- Lemma 3.23 in the Čech model. A holomorphic principal connection
on a curve already has torsion characteristic element. -/
theorem lemma_3_23
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g change shift) (F : CurveCover O change)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames F.frames)
    (p : Multiplicative (T → ℂ) × L →* G.carrier)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)
    (q : ((T → ℂˣ) × K) →* G.carrier) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    (hol : ∀ i, MDifferentiable J(G) IC
      (fun g => (torusQuotientCharacter q quotient.surjective i g : ℂ)))
    (a : ConnectionForms O g change shift) :
    IsOfFinOrder (F.characteristic p cover onto gHol cocycle) := by
  rw [isOfFinOrder_iff_torusCharacterWinding_zero q quotient r p cover onto coverFormula]
  intro i
  let χ := continuousTorusQuotientCharacter q quotient i
  let A := F.lifts p cover onto gHol cocycle
  let hc := characterTransition_hol gHol χ (hol i)
  let Z := A.characterLogs cover χ hc
  have hz := character_isLogShift bundle frames F.frames gHol χ (hol i) law Z
    (fun _ _ _ => rfl)
  have b := a.map (characterDifferentialInForms bundle frames χ.toMonoidHom (hol i))
  have split := Z.splitLogs_of_forms F.frames F.discs F.pair hz b
  have deg := (Z.degree_eq_zero_iff F.trace F.triples).mpr (Z.chernExact_of_splitLogs split)
  exact (A.degree_eq_characterWinding cover onto F.trace χ hc).symm.trans deg

variable {Y : ComplexManifold} {X E W ι : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Module (MonoidAlgebra ℂ G.carrier) W] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) W]
  {f : X → B.carrier} {U : OpenCover X ι} {k : Atlas (E := E) (B := ℂ) f U Y.model}

/-- The converse of Corollary 3.24, starting with a holomorphic
splitting. In fact every given holomorphic direct summand has degree zero. -/
theorem corollary_3_24_necessary
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g change shift) (F : CurveCover O change)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames F.frames)
    (ad : P →ₗ[MonoidAlgebra ℂ G.carrier] H)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {adj : Remak.Bundle O V}
    (coord : Remak.EndCoordinates F.frames adj g (fun i j s v => ad (shift i j s v)))
    (p : Multiplicative (T → ℂ) × L →* G.carrier)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)
    (q : ((T → ℂˣ) × K) →* G.carrier) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    (hol : ∀ i, MDifferentiable J(G) IC
      (fun g => (torusQuotientCharacter q quotient.surjective i g : ℂ)))
    [FiniteDimensional ℂ W] [IsSemisimpleModule (MonoidAlgebra ℂ G.carrier) W]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (τ : P →ₗ[MonoidAlgebra ℂ G.carrier] W)
    (C : ActionCharts k O g change (fun i j s v => τ (shift i j s v)))
    (D : C.FiberFields)
    (act : ∀ y : Y.carrier, MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y))
    (ev : Y.carrier → W →L[ℂ] Y.model)
    (represents : ∀ y v, ev y (τ v) =
      mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 (frames.lieFrame v))
    (h : k.holomorphicSequence.HasGlobalSplitting) :
    Remak.AllSummandsZero F adj ∧ IsOfFinOrder (F.characteristic p cover onto gHol cocycle) := by
  have hτ := infinitesimal_injective_of_faithful bundle frames.lieFrame τ act ev represents
  obtain ⟨a⟩ := (connectionForms_iff_of_semisimple τ hτ).mpr (D.hasGlobalSplitting_iff_forms.mp h)
  obtain ⟨b⟩ := coord.forms_iff.mp ⟨a.map ad⟩
  exact ⟨Remak.allSummandsZero_of_forms F b,
    lemma_3_23 bundle frames F gHol law p cover onto cocycle q quotient r coverFormula hol a⟩

end NonlinearHodge.PaperGeometry.Weil
