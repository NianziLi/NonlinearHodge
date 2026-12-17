import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilAssociatedDescent

/-! # The Weil numerical criterion for the global holomorphic tangent splitting -/

noncomputable section
open TopologicalSpace
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Weil
open CoverDolbeault AdaptedFrames

variable {X S E V ι κ G P W A L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [Group G]
  [Module (MonoidAlgebra ℂ G) P] [Module (MonoidAlgebra ℂ G) W]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G) W]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace ℂ S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := ℂ) f U V}
  {O : κ → Opens S} {g : κ → κ → S → G}
  {baseChange : κ → κ → S → ℂ →L[ℂ] ℂ} {shift : κ → κ → S → ℂ → P}
  [CommGroup A] [Group L] (p : A × L →* G) (c : p.ker)
  {I M : Type*} (degree : M → ℤ) (character : M → (Additive p.ker →+ ℤ))
  (remakDegree : I → ℤ) (adj : Prop) (τ : P →ₗ[MonoidAlgebra ℂ G] W)
  (C : ActionCharts (E := E) (B := ℂ) (W := W) k O g baseChange (fun i j s v => τ (shift i j s v)))

local notation "Principal" => ConnectionForms O g baseChange shift

include C in
/-- Sufficient direction, including nonfaithful actions. The conclusion is
the global holomorphic right inverse of df on X. -/
theorem globalSplitting_of_weil_numerical
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = character χ (Additive.ofMul c))
    (hRemak : ∀ j, remakDegree j = 0) (ht : IsOfFinOrder c) :
    k.holomorphicSequence.HasGlobalSplitting := by
  obtain ⟨a⟩ := connectionForms_of_weil_numerical (U := O) (transition := g)
    (baseChange := baseChange) (shift := shift) p c degree character remakDegree adj τ
    weil azadBiswas ramanathan hRemak ht
  exact C.hasGlobalSplitting_of_forms a

/-- Corollary 3.24 with the actual global splitting as its left-hand side.
The bundle chart and single-fiber field data specify how the adjoint
action and fiber fields are represented. Weil, Azad–Biswas, the reductive
cover and Ramanathan's identifications remain explicit. -/
theorem globalSplitting_iff_weil_numerical [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) W] [Finite (p.comp (MonoidHom.inr A L)).ker]
    (D : C.FiberFields) (genus : ℕ) (hτ : Function.Injective τ)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = character χ (Additive.ofMul c))
    (monodromy : ∀ a : Principal, (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∃ (ρ : SurfaceGroup genus →* G) (lifts : Fin genus × Bool → A × L)
        (hl : ∀ j, p (lifts j) = ρ (PresentedGroup.of j)), c = deckWord p ρ lifts hl) :
    k.holomorphicSequence.HasGlobalSplitting ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  D.hasGlobalSplitting_iff_forms.trans
    (connectionForms_iff_weil_numerical p c degree character remakDegree adj genus τ hτ br alt
      weil azadBiswas ramanathan monodromy)

end NonlinearHodge.PaperGeometry.Weil
