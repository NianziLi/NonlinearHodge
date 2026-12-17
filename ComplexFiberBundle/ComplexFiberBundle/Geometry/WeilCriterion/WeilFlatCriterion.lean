import ComplexFiberBundle.Geometry.WeilCriterion.WeilGlobalCriterion
import ComplexFiberBundle.Geometry.HolomorphicConnections.CurveConnection

/-! # The automatically flat connection in Corollary 1.5 -/

noncomputable section
open scoped Manifold Topology
open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Weil
open CoverDolbeault AdaptedFrames

variable {X S E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace ℂ S] {f : X → S} {U : OpenCover X ι}
  {k : Atlas (E := E) (B := ℂ) f U V}

/-- Flatness in adapted coordinates: the horizontal lift commutes with
brackets of all local base vector fields. The coordinate coefficient agrees
with the slope of the actual global lift as a germ at every point. -/
def FlatInCharts (σ : k.HolomorphicLift) : Prop :=
  ∀ i (x : U.U i), ∃ Γ : ℂ × V → V,
    (∀ᶠ y in 𝓝 x.val, ∀ h : y ∈ U.U i, Γ (k.chart i y) = (k.slopesFromLift σ).slope i ⟨y,h⟩ 1) ∧
    ∀ u v : ℂ → ℂ, DifferentiableAt ℂ u (k.chart i x.val).1 → DifferentiableAt ℂ v (k.chart i x.val).1 →
      VectorField.lieBracket ℂ (CurveConnection.lift Γ u) (CurveConnection.lift Γ v) (k.chart i x.val) =
        CurveConnection.lift Γ (VectorField.lieBracket ℂ u v) (k.chart i x.val)

/-- Every global holomorphic lift over a curve satisfies the bracket
flatness test in its actual holomorphic adapted charts. -/
theorem holomorphicLift_flat (σ : k.HolomorphicLift)
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val)) : FlatInCharts σ := by
  intro i x
  obtain ⟨h,hh,J,hx,l,eq⟩ := (k.slopesFromLift σ).hol i x
  let Γ : ℂ × V → V := fun z => h ((k.chart i).symm z) 1
  have source (y : X) (hy : y ∈ U.U i) : y ∈ (k.chart i).source := (k.source i).symm ▸ hy
  have hg : DifferentiableAt ℂ Γ (k.chart i x.val) := by
    have h' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ →L[ℂ] V) h ((k.chart i).symm (k.chart i x.val)) := by
      rw [(k.chart i).left_inv (source x.val x.property)]
      exact hh
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((ContinuousLinearMap.apply ℂ V (1 : ℂ)).differentiableAt.comp_mdifferentiableAt
        (h'.comp (k.chart i x.val) (inverseHol i x)))
  refine ⟨Γ, ?_, fun u v hu hv => CurveConnection.lieBracket_lift Γ u v _ hg hu hv⟩
  filter_upwards [J.isOpen.mem_nhds hx] with y hyJ
  intro hy
  change h ((k.chart i).symm (k.chart i y)) 1 = _
  rw [(k.chart i).left_inv (source y hy), eq ⟨y,hyJ⟩]

theorem exists_flat_iff_globalSplitting
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val)) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ k.holomorphicSequence.HasGlobalSplitting := by
  constructor
  · rintro ⟨σ,_⟩
    exact ⟨σ.val, σ.property⟩
  · rintro ⟨σ,h⟩
    exact ⟨⟨σ,h⟩, holomorphicLift_flat ⟨σ,h⟩ inverseHol⟩

section Numerical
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
  (C : ActionCharts k O g baseChange (fun i j s v => τ (shift i j s v)))

local notation "Principal" => ConnectionForms O g baseChange shift


/-- Corollary 1.5 for a flat global holomorphic splitting. -/
theorem flatSplitting_iff_weil_numerical [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) W] [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) (hτ : Function.Injective τ)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = character χ (Additive.ofMul c))
    (monodromy : ∀ a : Principal, (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∃ (ρ : SurfaceGroup genus →* G) (lifts : Fin genus × Bool → A × L)
        (hl : ∀ j, p (lifts j) = ρ (PresentedGroup.of j)), c = deckWord p ρ lifts hl) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  (exists_flat_iff_globalSplitting inverseHol).trans
    (globalSplitting_iff_weil_numerical p c degree character remakDegree adj τ C D genus hτ br alt
      weil azadBiswas ramanathan monodromy)

end Numerical
end NonlinearHodge.PaperGeometry.Weil
