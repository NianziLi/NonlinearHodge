import ComplexFiberBundle.Geometry.WeilCriterion.WeilFlatCriterion
import ComplexFiberBundle.Algebra.LieGroups.ComplexUnitsWinding

/-! # The numerical criterion with actual fundamental groups -/

noncomputable section
open TopologicalSpace ContinuousMonoidHom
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
  [CommGroup A] [Group L] [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)]
  [SimplyConnectedSpace (A × L)] [TopologicalSpace G] [LocallyPathConnectedSpace G]
  (p : A × L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (c : FundamentalGroup G (1 : G))
  {I M : Type*} (degree : M → ℤ) (character : M → G →ₜ* ℂˣ)
  (remakDegree : I → ℤ) (adj : Prop) (τ : P →ₗ[MonoidAlgebra ℂ G] W)
  (C : ActionCharts k O g baseChange (fun i j s v => τ (shift i j s v)))

local notation "Principal" => ConnectionForms O g baseChange shift



/-- Corollaries 1.5 and 3.24 with the characteristic class in the
topological fundamental group. The map induced by each character is
constructed from the actual covers and winding number. The degree
comparison, the cited connection criteria, and identification of the
characteristic class with the lifted surface relation are explicit inputs. -/
theorem flatSplitting_iff_weil_fundamentalGroup [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) W] [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) (hτ : Function.Injective τ)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (monodromy : ∀ a : Principal, (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∃ (ρ : SurfaceGroup genus →* G) (lifts : Fin genus × Bool → A × L)
        (hl : ∀ j, p (lifts j) = ρ (PresentedGroup.of j)),
          c = surfaceFundamentalClass p cover onto ρ lifts hl) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c := by
  let e := fundamentalGroupEquivCoverKernel p cover onto
  let χker (χ : M) := (characterWindingHom p cover onto (character χ)).comp
    (MulEquiv.toAdditive e.symm).toAddMonoidHom
  have deg (χ : M) : degree χ = χker χ (Additive.ofMul (e c)) := by
    change degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul (e.symm (e c)))
    rw [e.symm_apply_apply]
    exact ramanathan χ
  have mon (a : Principal) (h : ∀ i x u v, principalCurvature a br i x u v = 0) :
      ∃ (ρ : SurfaceGroup genus →* G) (lifts : Fin genus × Bool → A × L)
        (hl : ∀ j, p (lifts j) = ρ (PresentedGroup.of j)), e c = deckWord p ρ lifts hl := by
    obtain ⟨ρ,lifts,hl,eq⟩ := monodromy a h
    exact ⟨ρ,lifts,hl,(congrArg e eq).trans (e.apply_symm_apply _)⟩
  have crit := flatSplitting_iff_weil_numerical p (e c) degree χker remakDegree adj τ C
    inverseHol D genus hτ br alt weil azadBiswas deg mon
  have efin := e.injective.isOfFinOrder_iff (f := e.toMonoidHom) (x := c)
  exact crit.trans (and_congr_right fun _ => efin)

end NonlinearHodge.PaperGeometry.Weil
