import ComplexFiberBundle.Geometry.FlatBundles.CompletePrincipalMonodromy
import ComplexFiberBundle.Geometry.WeilCriterion.WeilFundamentalCriterion

/-! # The Weil criterion and principal parallel transport -/

noncomputable section

open TopologicalSpace ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open CoverDolbeault AdaptedFrames
open FlatCharts

variable {G : Type} [Group G]

/-- The based monodromy of a complete principal splitting in a presentation
of the fundamental group of the base surface. -/
def principalSurfaceRepresentation {B : ComplexManifold} [LocallyPathConnectedSpace B.carrier]
    (X : CompleteBundle B) (R : X.PrincipalRightAction (G := G))
    {genus : ℕ} {s : B.carrier} (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus) :
    SurfaceGroup genus →* G :=
  (X.principalMonodromy R s).comp presentation.symm.toMonoidHom

section SurfaceClass

variable {A L : Type} [CommGroup A] [Group L]
  [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)] [SimplyConnectedSpace (A × L)]
  [TopologicalSpace G]
  (p : A × L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  {B : ComplexManifold} [LocallyPathConnectedSpace B.carrier]
  (X : CompleteBundle B) (R : X.PrincipalRightAction (G := G))
  {genus : ℕ} {s : B.carrier} (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)

private def liftPrincipalGenerator (j : Fin genus × Bool) : A × L :=
  (onto (principalSurfaceRepresentation X R presentation (PresentedGroup.of j))).choose

omit [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)] [SimplyConnectedSpace (A × L)]
  [TopologicalSpace G] in
private theorem liftPrincipalGenerator_spec (j : Fin genus × Bool) :
    p (liftPrincipalGenerator p onto X R presentation j) =
      principalSurfaceRepresentation X R presentation (PresentedGroup.of j) :=
  (onto (principalSurfaceRepresentation X R presentation (PresentedGroup.of j))).choose_spec

/-- The element of `π₁(G, 1)` computed from actual principal monodromy by
lifting the surface generators. -/
def principalSurfaceClass : FundamentalGroup G (1 : G) :=
  surfaceFundamentalClass p cover onto (principalSurfaceRepresentation X R presentation)
    (liftPrincipalGenerator p onto X R presentation)
    (liftPrincipalGenerator_spec p onto X R presentation)

/-- Any choice of lifted generators computes the same class. -/
theorem principalSurfaceClass_eq
    (lifts : Fin genus × Bool → A × L)
    (hl : ∀ j, p (lifts j) = principalSurfaceRepresentation X R presentation (PresentedGroup.of j)) :
    principalSurfaceClass p cover onto X R presentation =
      surfaceFundamentalClass p cover onto (principalSurfaceRepresentation X R presentation) lifts hl :=
  surfaceFundamentalClass_independent p cover onto (principalSurfaceRepresentation X R presentation)
    _ lifts _ hl

/-- Vanishing of the class is equivalent to lifting the actual
based monodromy through the simply connected structure group. -/
theorem principalSurfaceClass_eq_one_iff_lift :
    principalSurfaceClass p cover onto X R presentation = 1 ↔
      ∃ ρ : FundamentalGroup B.carrier s →* A × L, p.comp ρ = X.principalMonodromy R s := by
  let e := fundamentalGroupEquivCoverKernel p cover onto
  change e.symm (deckWord p (principalSurfaceRepresentation X R presentation)
    (liftPrincipalGenerator p onto X R presentation)
    (liftPrincipalGenerator_spec p onto X R presentation)) = 1 ↔ _
  rw [← e.symm.map_one, e.symm.injective.eq_iff,
    deckWord_eq_one_iff_lift p (covering_kernel_le_center p cover)]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.comp presentation.toMonoidHom, ?_⟩
    ext a
    simpa only [MonoidHom.comp_apply, principalSurfaceRepresentation, MulEquiv.coe_toMonoidHom,
      presentation.symm_apply_apply] using DFunLike.congr_fun hρ (presentation a)
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.comp presentation.symm.toMonoidHom, ?_⟩
    apply DFunLike.ext
    intro a
    exact DFunLike.congr_fun hρ (presentation.symm a)

/-- The surface class of the principal parallel transport is torsion
under the finite-kernel condition on the semisimple factor. -/
theorem principalSurfaceClass_is_torsion [Finite (p.comp (MonoidHom.inr A L)).ker] :
    IsOfFinOrder (principalSurfaceClass p cover onto X R presentation) :=
  surfaceFundamentalClass_is_torsion p cover onto (principalSurfaceRepresentation X R presentation)
    (liftPrincipalGenerator p onto X R presentation)
    (liftPrincipalGenerator_spec p onto X R presentation)

end SurfaceClass

section Criterion

variable {X E V ι κ P W A L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Module (MonoidAlgebra ℂ G) P] [Module (MonoidAlgebra ℂ G) W]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G) W]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : ComplexManifold} [ChartedSpace ℂ B.carrier] [LocallyPathConnectedSpace B.carrier]
  {f : X → B.carrier} {U : OpenCover X ι} {k : Atlas (E := E) (B := ℂ) f U V}
  {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G}
  {baseChange : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → P}
  [CommGroup A] [Group L] [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)]
  [SimplyConnectedSpace (A × L)] [TopologicalSpace G] [LocallyPathConnectedSpace G]
  (p : A × L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (c : FundamentalGroup G (1 : G))
  {I M : Type*} (degree : M → ℤ) (character : M → G →ₜ* ℂˣ)
  (remakDegree : I → ℤ) (adj : Prop) (τ : P →ₗ[MonoidAlgebra ℂ G] W)
  (C : ActionCharts k O g baseChange (fun i j s v => τ (shift i j s v)))

local notation "Principal" => ConnectionForms O g baseChange shift

/-- Corollaries 1.5 and 3.24 using the monodromy constructed from
principal parallel transport. The geometric realization of the flat
connection forms and comparison of the characteristic class with the
lifted surface relation are explicit inputs. -/
theorem flatSplitting_iff_weil_principalTransport [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) W] [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) {s : B.carrier}
    (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)
    (hτ : Function.Injective τ) (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (realize : ∀ a : Principal, (∀ i x u v, principalCurvature a br i x u v = 0) →
      Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G))
    (compareClass : ∀ (a : Principal) (h : ∀ i x u v, principalCurvature a br i x u v = 0),
      c = principalSurfaceClass p cover onto (realize a h).1 (realize a h).2 presentation) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c := by
  apply flatSplitting_iff_weil_fundamentalGroup p cover onto c degree character remakDegree adj τ C
    inverseHol D genus hτ br alt weil azadBiswas ramanathan
  intro a h
  let Y := (realize a h).1
  let R := (realize a h).2
  exact ⟨principalSurfaceRepresentation Y R presentation,
    liftPrincipalGenerator p onto Y R presentation,
    liftPrincipalGenerator_spec p onto Y R presentation, compareClass a h⟩

end Criterion

end NonlinearHodge.PaperGeometry.Weil
