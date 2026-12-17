import ComplexFiberBundle.Geometry.FlatBundles.PlaneActionObstruction
import ComplexFiberBundle.Geometry.FlatBundles.PlaneSuspension

/-! # A complete flat holomorphic bundle not induced by an effective Lie action

The example opening the subsection on harmonic maps to the space of Kähler
metrics. The base is the complex line minus 1, 2, 3 with base point zero.
The fiber is ℂ². Its monodromy contains M, T₁ and T_{√2}.
-/

noncomputable section

open CategoryTheory NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

universe u v w x

/-- The representation for the chosen generating triple. -/
def rho (s : Fin 3 → Loops) (hs : Generates s) : Loops →* PlaneAut :=
  Cuts.liftImages s hs generatorImages

theorem rho_generator (s : Fin 3 → Loops) (hs : Generates s) (i : Fin 3) :
    rho s hs (s i) = generatorImages i := Cuts.liftImages_apply s hs generatorImages i

/-- This also excludes a different holomorphic model of the fiber. The
intertwiner is an arbitrary biholomorphism. The group is allowed to have
infinitely many components. The dimension bound is on its complex model E. -/
def AvoidsEffectiveLieActions (A : ComplexManifold.Representations Loops) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (G : Type v) [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℂ,E) ∞ G],
    0 < Module.finrank ℂ E →
    ∀ (F : Type w) [NormedAddCommGroup F] [NormedSpace ℂ F]
      (Y : Type x) [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y] [FaithfulSMul G Y],
      MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,F)) 𝓘(ℂ,F) (fun p : G × Y => p.1 • p.2) →
      ∀ (σ : Loops →* G) (e : A.V.carrier ≃ Y), MDifferentiable 𝓘(ℂ,A.V.model) 𝓘(ℂ,F) e →
        MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,A.V.model) e.symm →
        ¬ ∀ γ z, e ((A.ρ γ).asHom.toFun z) = σ γ • e z

abbrev NoEffectiveLieFactorization (r : Loops →* PlaneAut) : Prop :=
  AvoidsEffectiveLieActions.{u,v,w,x} (planeAction r)

/-- A change of fiber identification preserves the obstruction. -/
theorem obstruction_of_iso {A B : ComplexManifold.Representations Loops}
    (i : A ≅ B) (h : AvoidsEffectiveLieActions.{u,v,w,x} B) :
    AvoidsEffectiveLieActions.{u,v,w,x} A := by
  intro E _ _ _ G _ _ _ _ hpos F _ _ Y _ _ _ _ hact σ e he hei hσ
  let c : B.V.carrier ≃ A.V.carrier := {
    toFun := i.inv.hom.toFun
    invFun := i.hom.hom.toFun
    left_inv := fun b => congrArg (fun m : B ⟶ B => m.hom.toFun b) i.inv_hom_id
    right_inv := fun a => congrArg (fun m : A ⟶ A => m.hom.toFun a) i.hom_inv_id }
  apply h E G hpos F Y hact σ (c.trans e)
    (he.comp i.inv.hom.holomorphic) (i.hom.hom.holomorphic.comp hei)
  intro γ z
  have heq : c ((B.ρ γ).asHom.toFun z) = (A.ρ γ).asHom.toFun (c z) :=
    congrArg (fun f : B.V ⟶ A.V => f.toFun z) (i.inv.comm γ)
  exact (congrArg e heq).trans (hσ γ (c z))

/-- Only containment of the three automorphisms in the monodromy image is
needed for the obstruction. -/
theorem noEffectiveLieFactorization {r : Loops →* PlaneAut}
    (h : ∀ i, generatorImages i ∈ Set.range r) :
    NoEffectiveLieFactorization.{u,v,w,x} r := by
  intro E _ _ _ G _ _ _ _ hpos F _ _ Y _ _ _ _ hact σ e he hei hσ
  choose a ha using h
  have hmul := (contMDiff_mul (G := G) 𝓘(ℂ,E) ∞).mdifferentiable (by simp)
  apply no_intertwiner hpos hmul hact e he hei (fun i => σ (a i))
  intro i z
  change e ((generatorImages i).val z) = σ (a i) • e z
  rw [← ha i]
  exact hσ (a i) z

/-- Any chosen free generators give the stated holomorphic suspension.
The action on its actual fiber over zero is compared with r by
HasCompleteSuspension, including the horizontal endpoint identity. -/
theorem suspension_of_generators (s : Fin 3 → Loops) (hs : Generates s) :
    (∀ i, rho s hs (s i) = generatorImages i) ∧
    (∀ r : Loops →* PlaneAut, (∀ i, r (s i) = generatorImages i) → r = rho s hs) ∧
    HasCompleteSuspension (rho s hs) ∧
    NoEffectiveLieFactorization.{u,v,w,x} (rho s hs) := by
  refine ⟨rho_generator s hs, ?_, hasCompleteSuspension _, ?_⟩
  · exact fun r hr => Cuts.hom_ext hs fun i => (hr i).trans (rho_generator s hs i).symm
  · exact noEffectiveLieFactorization fun i => ⟨s i, rho_generator s hs i⟩

attribute [local instance] connectedBase

/-- A complete flat holomorphic bundle over ℂ ∖ {1, 2, 3} whose monodromy
cannot come from any positive finite-dimensional complex Lie group acting
effectively and holomorphically on the fiber. -/
theorem completeFlatBundleWithoutLieFactorization :
    ∃ X : CompleteBundle puncturedBase, X.fiber = planeFiber ∧
      ∃ (s : Fin 3 → Loops) (r : Loops →* PlaneAut),
        (∃ b : FreeGroup (Fin 3) ≃* Loops, ∀ i, b (FreeGroup.of i) = s i) ∧
        r (s 0) = M ∧ r (s 1) = T 1 ∧ r (s 2) = T (Real.sqrt 2 : ℂ) ∧
        (∃ e : (restriction puncturedBase basepoint).obj X ≅ planeAction r,
          ∀ (γ : Path basepoint basepoint) (p : Slice X basepoint),
            e.hom.hom.toFun (loopEndpoint X basepoint γ p) =
              (r (loopClass (S := puncturedBase) basepoint γ)).val (e.hom.hom.toFun p)) ∧
        AvoidsEffectiveLieActions.{u,v,w,x} ((restriction puncturedBase basepoint).obj X) := by
  obtain ⟨s, hs, hb⟩ := Cuts.exists_free_generators
  obtain ⟨hi, -, ⟨X, hX, e, hγ⟩, hno⟩ := suspension_of_generators.{u,v,w,x} s hs
  exact ⟨X, hX, s, rho s hs, hb, hi 0, hi 1, hi 2, ⟨e, hγ⟩, obstruction_of_iso e hno⟩

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy
end
