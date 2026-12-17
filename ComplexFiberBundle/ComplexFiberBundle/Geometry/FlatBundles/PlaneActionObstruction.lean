import ComplexFiberBundle.Geometry.FlatBundles.PlaneInfinitesimalAction
import ComplexFiberBundle.Geometry.FlatBundles.PlaneAutomorphisms
import ComplexFiberBundle.Geometry.FlatBundles.PlaneFieldVanishing
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Obstruction to a positive-dimensional effective complex Lie action

A fiber identification may conjugate the monodromy. Pulling the action back
to the plane rules out this possibility as well. Only the differential of
multiplication is used. No connectedness of the group is assumed.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

universe u v w x

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℂ,E) 1 G]

/-- No effective holomorphic action contains all three generators. -/
theorem no_action_contains_generators
    (hpos : 0 < Module.finrank ℂ E)
    (hmul : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) (fun p : G × G => p.1 * p.2))
    (φ : G →* Equiv.Perm Plane) (hinj : Function.Injective φ)
    (hact : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,Plane)) 𝓘(ℂ,Plane)
      (fun p : G × Plane => φ p.1 p.2)) :
    ¬ ∀ i, (generatorImages i).val ∈ Set.range φ := by
  intro contains
  let : MulAction G Plane := MulAction.compHom Plane φ
  let : FaithfulSMul G Plane := ⟨fun {_ _} h => hinj (Equiv.ext h)⟩
  obtain ⟨V,hfd,⟨v,hv,hn⟩,hh,hi⟩ := PlaneInfinitesimalAction.exists_invariant hpos hmul hact
  obtain ⟨hm,ht⟩ := generator_pushforwards φ contains V hi
  exact hn (fields_vanish V hh hm ht v hv)

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type x} [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y] [FaithfulSMul G Y]

/-- Any identification of the model fiber with a second complex manifold
transports an effective action to a faithful permutation representation. -/
def actionInFiber (G : Type v) [Group G] [MulAction G Y] (e : Plane ≃ Y) :
    G →* Equiv.Perm Plane where
  toFun g := (e.trans (MulAction.toPerm g)).trans e.symm
  map_one' := by
    apply Equiv.ext
    intro z
    change e.symm ((1 : G) • e z) = z
    rw [one_smul, Equiv.symm_apply_apply]
  map_mul' g h := by
    apply Equiv.ext
    intro z
    change e.symm ((g * h) • e z) = e.symm (g • e (e.symm (h • e z)))
    rw [mul_smul, Equiv.apply_symm_apply]

/-- An intertwiner with another fiber would put all three generators
in the image of a single transported holomorphic group action. -/
theorem no_intertwiner
    (hpos : 0 < Module.finrank ℂ E)
    (hmul : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) (fun p : G × G => p.1 * p.2))
    (hact : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,F)) 𝓘(ℂ,F)
      (fun p : G × Y => p.1 • p.2))
    (e : Plane ≃ Y) (he : MDifferentiable 𝓘(ℂ,Plane) 𝓘(ℂ,F) e)
    (hei : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,Plane) e.symm)
    (a : Fin 3 → G) :
    ¬ ∀ i z, e ((generatorImages i).val z) = a i • e z := by
  intro intertwines
  have hinj : Function.Injective (actionInFiber G e) := by
    intro g h hgh
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Y)
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    apply e.symm.injective
    exact DFunLike.congr_fun hgh z
  have hφ : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,Plane)) 𝓘(ℂ,Plane)
      (fun p : G × Plane => actionInFiber G e p.1 p.2) :=
    hei.comp (hact.comp (mdifferentiable_fst.prodMk (he.comp mdifferentiable_snd)))
  apply no_action_contains_generators hpos hmul (actionInFiber G e) hinj hφ
  intro i
  refine ⟨a i, Equiv.ext fun z => ?_⟩
  exact e.symm_apply_eq.mpr (intertwines i z).symm

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy
