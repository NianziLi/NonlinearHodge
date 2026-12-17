import ComplexFiberBundle.Geometry.WeilCriterion.WeilProductCover

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open NonlinearHodge.PaperGeometry.Weil
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private identityComponentOfCenter subgroupAllOfNeighborhood from ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel

variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    [ConnectedSpace S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [ChartedSpace F S] [LieGroup 𝓘(ℂ,F) ⊤ S]
    {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (i : L ≃ₗ[ℂ] F) (hbracket : (originChart F S).Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
include hbracket hr in
/-- The universal covering group of the connected semisimple factor has
finite kernel: specialize the derived-cover theorem to zero torus rank. -/
theorem semisimpleFiniteKernel {U : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [SimplyConnectedSpace U] (u : U →* S) (hu : IsCoveringMap u) :
    Finite u.ker := by
  let q : (Fin 0 → ℂ)ˣ × S →* S := MonoidHom.snd _ _
  have hf : Finite q.ker := by
    have : Subsingleton q.ker := by
      constructor
      intro x y
      apply Subtype.ext
      exact Prod.ext (Subsingleton.elim _ _) ((show x.val.2 = 1 from x.property).trans
        (show y.val.2 = 1 from y.property).symm)
    infer_instance
  have hq : Surjective q ∧ Continuous q ∧ IsOpenMap q ∧ Finite q.ker ∧
      (∀ y : (Fin 0 → ℂ)ˣ × S, q y = 1 →
        ∀ x : (Fin 0 → ℂ)ˣ × S, y * x = x * y) ∧
      ContDiffAt ℂ ⊤ (fun p : (Fin 0 → ℂ) × F =>
        chartAt F (1 : S)
          (q (complexTorusExponential p.1,(originChart F S).pt p.2))) 0 := by
    refine ⟨fun s => ⟨(1,s),rfl⟩, continuous_snd, isOpenMap_snd, hf, ?_, ?_⟩
    · intro y hy x
      have hy' : y = 1 := Prod.ext (Subsingleton.elim _ _) hy
      rw [hy', one_mul, mul_one]
    · let c := originChart F S
      let e := chartAt F (1 : S)
      have ht : Tendsto (fun p : (Fin 0 → ℂ) × F => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
      have hd : ContDiffAt ℂ ⊤ (fun p : (Fin 0 → ℂ) × F => p.2 + e 1) 0 :=
        contDiffAt_snd.add contDiffAt_const
      apply hd.congr_of_eventuallyEq
      filter_upwards [ht.eventually c.read_pt] with p hp
      change e (c.pt p.2) = p.2 + e 1
      exact sub_eq_iff_eq_add.mp hp
  let D := MatrixLie.words S
  obtain ⟨Z,hZ⟩ := identityComponentOfCenter S
  obtain ⟨_,_,⟨g,d,hpt,had,_⟩,_⟩ :=
    reductiveUniversalCoverProduct.{_, _, 0, 0, 0, 0, 0, 0, _, _, _}
      (F := F) 0 i hbracket hr q hq Z hZ
  let c := originChart F S
  have near : ∀ᶠ x : S in 𝓝 1, x ∈ D := by
    have ht : Tendsto (fun x : S => ((0 : Fin 0 → ℂ),c.read x)) (𝓝 1) (𝓝 0) := by
      exact (continuousAt_const.tendsto.prodMk_nhds c.toZero)
    filter_upwards [ht.eventually had.2.2.2.2.2.2.1, c.pt_read] with x hx hy
    have hp : g.pt (0,c.read x) ∈ D := hx.mpr rfl
    rw [hpt] at hp
    change c.pt (c.read x) ∈ D at hp
    rwa [hy] at hp
  have hD := subgroupAllOfNeighborhood D near
  let e : S ≃ₜ D :=
    { toFun := fun x => ⟨x,hD x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  let v := u.codRestrict D (fun x => hD (u x))
  have hv : IsCoveringMap v := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ((hu y).homeomorph_comp e).to_isEvenlyCovered_preimage
  obtain ⟨_,_,hvf,_⟩ := finiteDerivedCoverKernel (F := F) 0 i hbracket hr q hq u hu
    v hv id continuous_id rfl (fun _ => rfl)
  let k : u.ker → v.ker := fun x => ⟨x.val, Subtype.ext x.property⟩
  exact Finite.of_injective k fun x y h =>
    Subtype.ext (congrArg (fun t : v.ker => t.val) h)

end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
