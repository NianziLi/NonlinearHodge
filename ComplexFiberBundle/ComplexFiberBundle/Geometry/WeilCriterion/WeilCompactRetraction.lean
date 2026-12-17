import ComplexFiberBundle.Algebra.LieAlgebras.ReductiveComplexGroup
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Batteries.Tactic.OpenPrivate

/-! Compact averaging for the paper's actual reductive group.
Only uniqueness of extension into a general linear group is needed. -/

noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.Reductive
open ComplexFiberBundle.Algebra.LieGroups.CentralCover
namespace NonlinearHodge.PaperGeometry.Weil.Associated
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
open private compactRetract linearRetract productRep conjugateRep shear
  finiteOperators repOp repOp_smooth repUnits from
  ComplexFiberBundle.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
open private analyticHom realSmooth realFromComplex realFromComplex_eq from
  ComplexFiberBundle.Algebra.LieAlgebras.ReductiveComplexGroup

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group K]
    [TopologicalSpace K] [ChartedSpace E K] {j : K →* G.carrier}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

private theorem repRegular (e : V ≃ₗ[ℂ] W) (R : HolRep G V) :
    ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,W →L[ℂ] W) ⊤ (repUnits e R) := by
  let : FiniteDimensional ℂ (W →L[ℂ] W) := finiteOperators W
  apply analyticHom
  have hs : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,W →L[ℂ] W) ∞ (repOp e R) := by
    intro x
    have hc : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
        (frame G x) (frame G x).source := contMDiffOn_chart
    have hm := hc.contMDiffAt ((frame G x).open_source.mem_nhds (here G x))
    have hd : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,W →L[ℂ] W) ∞
        (fun z => repOp e R (back G x z)) (frame G x x) :=
      contMDiffAt_iff_contDiffAt.mpr (repOp_smooth e R x)
    apply (hd.comp x hm).congr_of_eventuallyEq
    filter_upwards [(frame G x).open_source.mem_nhds (here G x)] with y hy
    exact congrArg (repOp e R) ((frame G x).left_inv hy).symm
  have hu : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,W →L[ℂ] W) ∞ (repUnits e R) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hs
  exact hu.mdifferentiable (by simp)

/-- The universal property is applied to actual complex Lie group maps
into the units of a finite-dimensional endomorphism algebra. -/
private theorem restrictionCoordinates (hj : ComplexificationMap E K G j)
    (e : V ≃ₗ[ℂ] W) (R T : HolRep G V)
    (agree : ∀ k v, R.act (j k) v = T.act (j k) v) (g : G.carrier) (v : V) :
    R.act g v = T.act g v := by
  let : FiniteDimensional ℂ (W →L[ℂ] W) := finiteOperators W
  have hr := repRegular e R
  have ht := repRegular e T
  have he : (repUnits e R).comp j = (repUnits e T).comp j := by
    apply MonoidHom.ext
    intro k
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro w
    change e (R.act (j k) (e.symm w)) = e (T.act (j k) (e.symm w))
    rw [agree]
  have hm := (realSmooth hr).comp hj.1
  rw [realFromComplex_eq (W →L[ℂ] W)] at hm
  let : SecondCountableTopology (W →L[ℂ] W) := by
    let z := (Module.finBasis ℂ (W →L[ℂ] W)).equivFun.toContinuousLinearEquiv
    exact z.toHomeomorph.isInducing.secondCountableTopology
  let : SecondCountableTopology (W →L[ℂ] W)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hu := hj.2 (W →L[ℂ] W) (W →L[ℂ] W)ˣ (chartChanges ℂ _ _ ⊤)
    (contMDiff_mul _ _) (contMDiff_inv _ _) ((repUnits e R).comp j) hm
  have hrt : repUnits e R = repUnits e T := hu.unique ⟨hr,rfl⟩ ⟨ht,he.symm⟩
  have h := congrArg (fun a : (W →L[ℂ] W)ˣ => a.val (e v)) (DFunLike.congr_fun hrt g)
  change e (R.act g (e.symm (e v))) = e (T.act g (e.symm (e v))) at h
  rw [e.symm_apply_apply] at h
  exact e.injective h

theorem extend_commuting [FiniteDimensional ℂ V]
    (hj : ComplexificationMap E K G j) (T : HolRep G V) (a : V ≃ₗ[ℂ] V)
    (hk : ∀ k v, a (T.act (j k) v) = T.act (j k) (a v)) (g : G.carrier) (v : V) :
    a (T.act g v) = T.act g (a v) := by
  have h (k : K) (w : V) : (conjugateRep T a).act (j k) w = T.act (j k) w := by
    change a (T.act (j k) (a.symm w)) = _
    rw [hk,a.apply_symm_apply]
  have h' := restrictionCoordinates hj (Module.finBasis ℂ V).equivFun
    (conjugateRep T a) T h g (a v)
  change a (T.act g (a.symm (a v))) = T.act g (a v) at h'
  rw [a.symm_apply_apply] at h'
  exact h'

theorem extend_intertwiner [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (hj : ComplexificationMap E K G j) (R : HolRep G U) (T : HolRep G V)
    (q : V →ₗ[ℂ] U) (hk : ∀ k v, q (T.act (j k) v) = R.act (j k) (q v)) :
    Intertwines T R q := by
  have hs (k : K) (x : U × V) :
      shear q ((productRep R T).act (j k) x) = (productRep R T).act (j k) (shear q x) := by
    apply Prod.ext
    · change R.act (j k) x.1 + q (T.act (j k) x.2) = R.act (j k) (x.1 + q x.2)
      rw [map_add,hk]
    · rfl
  intro g v
  have h := extend_commuting hj (productRep R T) (shear q) hs g (0,v)
  have a := congrArg Prod.fst h
  change R.act g 0 + q (T.act g v) = R.act g (0 + q v) at a
  simpa only [map_zero,zero_add] using a

/-- Equivariant retraction of any injective holomorphic intertwiner.
The compact real group is obtained from Definition 2.34. -/
theorem retract_of_reductive [ConnectedSpace G.carrier]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (red : IsReductiveComplexGroup G) (R : HolRep G U) (T : HolRep G V)
    (i : U →ₗ[ℂ] V) (hi : Intertwines R T i) (inj : Function.Injective i) :
    ∃ q : V →ₗ[ℂ] U, (∀ u, q (i u) = u) ∧ Intertwines T R q := by
  obtain ⟨F,H,nF,cF,_,gH,tH,ht,h₂,hc,hh,_,_,j,hj⟩ :=
    (isReductiveComplexGroup_iff_complexification_of_connected G).mp red
  let : NormedAddCommGroup F := nF
  let : NormedSpace ℝ F := cF
  let : Group H := gH
  let : TopologicalSpace H := tH
  let : IsTopologicalGroup H := ht
  let : T2Space H := h₂
  let : CompactSpace H := hc
  let : ChartedSpace F H := hh
  obtain ⟨p,hp⟩ := linearRetract i inj
  obtain ⟨q,hq,hk⟩ := compactRetract R T j hj.1.continuous i hi p hp
  exact ⟨q,hq,extend_intertwiner hj R T q hk⟩

end NonlinearHodge.PaperGeometry.Weil.Associated
