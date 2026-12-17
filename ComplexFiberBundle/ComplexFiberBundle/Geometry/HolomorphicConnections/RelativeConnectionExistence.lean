import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedPatching
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedBaseCurvature
import ComplexFiberBundle.Geometry.ParallelTransport.SaturatedHorizontalLifts
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import ComplexFiberBundle.Geometry.ComplexBundles.HolomorphicHomSmooth

/-! # Relative holomorphic connections from horizontal lifts over base opens -/

set_option Elab.async false
noncomputable section

open CategoryTheory TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)
local notation "F" => (underlyingFibrationMap (k := k))
local notation "Amb" => Ambient (E := E) (B := B) f
local notation "frame" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

/-- The lift on a saturated open, extended by zero outside that open. -/
def saturatedLift (L : BaseObstruction.SaturatedSplittings (X := TopCat.of X) (S := TopCat.of S)
    (underlyingFibrationMap (f := f) (k := k))
    (E := fun x : X => TangentSpace 𝓘(ℂ,E) x) (B := fun x : X => TangentSpace 𝓘(ℂ,B) (f x))
    (p := TangentSequence.projection (E := E) (B := B) f) k.holomorphicSequence κ) (j : κ) (x : X) : Amb x := by
  classical
  exact if h : x ∈ (Opens.map F).obj (L.U j : Opens S) then (L.lift j).val ⟨x,h⟩ else 0

variable (L : BaseObstruction.SaturatedSplittings (X := TopCat.of X) (S := TopCat.of S)
    (underlyingFibrationMap (f := f) (k := k))
    (E := fun x : X => TangentSpace 𝓘(ℂ,E) x) (B := fun x : X => TangentSpace 𝓘(ℂ,B) (f x))
    (p := TangentSequence.projection (E := E) (B := B) f) k.holomorphicSequence κ)
/-- Pulling back one base weight yields a smooth lift on the total space. -/
theorem smooth_weighted_saturatedLift (ρ : SmoothPartitionOfUnity κ 𝓘(ℝ,B) S Set.univ)
    (subord : ρ.IsSubordinate (fun i => (L.U i : Set S))) (hinv : k.InverseHolomorphic) (j : κ) :
    (fun x : (⊤ : Opens X) => (ρ j (f x.val) : ℂ) • saturatedLift (k := k) L j x.val) ∈
      k.smoothHomForms.regular ⊤ := by
  classical
  intro i x hi
  let c := k.chart i
  have hs : x.val ∈ c.source := (k.source i).symm ▸ hi
  have ht := c.map_source hs
  have dec : ∀ w ∈ c.target, MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,B) (f ∘ c.symm) w := by
    intro w hw
    have hu : c.symm w ∈ U.U i := by
      change c.symm w ∈ (U.U i : Set X)
      rw [← k.source i]
      exact c.map_target hw
    have hu' := hinv i ⟨_,hu⟩
    change MDifferentiableAt _ _ c.symm (c (c.symm w)) at hu'
    rw [c.right_inv hw] at hu'
    exact (k.holomorphic (c.symm w)).comp w hu'
  have g := Submersion.smoothAt_of_holomorphicCoordinate c.open_target dec _ ht
  have wgt : ContDiffAt ℝ ∞ (fun z => ρ j (f (c.symm z))) (c x.val) :=
    contMDiffAt_iff_contDiffAt.mp ((ρ j).contMDiff.contMDiffAt.comp _ g)
  by_cases h : f x.val ∈ tsupport (ρ j)
  · have hj : x.val ∈ (Opens.map F).obj (L.U j : Opens S) := subord j h
    have reg := (k.regularPrecomposition.ambient _).2 (L.lift j).property
    have smooth := k.holomorphicHom_le_smoothHom hinv _ reg i ⟨x.val,hj⟩ hi
    apply (wgt.smul smooth).congr_of_eventuallyEq
    filter_upwards [k.eventually_inverse_mem ((Opens.map F).obj (L.U j : Opens S)) i hj hi,
      k.eventually_inverse_mem (U.U i) i hi hi] with z hz hu
    simp only [Atlas.ambientMatrix, saturatedLift, hz, hu, dif_pos, Opens.mem_top,
      and_self, and_true, true_and, map_smul, c]
    have he : k.ambientMatrix ((Opens.map F).obj (L.U j : Opens S)) (L.lift j).val i z =
        (frame).coord i ⟨_,hu⟩ ((L.lift j).val ⟨_,hz⟩) := by
      simp only [Atlas.ambientMatrix, dif_pos (And.intro hz hu)]
    exact (IsScalarTower.algebraMap_smul (R := ℝ) ℂ (ρ j (f ((k.chart i).symm z)))
      ((frame).coord i ⟨_,hu⟩ ((L.lift j).val ⟨_,hz⟩))).trans
        (congrArg (fun A : B →L[ℂ] B × V => ρ j (f ((k.chart i).symm z)) • A) he.symm)
  · have nb : ∀ᶠ z in 𝓝 (c x.val), f (c.symm z) ∉ tsupport (ρ j) := by
      have hy : (f ∘ c.symm) (c x.val) ∉ tsupport (ρ j) := by simpa [c.left_inv hs] using h
      exact g.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hy)
    apply (contDiffAt_const (c := (0 : B →L[ℂ] B × V))).congr_of_eventuallyEq
    filter_upwards [nb] with z hz
    have wz : ρ j (f (c.symm z)) = 0 := not_not.mp (fun hn => hz (subset_closure hn))
    simp only [Atlas.ambientMatrix]
    split
    · simp only [show ρ j (f ((k.chart i).symm z)) = 0 from wz, Complex.ofReal_zero,
        zero_smul, map_zero]
    · rfl

omit [IsManifold 𝓘(ℂ,B) 1 S] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Restricting a holomorphic local Hom section to each vertical slice
gives holomorphic coefficients in every adapted chart. -/
theorem holomorphic_saturatedLift (hinv : k.InverseHolomorphic) (i : ι) (x : U.U i) (j : κ)
    (hj : f x.val ∈ L.U j) (b : B) (φ : Module.Dual ℂ V) :
    let p := k.chart i x.val
    DifferentiableAt ℂ (fun z => localLiftComponent (k := k) (saturatedLift (k := k) L) j i b φ (p.1,z)) p.2 := by
  classical
  let c := k.chart i
  let p := c x.val
  have hs : x.val ∈ c.source := (k.source i).symm ▸ x.property
  have ht := c.map_source hs
  let J : Opens X := (Opens.map F).obj (L.U j : Opens S)
  have hx : x.val ∈ J := hj
  have hp : p ∈ c.target ∩ c.symm ⁻¹' (J : Set X) :=
    ⟨ht, by change c.symm (c x.val) ∈ J; rwa [c.left_inv hs]⟩
  have hN := (c.isOpen_inter_preimage_symm J.isOpen).mem_nhds hp
  have hr := (k.regularPrecomposition.ambient _).2 (L.lift j).property
  have dm := (k.differentiableOn_ambientMatrix hinv J _ hr i).differentiableAt hN
  have ins := (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  have dg := (((k.tests hinv).component i (b,φ)).differentiableAt.comp p dm).comp p.2 ins.differentiableAt
  apply dg.congr_of_eventuallyEq
  filter_upwards [ins.continuousAt.tendsto hN] with z hz
  have hu : c.symm (p.1,z) ∈ U.U i := by
    change c.symm (p.1,z) ∈ (U.U i : Set X)
    rw [← k.source i]
    exact c.map_target hz.1
  have hu' : (k.chart i).symm (p.1,z) ∈ U.U i := hu
  have hJ : (k.chart i).symm (p.1,z) ∈ (Opens.map F).obj (L.U j : Opens S) := hz.2
  change localLiftComponent (k := k) (saturatedLift L) j i b φ (p.1,z) =
    ((k.tests hinv).component i (b,φ)) (k.ambientMatrix J (L.lift j).val i (p.1,z))
  have hz' : (p.1,z) ∈ (k.chart i).target := hz.1
  have hJU : (k.chart i).symm (p.1,z) ∈ J ∧ (k.chart i).symm (p.1,z) ∈ U.U i := ⟨hJ,hu'⟩
  simp only [localLiftComponent, saturatedLift, Atlas.ambientMatrix, dif_pos hz', dif_pos hJ, dif_pos hJU]
  rfl

include L in
/-- A base partition patches holomorphic local right inverses to a
relatively holomorphic connection, without any condition on the total
space beyond the adapted manifold charts. -/
theorem exists_relative_of_saturated [T2Space S] [SigmaCompactSpace S]
    (model : C.smoothHom = k.smoothHomForms) :
    ∃ n : C.PureConnection, C.RelativelyHolomorphic n := by
  classical
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  letI : IsManifold 𝓘(ℝ,B) ∞ S := Submersion.underlyingRealManifold
  obtain ⟨τ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,B))
    isClosed_univ (fun i => (L.U i : Set S)) (fun i => (L.U i : Opens S).isOpen)
    (fun s _ => Set.mem_iUnion.mpr (L.covers s))
  have H : C.ProductLiftData τ (saturatedLift (k := k) L) := by
    have mem (x : X) (i : κ) (hi : i ∈ τ.finsupport (f x)) : f x ∈ L.U i :=
      sub i ((τ.mem_fintsupport_iff _ _).mp ((τ.finsupport_subset_fintsupport _) hi))
    refine ⟨?_, by rw [model]; exact k.smoothHom_local, ?_, ?_⟩
    · intro x i hi v
      have inside : x ∈ (Opens.map F).obj (L.U i : Opens S) := mem x i hi
      simpa only [saturatedLift, dif_pos inside] using!
        congrArg (fun A : _ →ₗ[ℂ] _ => A v) (L.right i ⟨x,inside⟩)
    · intro j
      rw [model]
      exact smooth_weighted_saturatedLift (k := k) L τ sub C.inverseHol j
    · intro i x j hj
      exact holomorphic_saturatedLift (k := k) L C.inverseHol i x j (mem x.val j hj)
  exact ⟨_,C.patchedConnection_relative τ (saturatedLift (k := k) L) H⟩

/-- Refinements of whole bundle product charts supply the required local
splittings by gluing standard horizontal lifts before patching on the base. -/
theorem exists_relative_of_baseProductCover [T2Space S] [SigmaCompactSpace S]
    (model : C.smoothHom = k.smoothHomForms) (P : Atlas.BaseProductCover (κ := κ) k) :
    ∃ n : C.PureConnection, C.RelativelyHolomorphic n :=
  exists_relative_of_saturated C (P.saturatedSplittings F rfl C.transitions) model

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus