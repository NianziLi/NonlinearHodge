import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothHomModel
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.RelativePatching

/-! # Existence of a global smooth pure connection by patching the standard lifts -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology BigOperators

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f

/-- The local splitting is extended by zero solely to form the weighted sum. -/
def extendedLift (j : ι) (x : X) : Amb x := by
  classical
  exact if hj : x ∈ U.U j then (k.standardSplitting j ⟨x,hj⟩).val else 0

variable (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) X Set.univ)
variable (subord : ρ.IsSubordinate (fun i => (U.U i : Set X)))
include subord

/-- A cut-off local lift is smooth across the boundary of its chart,
since the closed support of its weight lies in that chart. -/
theorem weightedLift_smooth (hinv : k.InverseHolomorphic)
    (regular : ∀ j, (fun y : U.U j => (k.standardSplitting j y).val) ∈
      k.smoothHomForms.regular (U.U j)) (j : ι) :
    (fun y : (⊤ : Opens X) => (ρ j y.val : ℂ) • k.extendedLift j y.val) ∈
      k.smoothHomForms.regular ⊤ := by
  classical
  intro i x hx
  let c := k.chart i
  have hsrc : x.val ∈ c.source := (k.source i).symm ▸ hx
  have ht := c.map_source hsrc
  by_cases hy : x.val ∈ tsupport (ρ j)
  · have hj := subord j hy
    have dec : ∀ w ∈ c.target, MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) c.symm w := by
      intro w hw
      have hu : c.symm w ∈ U.U i := by
        change c.symm w ∈ (U.U i : Set X)
        rw [← k.source i]
        exact c.map_target hw
      have hh := hinv i ⟨_,hu⟩
      change MDifferentiableAt _ _ c.symm (c (c.symm w)) at hh
      rwa [c.right_inv hw] at hh
    have inv := Submersion.smoothAt_of_holomorphicCoordinate c.open_target dec _ ht
    have weight : ContDiffAt ℝ ∞ (fun z => (ρ j (c.symm z) : ℝ)) (c x.val) :=
      contMDiffAt_iff_contDiffAt.mp ((ρ j).contMDiff.contMDiffAt.comp _ inv)
    have sl := regular j i ⟨x.val,hj⟩ hx
    apply (weight.smul sl).congr_of_eventuallyEq
    filter_upwards [k.eventually_inverse_mem (U.U j) i hj hx,
      k.eventually_inverse_mem (U.U i) i hx hx] with z hz hu
    have htop : c.symm z ∈ (⊤ : Opens X) := trivial
    have hz' : (k.chart i).symm z ∈ U.U j := hz
    have hu' : (k.chart i).symm z ∈ U.U i := hu
    simp only [ambientMatrix, extendedLift, hz', hu', dite_eq_left, Opens.mem_top, map_smul,
      and_self, c]
    simpa [ambientMatrix, hz', hu'] using! (IsScalarTower.algebraMap_smul (R := ℝ) ℂ
      (ρ j ((k.chart i).symm z))
      (((HolomorphicFrames.homFrames k.baseFrame k.totalFrame).coord i ⟨_,hu'⟩)
        (k.standardSplitting j ⟨_,hz'⟩).val))
  · have hnull := (isClosed_closure.isOpen_compl.mem_nhds hy)
    have inv := (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds ht))
    have hloc : ∀ᶠ z in 𝓝 (c x.val), c.symm z ∉ tsupport (ρ j) := by
      rw [← c.left_inv hsrc] at hnull
      exact inv hnull
    apply (contDiffAt_const (c := (0 : B →L[ℂ] B × V))).congr_of_eventuallyEq
    filter_upwards [hloc] with z hz
    have wzero : ρ j (c.symm z) = 0 := by
      apply not_not.mp
      exact fun hn => hz (subset_closure hn)
    simp only [ambientMatrix]
    split
    · simp only [show ρ j ((k.chart i).symm z) = 0 from wzero, Complex.ofReal_zero,
        zero_smul, map_zero]
    · rfl

/-- Smooth right inverse of the tangent projection obtained by summing the
cut-off standard holomorphic splittings on the total space. -/
def partitionConnection (hinv : k.InverseHolomorphic)
    (regular : ∀ j, (fun y : U.U j => (k.standardSplitting j y).val) ∈
      k.smoothHomForms.regular (U.U j)) :
    SmoothConnection (E := E) (B := B) (f := f) k.smoothHomForms := by
  classical
  let n (x : X) : Amb x := ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • k.extendedLift i x
  refine ⟨fun x => ⟨n x, ?_⟩, ?_⟩
  · intro v
    have sum : ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) = 1 := by
      exact_mod_cast ρ.sum_finsupport x (Set.mem_univ x)
    dsimp only [n]
    rw [LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, map_smul]
    calc
      _ = ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • v := by
        apply Finset.sum_congr rfl
        intro i hi
        have hx := subord i ((ρ.mem_fintsupport_iff x i).mp
          ((ρ.finsupport_subset_fintsupport x) hi))
        change x ∈ U.U i at hx
        simp only [extendedLift, dite_eq_left hx, (k.standardSplitting i ⟨x,hx⟩).property]
      _ = v := by rw [← Finset.sum_smul, sum, one_smul]
  · apply k.smoothHom_local
    intro x
    obtain ⟨J, hJ, oJ, hx⟩ := mem_nhds_iff.mp (ρ.eventually_finsupport_subset x.val)
    let O : Opens X := ⟨J,oJ⟩
    refine ⟨O, hx, le_top, ?_⟩
    let I := ρ.fintsupport x.val
    have he : restrictFn (F := Amb) (show O ≤ ⊤ from le_top) (fun x => n x.val) =
        ∑ i ∈ I, fun y : O => (ρ i y.val : ℂ) • k.extendedLift i y.val := by
      funext y
      rw [Finset.sum_apply]
      apply Finset.sum_subset (hJ y.property)
      intro i _ hi
      have z : ρ i y.val = 0 := by
        simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support, not_not] using hi
      rw [z, Complex.ofReal_zero, zero_smul]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact k.smoothHomForms.restrict_mem (show O ≤ ⊤ from le_top) _
      (k.weightedLift_smooth ρ subord hinv regular i)

omit subord in
/-- Existence of a pure smooth connection on the holomorphic submersion.
The usual separation and countability assumptions provide the partition. -/
theorem exists_pureConnection [T2Space X] [SigmaCompactSpace X] (C : Calculus k)
    (hm : C.smoothHom = k.smoothHomForms) : Nonempty C.PureConnection := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : IsManifold 𝓘(ℝ,E) ∞ X := Submersion.underlyingRealManifold
  obtain ⟨τ, ht⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,E))
    isClosed_univ (fun i => (U.U i : Set X)) (fun i => (U.U i).isOpen)
    (fun x _ => Set.mem_iUnion.mpr (U.covers x))
  have reg i : (fun y : U.U i => (k.standardSplitting i y).val) ∈ k.smoothHomForms.regular (U.U i) := by
    rw [← hm]
    exact C.holSmooth _ (k.standardRegular C.transitions i)
  let n := k.partitionConnection τ ht C.inverseHol reg
  let m : SmoothConnection (E := E) (B := B) (f := f) C.smoothHom :=
    ⟨n.lift, by rw [hm]; exact n.regular⟩
  exact ⟨⟨m,m⟩⟩

omit subord in
/-- The pure connection from a partition of unity, presented as a
type-preserving splitting of the complexified tangent projection. -/
theorem exists_smoothComplexSplitting [T2Space X] [SigmaCompactSpace X] (C : Calculus k)
    (hm : C.smoothHom = k.smoothHomForms) : Nonempty C.SmoothComplexSplitting :=
  (k.exists_pureConnection C hm).map C.pureConnectionEquiv.symm

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
