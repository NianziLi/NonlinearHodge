import NonlinearBKNMorphism.Geometry.Subbundles.OperatorChange
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveConnection

/-!
# Degree of the projective section of a line in a vector atlas

The preferred frame of the bundle is chosen to agree with that of
the matrix calculation. Vector coordinate changes, the total space,
its tautological line and the local connection matrices therefore
refer to the same frames.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector

open Subbundles.Adapted

variable {E U Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (e : OrthonormalBasis (U ⊕ Z) ℂ E)


open Subfibrations.ImmersedFamily.Projective

namespace Atlas

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {S ι : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {A : Atlas B S E ι} {i j : ι} {s : S}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (d : OrthonormalBasis U ℂ G) (J : G →ₗᵢ[ℂ] E)

omit [FiniteDimensional ℂ G] in
theorem lower_zero (h : ∀ v, A.coordChange i j s (J v) ∈ Set.range J)
    (hj : ∀ u, J (d u) = e (.inl u)) :
    (matrixOf e (A.coordChange i j s)).toBlocks₂₁ = 0 := by
  ext a b
  change matrixOf e (A.coordChange i j s) (.inr a) (.inl b) = 0
  rw [matrixOf_apply,← hj]
  obtain ⟨v,hv⟩ := h (d b)
  rw [← hv,← d.toBasis.sum_repr v,map_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [map_smul,inner_smul_right,OrthonormalBasis.coe_toBasis,hj,
    e.orthonormal.2 (show Sum.inr a ≠ (Sum.inl u : U ⊕ Z) by simp)]
  exact mul_zero _

theorem matrix_reverse (ha : A.UnitaryFrames)
    (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) :
    matrixOf e (A.coordChange j i s) = (matrixOf e (A.coordChange i j s))ᴴ := by
  let r := ha.rotation i j s
  ext a b
  rw [conjTranspose_apply,matrixOf_apply,matrixOf_apply]
  change ⟪e a,A.coordChange j i s (e b)⟫_ℂ = (starRingEnd ℂ) ⟪e b,A.coordChange i j s (e a)⟫_ℂ
  rw [inner_conj_symm,← r.inner_map_map,
    show r (e a) = _ from ha.rotation_apply hi hj (e a),
    show r (A.coordChange j i s (e b)) = _ from ha.rotation_apply hi hj _,
    A.change_inverse hj hi]

omit [FiniteDimensional ℂ G] in
theorem aligned_of_preserves (ha : A.UnitaryFrames)
    (h : ∀ i j s, s ∈ A.baseSet i ∩ A.baseSet j → ∀ v,
      A.coordChange i j s (J v) ∈ Set.range J)
    (hj : ∀ u, J (d u) = e (.inl u)) : A.Aligned e := by
  intro i j s hs
  have hlo := lower_zero e d J (h i j s hs) hj
  have hhi := lower_zero e d J (h j i s ⟨hs.2,hs.1⟩) hj
  have hhi' : (matrixOf e (A.coordChange i j s)).toBlocks₁₂ = 0 := by
    rw [matrix_reverse e ha hs.2 hs.1]
    exact (congrArg Matrix.conjTranspose hhi).trans Matrix.conjTranspose_zero
  exact (fromBlocks_toBlocks (matrixOf e (A.coordChange i j s))).symm.trans
    (by rw [hhi',hlo];rfl)

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]

local instance realBaseSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (L : A.Connection) (T : A.Higgs)
    (ha : A.UnitaryFrames) (hd : A.Aligned e) {m : ℕ}
    (hr : Module.finrank ℂ E = m+1)

def inGauges : ProjectiveData B S E ι m :=
  let H := adaptedGauges e L T ha hd
  { frames := { A with indexAt := H.atPoint, mem_baseSet_at := H.mem }
    unitary := ha
    rank := hr }

theorem connection_action (hl : L.Metric) (s : S) (v : B) :
    let H := adaptedGauges e L T ha hd
    Gauges.action e (H.connection (H.atPoint s) s v) = L.form (H.atPoint s) s v := by
  let H := adaptedGauges e L T ha hd
  let i := H.atPoint s
  change Gauges.action e (skew (matrixPart e (L.form i s) v)) = L.form i s v
  rw [skew_matrixPart e _ (hl i s (H.mem s)),action_matrixOf]

theorem higgs_action (s : S) (v : B) :
    let H := adaptedGauges e L T ha hd
    Gauges.action e (H.T (H.atPoint s) s v) = T.form (H.atPoint s) s v := by
  let H := adaptedGauges e L T ha hd
  let i := H.atPoint s
  change Gauges.action e (matrixPart e (T.form i s) v) = T.form i s v
  rw [holomorphic_matrixPart e _ (T.type10 i s (H.mem s)),action_matrixOf]

open Coupling.Global
open Subbundles.Projective537

/-- All dependence on the adapted basis disappears from the gauge
of the connection on the projective bundle. -/
theorem connection_germ (hl : L.Metric) (s : S) :
    let H := adaptedGauges e L T ha hd
    H.projectiveGauge e s =ᶠ[𝓝 0] L.centered (H.atPoint s) s := by
  let H := adaptedGauges e L T ha hd
  let i := H.atPoint s
  let c := chartAt B s
  have ht : c s ∈ c.target := c.map_source (mem_chart_source _ _)
  have hc : c.symm (c s) ∈ A.baseSet i := by
    rw [c.left_inv (mem_chart_source _ _)]
    exact H.mem s
  have h : Tendsto (fun y => c s + y) (𝓝 0) (𝓝 (c s)) := by
    have ht' : Continuous (fun y : B => c s + y) := continuous_const.add continuous_id
    simpa only [add_zero] using ht'.tendsto (0 : B)
  filter_upwards [h.eventually (c.open_target.eventually_mem ht),
    h.eventually ((c.continuousAt_symm ht).eventually ((A.isOpen_baseSet _).eventually_mem hc))]
    with y hy hy'
  let z := c s + y
  apply ContinuousLinearMap.ext
  intro v
  change Gauges.action e (skew (matrixPart e (L.form i (c.symm z))
    (D B B c.symm z v))) = L.form i (c.symm z) (fderiv ℝ
      (chartAt B (c.symm z) ∘ c.symm) z v)
  rw [skew_matrixPart e _ (hl i _ hy'),action_matrixOf,(base_change s hy).1]

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
