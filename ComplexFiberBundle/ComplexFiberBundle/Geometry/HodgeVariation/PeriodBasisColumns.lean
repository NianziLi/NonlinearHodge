import ComplexFiberBundle.Geometry.PeriodMaps.PeriodMatrixPullback
import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedHodgeFibers
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Filter NonlinearHodge.PaperGeometry.PeriodCoordinates
open scoped Manifold ContDiff Topology BigOperators

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {k : ℕ}

namespace Normalization

/-- Linear operator whose columns are the given complex vectors. -/
def block : (Fin k → D k) →L[ℂ] (D k →L[ℂ] D k) := by
  let A (v : Fin k → D k) : D k →ₗ[ℂ] D k :=
    { toFun := fun x => ∑ j, x j • v j
      map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum,mul_smul] }
  let B : (Fin k → D k) →ₗ[ℂ] (D k →L[ℂ] D k) :=
    { toFun := fun v => (A v).toContinuousLinearMap
      map_add' := by
        intro v w
        ext1 x
        change ∑ j, x j • (v j + w j) = (∑ j, x j • v j) + ∑ j, x j • w j
        simp only [smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext1 x
        change ∑ j, x j • (c • v j) = c • ∑ j, x j • v j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  exact B.toContinuousLinearMap

theorem block_apply (v : Fin k → D k) (x : D k) : block v x = ∑ j, x j • v j := rfl

abbrev Order (k : ℕ) := Fin (k+k) ≃ Fin k ⊕ Fin k
abbrev Full (k : ℕ) := Matrix (Fin k) (Fin (k+k)) ℂ

def lastBlock (M : Full k) (e : Order k) : D k →L[ℂ] D k :=
  block (fun j i => M i (e.symm (.inr j)))

theorem mulVec_sum {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (x : n → ℂ) :
    M.mulVec x = ∑ j, x j • (fun i => M i j) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem basis_order (M : Full k)
    (real : Function.Surjective (fun x : RVec k => M.mulVec (realIn k x))) :
    ∃ e : Order k, IsUnit (lastBlock M e) := by
  classical
  let v : Fin (k+k) → D k := fun j i => M i j
  have hv : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro y _
    obtain ⟨x,rfl⟩ := real y
    dsimp only
    rw [mulVec_sum]
    apply Submodule.sum_mem
    exact fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  obtain ⟨κ,a,hi,hspan,hli⟩ := exists_linearIndependent' ℂ v
  let _ := Fintype.ofInjective a hi
  let b := Module.Basis.mk hli (by rw [hspan]; exact hv)
  have hk : Fintype.card κ = k := by
    rw [← Module.finrank_eq_card_basis b]
    simp [D]
  let u : Fin k ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let r := Equiv.ofInjective a hi
  have hc : Fintype.card ↥((Set.range a)ᶜ : Set (Fin (k+k))) = k := by
    rw [Fintype.card_compl_set,← Fintype.card_congr r,hk,Fintype.card_fin]
    omega
  let w : Fin k ≃ ↥((Set.range a)ᶜ : Set (Fin (k+k))) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  let e : Order k :=
    ((Equiv.sumCongr w (u.trans r)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range a)))).symm
  refine ⟨e,ContinuousLinearMap.isUnit_iff_bijective.mpr ?_⟩
  have h : Function.Injective (lastBlock M e) := by
    intro x y hxy
    exact funext (Fintype.linearIndependent_iffₛ.mp (hli.comp u u.injective) x y hxy)
  exact ⟨h,(LinearMap.injective_iff_surjective (f := (lastBlock M e).toLinearMap)).mp h⟩

end Normalization
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
