import NonlinearBKNMorphism.Geometry.Subbundles.GaugeForms
import NonlinearBKNMorphism.Geometry.Subbundles.Criteria

/-!
# Continuity of both subbundle energies

Each local matrix entry is contracted against the inverse Hermitian metric.
The overlap identities identify the local *sums* with the global energies
computed in any pointwise choices of gauges and unitary bases.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix Bochner Bundle Filter
open scoped Matrix Matrix.Norms.Elementwise Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ B]

local notation "TS" => TangentBundle 𝓘(ℝ,B) S

/-- Pointwise version of ContinuousContravariant.contract, to allow a
covariant tensor defined only near s. -/
private theorem contract_at {ι : Type*} [Fintype ι] {a b : S → ι → B}
    (h : ContinuousContravariant a b) (s : S) (A : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hA : ∀ (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => (⟨y,q y⟩ : TS)) s →
      ContinuousAt (fun y => A y (p y) (q y)) s) :
    ContinuousAt (fun y => ∑ i, A y (a y i) (b y i)) s := by
  let E := trivializationAt B (TangentSpace 𝓘(ℝ, B) : S → Type _) s
  have hs : s ∈ E.baseSet := mem_baseSet_trivializationAt _ _ s
  let e := Module.finBasis ℝ B
  let L (y : S) : B →ₗ[ℝ] B := (E.continuousLinearMapAt ℝ y).toLinearMap
  let R (y : S) : B →ₗ[ℝ] B := (E.symmL ℝ y).toLinearMap
  have hc (v : B) : ContinuousAt (fun y => (⟨y, R y v⟩ : TS)) s := by
    apply (E.continuousAt_symm_prodMk_left (v := v) hs).congr_of_eventuallyEq
    filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
    change (⟨y, E.symmL ℝ y v⟩ : TS) = _
    rw [E.symmL_apply (R := ℝ) hy, E.mk_symm hy]
  have ht : ContinuousAt (fun y => ∑ j, ∑ k,
      (∑ i, e.coord j (L y (a y i)) * e.coord k (L y (b y i))) * A y (R y (e j)) (R y (e k))) s := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact (h s (e.coord j) (e.coord k)).mul
      (hA (fun y => R y (e j)) (fun y => R y (e k)) (hc _) (hc _))
  apply ht.congr_of_eventuallyEq
  filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
  exact expand_pair e (L y) (R y) (E.symmL_continuousLinearMapAt (R := ℝ) hy) _ _ _

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] {n : ℕ}
    {fr : S → Module.Basis (Fin n) ℂ B} (hu : ContinuousHermitian fr)
    {U V : Type*} [Fintype U] [Fintype V] {s : S}

def entry (a : Form B U V) (j k : U ⊕ V) : B →ₗ[ℂ] ℂ where
  toFun v := a v j k
  map_add' x y := by rw [map_add]; rfl
  map_smul' z x := by rw [map_smul]; rfl

private theorem reorder {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
    (f : ι → J → K → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = (∑ j, ∑ k, ∑ i, f i j k) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hu

private theorem entry_square (a : S → Form B U V)
    (ha : RegularAt (fun y => (a y).restrictScalars ℝ) s) (j k : U ⊕ V) :
    ContinuousAt (fun y => ∑ i, normSq (a y (fr y i) j k)) s := by
  let L := fun y => (entry (a y) j k).restrictScalars ℝ
  let A := fun y => (innerₗ ℂ).compl₁₂ (L y) (L y)
  have hl (p : S → B) (hp : ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s) :
      ContinuousAt (fun y => L y (p y)) s := by
    have c := ha.continuous p hp
    exact (continuous_apply_apply j k).continuousAt.comp c
  have h := contract_at hu.metric s A fun p q hp hq => (hl p hp).inner (𝕜 := ℝ) (hl q hq)
  have hI (y : S) (v : B) : ‖L y (I • v)‖ ^ 2 = normSq (a y v j k) := by
    change ‖a y (I • v) j k‖ ^ 2 = _
    rw [map_smul, Matrix.smul_apply, norm_smul, Complex.norm_I, one_mul, Complex.sq_norm]
  have h0 (y : S) (v : B) : ‖L y v‖ ^ 2 = normSq (a y v j k) := Complex.sq_norm _
  simp only [A, LinearMap.compl₁₂_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr, hI] at h
  simp only [h0, ← two_mul] at h
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using h.div_const 2

private theorem upper (a : S → Form B U V)
    (ha : RegularAt (fun y => (a y).restrictScalars ℝ) s) :
    ContinuousAt (fun y => ∑ i, hs (a y (fr y i)).toBlocks₁₂) s := by
  simp only [hs_sum, toBlocks₁₂, of_apply]
  simp only [reorder (ι := Fin n)]
  unfold ContinuousAt
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    entry_square hu a ha (.inl k) (.inr j)

private theorem lower (a : S → Form B U V)
    (ha : RegularAt (fun y => (a y).restrictScalars ℝ) s) :
    ContinuousAt (fun y => ∑ i, hs (a y (fr y i)).toBlocks₂₁) s := by
  simp only [hs_sum, toBlocks₂₁, of_apply]
  simp only [reorder (ι := Fin n)]
  unfold ContinuousAt
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    entry_square hu a ha (.inr k) (.inl j)

omit hu

namespace Gauges
variable [DecidableEq U] [DecidableEq V] (H : Gauges B S U V)

def slices (fr : S → Module.Basis (Fin n) ℂ B) (s : S) (i : Fin n) :=
  H.slice s (fr s i)

include hu

theorem continuous_first : Continuous (first (H.slices fr)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := H.atPoint x
  have hi : x ∈ H.patch i := H.mem x
  apply ((lower hu (H.A i) (H.smoothA i x hi)).add
    (upper hu (H.T i) (H.smoothT i x hi))).congr_of_eventuallyEq
  filter_upwards [(H.isOpen i).mem_nhds hi] with y hy
  rw [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (H.change i _ y hy (H.mem y) (fr y j)).invariants.1

theorem continuous_second : Continuous (second (H.slices fr)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := H.atPoint x
  have hi : x ∈ H.patch i := H.mem x
  apply ((upper hu (H.A i) (H.smoothA i x hi)).add
    (lower hu (H.T i) (H.smoothT i x hi))).congr_of_eventuallyEq
  filter_upwards [(H.isOpen i).mem_nhds hi] with y hy
  rw [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (H.change i _ y hy (H.mem y) (fr y j)).invariants.2.1

end Gauges
end NonlinearBKNMorphism.Subbundles.Adapted
