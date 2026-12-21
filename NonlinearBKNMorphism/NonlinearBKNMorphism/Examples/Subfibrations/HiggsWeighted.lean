import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGeometricCriterion
import Batteries.Tactic.OpenPrivate

/-!
# Maximum estimate for a shifted scalar equation on a curve

A smooth nonnegative density is allowed to vanish. The local strong
maximum principle propagates a forbidden maximum across the zero set.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian
open scoped Topology ContDiff ContinuousMap

open private Centers.levi_identity from NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveCurvature

variable {S ι : Type*} [TopologicalSpace S] (E : Bundle S ι)

def smoothSpace : Submodule ℝ C(S,ℝ) where
  carrier := {f | E.SmoothFunction f}
  zero_mem' _ _ _ := contDiffAt_const
  add_mem' := fun hf hg => SmoothFunction.add hf hg
  smul_mem' := fun r _ hf i z hz => (contDiffAt_const (c := r)).smul (hf i z hz)

theorem smooth_one : (1 : C(S,ℝ)) ∈ E.smoothSpace := fun _ _ _ => contDiffAt_const

def weighted (Q : ι → ℂ → ℝ) (f : S → ℝ) (i : ι) (z : ℂ) : ℝ :=
  Q i z * f ((E.e i).symm z)

def WeightedEquation (Q : ι → ℂ → ℝ) (u f : C(S,ℝ)) : Prop :=
  E.SmoothFunction u ∧ ∀ i z, z ∈ (E.e i).target →
    Δ (u ∘ (E.e i).symm) z = 2 * E.weighted Q f i z

variable {E} {Q : ι → ℂ → ℝ}

theorem Density.weighted (hQ : E.Density Q) {f : S → ℝ} (hf : E.SmoothFunction f) :
    E.Density (E.weighted Q f) where
  smooth i z hz := (hQ.smooth _ _ hz).mul (hf i z hz)
  change i j x hi hj := by
    rw [Bundle.weighted,Bundle.weighted,(E.e i).left_inv hi,(E.e j).left_inv hj,hQ.change _ _ _ hi hj,
      mul_assoc]

theorem WeightedEquation.constant (E : Bundle S ι) (Q : ι → ℂ → ℝ) (c : ℝ) :
    E.WeightedEquation Q (c • (1 : C(S,ℝ))) 0 := by
  refine ⟨fun _ _ _ => contDiffAt_const,?_⟩
  intro i z hz
  change Δ (fun _ : ℂ => c * 1) z = 2 * (Q i z * 0)
  simp

variable {u v f g : C(S,ℝ)}

theorem WeightedEquation.add (h : E.WeightedEquation Q u f) (k : E.WeightedEquation Q v g) :
    E.WeightedEquation Q (u + v) (f + g) := by
  refine ⟨h.1.add k.1,?_⟩
  intro i z hz
  rw [show (u + v : C(S,ℝ)) ∘ (E.e i).symm = u ∘ (E.e i).symm + v ∘ (E.e i).symm from rfl,
    ((h.1 _ _ hz).of_le (m := 2) (by simp)).laplacian_add ((k.1 _ _ hz).of_le (by simp)),
    h.2 i z hz,k.2 i z hz]
  simp only [weighted,ContinuousMap.add_apply,mul_add]

theorem WeightedEquation.sub (h : E.WeightedEquation Q u f) (k : E.WeightedEquation Q v g) :
    E.WeightedEquation Q (u - v) (f - g) := by
  refine ⟨h.1.sub k.1,?_⟩
  intro i z hz
  rw [show (u - v : C(S,ℝ)) ∘ (E.e i).symm = u ∘ (E.e i).symm - v ∘ (E.e i).symm from rfl,
    ((h.1 _ _ hz).of_le (m := 2) (by simp)).laplacian_sub ((k.1 _ _ hz).of_le (by simp)),
    h.2 i z hz,k.2 i z hz]
  simp only [weighted,ContinuousMap.sub_apply,mul_sub]

theorem WeightedEquation.smul (h : E.WeightedEquation Q u f) (r : ℝ) :
    E.WeightedEquation Q (r • u) (r • f) := by
  refine ⟨E.smoothSpace.smul_mem r h.1,?_⟩
  intro i z hz
  rw [show (r • u : C(S,ℝ)) ∘ (E.e i).symm = r • (u ∘ (E.e i).symm) from rfl,
    laplacian_smul _ ((h.1 _ _ hz).of_le (by simp)),h.2 i z hz]
  simp only [weighted,ContinuousMap.smul_apply,smul_eq_mul]
  ring

structure PositiveWeight (E : Bundle S ι) (Q : ι → ℂ → ℝ) : Prop extends E.Density Q where
  nonneg : ∀ i z, z ∈ (E.e i).target → 0 ≤ Q i z
  pos : ∃ i z, z ∈ (E.e i).target ∧ 0 < Q i z

variable [CompactSpace S] [ConnectedSpace S] {a : ℝ}

theorem PositiveWeight.upper_bound (hq : E.PositiveWeight Q) (ha : 0 < a)
    (he : E.WeightedEquation Q u (a • u + f)) (x : S) : u x ≤ ‖f‖ / a := by
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.continuous.continuousOn
  have hu (y : S) : u y ≤ u p := hm (mem_univ y)
  by_contra! hx
  have hp : ‖f‖ < a * u p := by
    simpa only [mul_comm] using (div_lt_iff₀ ha).mp (hx.trans_le (hu x))
  have hop : IsOpen {y | u y = u p} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    change u s = u p at hs
    obtain ⟨i,hi⟩ := E.cover s
    let e := E.e i
    let b : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ
    let U := {z | z ∈ e.target ∧ ‖f‖ < a * u (e.symm z)}
    have ho : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        (show {y | ‖f‖ < a * u (e.symm y)} ∈ 𝓝 z from
          ((continuousAt_const (y := a)).mul (u.continuous.continuousAt.comp
            (e.continuousAt_symm hz.1))).preimage_mem_nhds (Ioi_mem_nhds hz.2))
    have hΔ (z) (hz : z ∈ U) : 0 ≤ Vanishing.laplacian (u ∘ e.symm) z b := by
      have hf : -‖f‖ ≤ f (e.symm z) := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans
        (f.norm_coe_le_norm _))).1
      have hh := hz.2
      have hd : 0 ≤ Δ (u ∘ e.symm) z := by
        rw [he.2 i _ hz.1]
        change 0 ≤ 2 * (Q i z * (a * u (e.symm z) + f (e.symm z)))
        exact mul_nonneg (by norm_num) (mul_nonneg (hq.nonneg _ _ hz.1) (by linarith))
      rw [laplacian_levi (he.1 i _ hz.1),Centers.levi_identity (he.1 i _ hz.1)] at hd
      rw [Vanishing.laplacian,Fintype.sum_unique,show b default = 1 by simp [b]]
      exact nonneg_of_mul_nonneg_right hd (by norm_num)
    have heq := Vanishing.hermitian_maximum (φ := u ∘ e.symm) (e := fun _ => b) ho
      (fun z hz => (he.1 _ _ hz.1).of_le (by simp)) (fun _ _ _ => continuousAt_const) hΔ
      (p := e s) ⟨e.map_source hi,by rw [e.left_inv hi,hs]; exact hp⟩ (by
        intro z hz
        simp only [Function.comp_apply,e.left_inv hi,hs]
        exact hu _)
    filter_upwards [(e.continuousAt hi).eventually heq,e.open_source.mem_nhds hi] with t ht ht'
    simpa only [Function.comp_apply,e.left_inv hi,e.left_inv ht',hs] using ht
  have hc : IsClopen {y | u y = u p} := ⟨isClosed_eq u.continuous continuous_const,hop⟩
  have hc' (y : S) : u y = u p := show y ∈ {x | u x = u p} from
    (hc.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ y
  obtain ⟨i,z,hz,hpos⟩ := hq.pos
  have hf : -‖f‖ ≤ f ((E.e i).symm z) := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans
    (f.norm_coe_le_norm _))).1
  have e := he.2 i z hz
  rw [show u ∘ (E.e i).symm = (fun _ => u p) from funext fun _ => hc' _,
    laplacian_const,Pi.zero_apply] at e
  change 0 = 2 * (Q i z * (a * u ((E.e i).symm z) + f ((E.e i).symm z))) at e
  rw [hc'] at e
  exact (mul_pos (by norm_num) (mul_pos hpos (by linarith))).ne e

theorem PositiveWeight.estimate (hq : E.PositiveWeight Q) (a : ℝ) (ha : 0 < a)
    (u : C(S,ℝ)) (_hu : u ∈ E.smoothSpace) (f : C(S,ℝ)) (_hf : f ∈ E.smoothSpace)
    (he : E.WeightedEquation Q u (a • u + f)) : ‖u‖ ≤ ‖f‖ / a := by
  have hn : E.WeightedEquation Q (-u) (a • -u + -f) := by
    simpa only [neg_one_smul,neg_add,smul_neg] using he.smul (-1)
  apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) ha.le)).mpr
  intro x
  rw [Real.norm_eq_abs,abs_le]
  have h := hq.upper_bound ha hn x
  rw [ContinuousMap.neg_apply,norm_neg] at h
  exact ⟨neg_le.mp h,hq.upper_bound ha he x⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
