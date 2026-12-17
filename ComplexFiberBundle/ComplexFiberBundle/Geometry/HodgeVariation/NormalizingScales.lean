import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit

/-- Strict differentiability controls scaled differences even when either
point, the direction and the scale all move with the filter. -/
theorem strict_limit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : E → F} {L : E →L[ℂ] F} {x w : E} (hd : HasStrictFDerivAt G L x)
    {ι : Type*} {p : Filter ι} {u v : ι → E} {r : ι → ℂ}
    (hu : Tendsto u p (𝓝 x)) (hv : Tendsto v p (𝓝 x))
    (hw : Tendsto (fun i => r i • (u i - v i)) p (𝓝 w)) :
    Tendsto (fun i => r i • (G (u i) - G (v i))) p (𝓝 (L w)) := by
  have h := hd.isLittleO.comp_tendsto (hu.prodMk_nhds hv)
  have herr : Tendsto (fun i => r i • (G (u i) - G (v i) - L (u i - v i))) p (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp
      (((Asymptotics.isBigO_refl r p).smul_isLittleO h).trans_isBigO (hw.isBigO_one ℝ))
  have hmain := (L.continuous.tendsto w).comp hw
  simpa only [Function.comp_apply,smul_sub,map_sub,map_smul,sub_add_cancel,zero_add]
    using herr.add hmain

private theorem scaleAt {V S J : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] (F : Finset J) (K : J → Set S) (w : V) (d : J → S → ℂ)
    (hk : ∀ j ∈ F, IsCompact (K j)) (hc : ∀ j ∈ F, ContinuousOn (d j) (K j))
    (hn : w ≠ 0 ∨ ∃ j ∈ F, ∃ s ∈ K j, d j s ≠ 0) :
    ∃ r : ℂ, (‖r • w‖ ≤ 1 ∧ (∀ j ∈ F, ∀ s ∈ K j, ‖r * d j s‖ ≤ 1)) ∧
      (‖r • w‖ = 1 ∨ ∃ j ∈ F, ∃ s ∈ K j, ‖r * d j s‖ = 1) := by
  let A := ⋃ j ∈ F, (fun s => ‖d j s‖) '' K j
  have hA : IsCompact A := F.finite_toSet.isCompact_biUnion fun i hi =>
    (hk i hi).image_of_continuousOn (hc i hi).norm
  obtain ⟨M,hM,hmax⟩ := (hA.insert ‖w‖).exists_isMaxOn
    (insert_nonempty _ _) continuousOn_id
  have hw : ‖w‖ ≤ M := hmax (mem_insert _ _)
  have hD (j) (hj : j ∈ F) (s) (hs : s ∈ K j) : ‖d j s‖ ≤ M :=
    hmax (mem_insert_of_mem _ <| mem_iUnion₂.mpr ⟨j,hj,mem_image_of_mem _ hs⟩)
  have hm : 0 < M := by
    rcases hn with hn | ⟨j,hj,s,hs,hd⟩
    · exact (norm_pos_iff.mpr hn).trans_le hw
    · exact (norm_pos_iff.mpr hd).trans_le (hD j hj s hs)
  let r : ℂ := (M : ℂ)⁻¹
  have hr : ‖r‖ = M⁻¹ := by
    rw [show r = (M : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  refine ⟨r,⟨?_,fun j hj s hs => ?_⟩,?_⟩
  · rwa [norm_smul,hr,inv_mul_le_iff₀ hm,mul_one]
  · rw [norm_mul,hr,inv_mul_le_iff₀ hm,mul_one]
    exact hD j hj s hs
  · rcases mem_insert_iff.mp hM with he|he
    · left
      rw [norm_smul,hr,← he,inv_mul_cancel₀ hm.ne']
    · obtain ⟨j,hj,s,hs,he'⟩ := mem_iUnion₂.mp he
      refine Or.inr ⟨j,hj,s,hs,?_⟩
      change ‖d j s‖ = M at he'
      rw [norm_mul,hr,he',inv_mul_cancel₀ hm.ne']


/-- Normalize by the largest of the vector norm and all the local
oscillations. Compactness realizes this largest value at an actual
point whenever the vector norm does not attain it. -/
theorem scales {V S J ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] {p : Filter ι} (F : Finset J) (K : J → Set S)
    (w : ι → V) (d : J → ι → S → ℂ) (hk : ∀ j ∈ F, IsCompact (K j))
    (hc : ∀ j ∈ F, ∀ᶠ n in p, ContinuousOn (d j n) (K j))
    (hn : ∀ᶠ n in p, w n ≠ 0 ∨ ∃ j ∈ F, ∃ s ∈ K j, d j n s ≠ 0) :
    ∃ r : ι → ℂ, ∀ᶠ n in p,
      (‖r n • w n‖ ≤ 1 ∧ (∀ j ∈ F, ∀ s ∈ K j, ‖r n * d j n s‖ ≤ 1)) ∧
      (‖r n • w n‖ = 1 ∨ ∃ j ∈ F, ∃ s ∈ K j, ‖r n * d j n s‖ = 1) := by
  classical
  let good (n : ι) (r : ℂ) := (‖r • w n‖ ≤ 1 ∧ (∀ j ∈ F, ∀ s ∈ K j, ‖r * d j n s‖ ≤ 1)) ∧
    (‖r • w n‖ = 1 ∨ ∃ j ∈ F, ∃ s ∈ K j, ‖r * d j n s‖ = 1)
  refine ⟨fun n => if h : ∃ r, good n r then Classical.choose h else 0,?_⟩
  have hall : ∀ᶠ n in p, ∀ j ∈ F, ContinuousOn (d j n) (K j) :=
    (eventually_all_finset F).mpr hc
  filter_upwards [hall,hn] with n hcn hnn
  have he : ∃ r, good n r := scaleAt F K (w n) (fun j => d j n) hk hcn hnn
  change good n (if h : ∃ r, good n r then Classical.choose h else 0)
  rw [dite_eq_left he]
  exact Classical.choose_spec he

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
