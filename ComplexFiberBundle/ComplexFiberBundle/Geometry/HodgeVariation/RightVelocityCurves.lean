import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


private theorem interpolate_angles {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    {v : ℂ} (hv : ‖v‖ = 1) {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 v))
    (hu : ∀ i, ‖f i‖ = 1) :
    ∃ V : ℝ → ℂ, Tendsto V (𝓝 0) (𝓝 v) ∧ (∀ t, ‖V t‖ = 1) ∧
      ∀ n, ∃ i, r n = r i ∧ V (r n) = f i := by
  classical
  let V := fun t => if h : ∃ i, r i = t then f h.choose else v
  refine ⟨V,?_,?_,?_⟩
  · intro S hS
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually hS)
    have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ Iio N, t < r i :=
      (eventually_all_finite (finite_Iio N)).2 (fun i _ => gt_mem_nhds (hr i))
    change ∀ᶠ t in 𝓝 (0:ℝ), V t ∈ S
    filter_upwards [h] with t ht
    unfold V
    split_ifs with h'
    · apply hN
      exact le_of_not_gt (fun hlt => (ht _ hlt).ne h'.choose_spec.symm)
    exact mem_of_mem_nhds hS
  · intro t
    unfold V
    split_ifs
    · exact hu _
    exact hv
  · intro n
    have h : ∃ i, r i = r n := ⟨n,rfl⟩
    exact ⟨h.choose,h.choose_spec.symm,dite_eq_left h⟩

/-- Testing all real curves differentiable at zero detects every
neighborhood condition on the plane. The curves need only be tested
on their positive halves and may have unit radial speed. -/
theorem eventually_of_curves {z : ℂ} {Q : ℂ → Prop} (hz : Q z)
    (hQ : ∀ γ : ℝ → ℂ, γ 0 = z → ∀ v : ℂ, HasDerivAt γ v 0 →
      (∀ t : ℝ, 0 < t → ‖γ t - z‖ = t) → ∀ᶠ t in 𝓝[>] (0:ℝ), Q (γ t)) :
    ∀ᶠ w in 𝓝 z, Q w := by
  by_contra hn
  obtain ⟨u,hu,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  let r := fun n => ‖u n - z‖
  have hr (n : ℕ) : 0 < r n :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hbad n (h.symm ▸ hz)))
  have ht : Tendsto r atTop (𝓝 (0:ℝ)) := by simpa using (hu.sub_const z).norm
  let a := fun n => (r n)⁻¹ • (u n - z)
  have ha (n : ℕ) : ‖a n‖ = 1 := by
    rw [show a n = (r n)⁻¹ • (u n - z) by rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hr n)).le]
    exact inv_mul_cancel₀ (hr n).ne'
  obtain ⟨v,hv,φ,hφ,hφ'⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq (x := a)
    (fun n => by rw [Metric.mem_sphere,dist_zero_right,ha])
  rw [Metric.mem_sphere,dist_zero_right] at hv
  obtain ⟨V,hV,hunit,hs⟩ := interpolate_angles (r := r ∘ φ) (fun n => hr _) hv hφ' (fun _ => ha _)
  let γ := fun t : ℝ => z + t • V t
  have h₀ : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (hV.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [h₀,zero_add]
    change V t = t⁻¹ • (z + t • V t - z)
    rw [add_sub_cancel_left,inv_smul_smul₀ (show t ≠ 0 from ht')]
  have hrad (t : ℝ) (h : 0 < t) : ‖γ t - z‖ = t := by
    simp only [γ,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h.le,hunit,mul_one]
  have hl : Tendsto (r ∘ φ) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.comp hφ.tendsto_atTop,Eventually.of_forall fun _ => hr _⟩
  obtain ⟨n,hgood⟩ := (hl.eventually (hQ γ h₀ v hγ hrad)).exists
  obtain ⟨i,he,hi⟩ := hs n
  apply hbad (φ i)
  have hγi : γ ((r ∘ φ) n) = u (φ i) := by
    unfold γ
    rw [hi,he]
    change z + r (φ i) • ((r (φ i))⁻¹ • (u (φ i) - z)) = _
    rw [smul_inv_smul₀ (hr _).ne',add_sub_cancel]
  exact hγi ▸ hgood

variable {G Z η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem right_velocity_of_curves (H : Charts G Z η) (e : η) (g : ℂ → G) (z : ℂ)
    (L : ℂ →L[ℝ] Z)
    (h : ∀ γ : ℝ → ℂ, γ 0 = z → ∀ v : ℂ, HasDerivAt γ v 0 →
      ContinuousAt (g ∘ γ) 0 ∧
        HasDerivAt (fun t => H.c e (g (γ t) * (g z)⁻¹)) (L v) 0) :
    ContinuousAt g z ∧ HasFDerivAt (fun ξ => H.c e (g ξ * (g z)⁻¹)) L z := by
  let F := fun ξ => H.c e (g ξ * (g z)⁻¹)
  constructor
  · intro S hS
    change ∀ᶠ w in 𝓝 z, g w ∈ S
    apply eventually_of_curves (Q := fun w => g w ∈ S) (mem_of_mem_nhds hS)
    intro γ h₀ v hv _
    have hcont : Tendsto (g ∘ γ) (𝓝 0) (𝓝 (g z)) := by
      simpa only [Function.comp_apply,h₀] using (h γ h₀ v hv).1.tendsto
    exact (hcont.eventually hS).filter_mono nhdsWithin_le_nhds
  change HasFDerivAt F L z
  rw [hasFDerivAt_iff_tendsto]
  intro S hS
  change ∀ᶠ w in 𝓝 z, ‖w-z‖⁻¹ * ‖F w - F z - L (w-z)‖ ∈ S
  apply eventually_of_curves (by simpa using mem_of_mem_nhds hS)
  intro γ h₀ v hv hrad
  have hv' : HasDerivAt (fun t => F (γ t)) (L v) 0 := (h γ h₀ v hv).2
  have he := (hv'.sub (L.hasFDerivAt.comp_hasDerivAt 0 hv)).tendsto_slope_zero_right.norm
  simp only [sub_self,norm_zero] at he
  filter_upwards [he.eventually hS,self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  rw [hrad t hp]
  simp only [zero_add,Pi.sub_apply,Function.comp_apply,h₀,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr hp).le] at ht
  rw [map_sub,sub_sub_sub_comm]
  exact ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end