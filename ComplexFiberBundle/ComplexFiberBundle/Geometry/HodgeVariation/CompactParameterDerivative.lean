import ComplexFiberBundle.Geometry.HodgeVariation.FixedParameterEstimate

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × ℂ → W} {b : B} {z : ℂ}


variable {Ω : Set B} {K : Set ℂ} [CompactSpace K]
    (hf : ∀ t ∈ Ω, ∀ z ∈ K, ContDiffAt ℝ ∞ f (t,z))

open scoped Classical in
def restrict (hf : ∀ t ∈ Ω, ∀ z ∈ K, ContDiffAt ℝ ∞ f (t,z)) (b : B) : C(K,W) :=
  if h : b ∈ Ω then ⟨fun z => f (b,z.val),by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    exact (hf _ h _ z.property).continuousAt.comp (f := fun z : K => (b,z.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)⟩ else 0

omit [CompactSpace K] in
theorem restrict_eq (hb : b ∈ Ω) (z : K) : restrict hf b z = f (b,z.val) := by
  simp only [restrict,dite_eq_left hb]
  rfl

def tangent (hf : ∀ t ∈ Ω, ∀ z ∈ K, ContDiffAt ℝ ∞ f (t,z)) (hb : b ∈ Ω) :
    B →ₗ[ℝ] C(K,W) where
  toFun v := ⟨fun z => parameter f b v z.val,by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    have hd := (hf b hb _ z.property).continuousAt_fderiv (by simp)
    have h := hd.comp (f := fun z : K => (b,z.val)) (x := z)
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
    exact h.clm_apply continuousAt_const⟩
  map_add' v w := by
    ext z
    change parameter f b (v+w) z.val = parameter f b v z.val + parameter f b w z.val
    have he : (v+w,(0 : ℂ)) = (v,(0 : ℂ)) + (w,(0 : ℂ)) := by simp
    rw [parameter,he,map_add]
    rfl
  map_smul' c v := by
    ext z
    change parameter f b (c • v) z.val = c • parameter f b v z.val
    have he : (c • v,(0 : ℂ)) = c • (v,(0 : ℂ)) := by simp
    rw [parameter,he,map_smul]
    rfl

variable [FiniteDimensional ℝ B]

theorem hasDeriv_sup (ho : IsOpen Ω) (hb : b ∈ Ω) :
    HasFDerivAt (restrict hf) (tangent hf hb).toContinuousLinearMap b := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have h : ∀ᶠ t in 𝓝 b, ∀ z ∈ K,
      ‖f (t,z) - f (b,z) - parameter f b (t-b) z‖ ≤ ε * ‖t-b‖ :=
    hc.eventually_forall_of_forall_eventually (P := fun t z =>
      ‖f (t,z) - f (b,z) - parameter f b (t-b) z‖ ≤ ε * ‖t-b‖)
      fun z hz => local_bound (hf b hb z hz) hε
  filter_upwards [ho.eventually_mem hb,h] with t ht hp
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro z
  change ‖restrict hf t z - restrict hf b z - parameter f b (t-b) z.val‖ ≤ ε * ‖t-b‖
  rw [restrict_eq hf ht,restrict_eq hf hb]
  exact hp z.val z.property

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
