import ComplexFiberBundle.Geometry.HodgeVariation.RealProductCharts
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open SurfaceMarking

private theorem plane_decompose {A : Plane →L[ℝ] Plane}
    (hA : ∀ v, A (A v) = -v) {v : Plane} (hv : v ≠ 0) (w : Plane) :
    ∃ a b : ℝ, w = a • v + b • A v := by
  let L : Plane →ₗ[ℝ] Plane := {
    toFun := fun p => p.1 • v + p.2 • A v
    map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
    map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,
      RingHom.id_apply,smul_eq_mul,smul_smul] }
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨a,b⟩ h
    change a • v + b • A v = 0 at h
    have h' := congrArg A h
    rw [map_add,map_smul,map_smul,hA,map_zero] at h'
    have hs : (a ^ 2 + b ^ 2) • v = 0 := by
      calc
        _ = a • (a • v + b • A v) - b • (a • A v + b • -v) := by module
        _ = 0 := by rw [h,h']; simp
    have hm := (smul_eq_zero.mp hs).resolve_right hv
    exact Prod.ext (by dsimp; nlinarith [sq_nonneg b]) (by dsimp; nlinarith [sq_nonneg a])
  obtain ⟨⟨a,b⟩,he⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi) w
  exact ⟨a,b,he.symm⟩

/-- The vertical Nijenhuis tensor vanishes on a real surface directly
from the differentiated square identity. -/
theorem plane_nijenhuis {J : Plane → Plane →L[ℝ] Plane} {p : Plane}
    (h : DifferentiableAt ℝ J p)
    (hs : ∀ᶠ q in 𝓝 p, ∀ v, J q (J q v) = -v)
    (v w : Plane) : nijenhuis J p v w = 0 := by
  have ht := hs.self_of_nhds
  by_cases hv : v = 0
  · simp [hv,nijenhuis]
  obtain ⟨a,b,rfl⟩ := plane_decompose ht hv w
  let D := fderiv ℝ J p
  have anti (u : Plane) : D u (J p v) = -J p (D u v) := by
    have d : HasFDerivAt J D p := h.hasFDerivAt
    have h₁ := d.clm_apply (d.clm_apply (hasFDerivAt_const v p))
    have h₂ : (fun q => J q (J q v)) =ᶠ[𝓝 p] fun _ => -v := hs.mono fun _ hq => hq v
    have he := h₁.fderiv.symm.trans (h₂.fderiv_eq.trans (hasFDerivAt_const (-v) p).fderiv)
    apply eq_neg_of_add_eq_zero_right
    simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,zero_add] using congrArg (fun L : Plane →L[ℝ] Plane => L u) he
  change D (J p v) (a • v + b • J p v) - D (J p (a • v + b • J p v)) v +
    J p (D (a • v + b • J p v) v - D v (a • v + b • J p v)) = 0
  simp only [map_add,map_sub,map_neg,map_smul,add_apply,neg_apply,smul_apply,anti,ht]
  module

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
