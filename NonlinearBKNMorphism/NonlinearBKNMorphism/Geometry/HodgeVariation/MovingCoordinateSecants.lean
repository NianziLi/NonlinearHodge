import NonlinearBKNMorphism.Geometry.HodgeVariation.ConstrainedAnalyticImplicit
import NonlinearBKNMorphism.Geometry.HodgeVariation.NormalizingScales
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal



open SurfaceMarking.MarkedOrbit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Z : Type*} [TopologicalSpace Z] {z : Z}

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A scalar secant near a central diagonal, with arbitrary moving
base and endpoints. Only continuity at the central point is needed. -/
theorem secant {b : Z → B} {u v : Z → ℂ} {G : B × ℂ → ℂ}
    {L : B × ℂ →L[ℂ] ℂ}
    (hb : ContinuousAt b z) (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (he : u z = v z) (hd : HasStrictFDerivAt G L (b z,u z)) :
    ∃ c : Z → ℂ, ContinuousAt c z ∧ c z = L (0,1) ∧
      ∀ t, G (b t,u t) - G (b t,v t) = c t * (u t - v t) := by
  classical
  let s := {t | u t ≠ v t}
  let p := 𝓝[s] z
  let f := fun t => (b t,u t)
  let g := fun t => (b t,v t)
  let r := fun t => (u t-v t)⁻¹
  let k := fun t => r t • (G (f t) - G (g t))
  have hf : Tendsto f p (𝓝 (b z,u z)) :=
    (hb.tendsto.prodMk_nhds hu.tendsto).mono_left nhdsWithin_le_nhds
  have hg : Tendsto g p (𝓝 (b z,u z)) := by
    rw [he]
    exact (hb.tendsto.prodMk_nhds hv.tendsto).mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun t => r t • (f t-g t)) p (𝓝 (0,1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply Prod.ext
    · change (0:B) = r t • (b t-b t)
      rw [sub_self,smul_zero]
    · exact (inv_mul_cancel₀ (sub_ne_zero.mpr (show u t ≠ v t from ht))).symm
  have hk : Tendsto k p (𝓝 (L (0,1))) := strict_limit hd hf hg h₁
  let c := fun t => if u t = v t then L (0,1) else k t
  have hc : c z = L (0,1) := ite_eq_left he
  refine ⟨c,?_,hc,?_⟩
  · change Tendsto c (𝓝 z) (𝓝 (c z))
    rw [hc]
    intro U hU
    obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hk hU)
    change ∀ᶠ t in 𝓝 z, c t ∈ U
    filter_upwards [hW] with t ht
    by_cases he' : u t = v t
    · rw [show c t = L (0,1) from ite_eq_left he']
      exact mem_of_mem_nhds hU
    rw [show c t = k t from ite_eq_right he']
    exact h ⟨ht,he'⟩
  · intro t
    by_cases he' : u t = v t
    · rw [he',sub_self,sub_self,mul_zero]
    rw [show c t = k t from ite_eq_right he']
    change _ = ((u t-v t)⁻¹ * (G (b t,u t) - G (b t,v t))) * (u t-v t)
    rw [mul_right_comm,inv_mul_cancel₀ (sub_ne_zero.mpr he'),one_mul]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
