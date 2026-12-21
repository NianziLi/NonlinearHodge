import NonlinearBKNMorphism.Geometry.HodgeVariation.InjectiveDiskCoboundary
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskSystem
import NonlinearBKNMorphism.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- A prescribed family of lifts of a quotient basis may be used in
place of an unspecified complement. -/
theorem prescribed_lifts (d : F →L[ℂ] E) (hd : Function.Injective d)
    (b : Module.Basis ι ℂ (E ⧸ LinearMap.range d.toLinearMap))
    (v : ι → E) (hv : ∀ i, (LinearMap.range d.toLinearMap).mkQ (v i) = b i) :
    ∃ L : (F × (ι → ℂ)) ≃L[ℂ] E, ∀ x, L x = d x.1 + ∑ i, x.2 i • v i := by
  classical
  let M := LinearMap.range d.toLinearMap
  let π := M.mkQ
  let B : (ι → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul] }
  let L := d.coprod B.toContinuousLinearMap
  have he (x : F × (ι → ℂ)) : π (L x) = ∑ i, x.2 i • b i := by
    change M.mkQ (d x.1 + ∑ i, x.2 i • v i) = _
    have hm : M.mkQ (d x.1) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr ⟨x.1,rfl⟩
    rw [map_add,hm,zero_add,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,show M.mkQ (v i) = b i from hv i])
  have hi : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,c⟩ (h : L (u,c) = 0)
    have hs := he (u,c)
    rw [h,map_zero] at hs
    have hc : c = 0 := funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) c hs.symm)
    subst c
    have hu : u = 0 := by
      apply hd
      change d u + B 0 = 0 at h
      rw [map_zero,add_zero] at h
      rwa [map_zero]
    rw [hu]; rfl
  have hs : LinearMap.range L.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    let c : ι → ℂ := fun i => b.repr (π y) i
    have hc : π (B c) = π y := by
      have h := he (0,c)
      change π (d 0 + B c) = ∑ i, b.repr (π y) i • b i at h
      rw [map_zero,zero_add,b.sum_repr] at h
      exact h
    have hy : y - B c ∈ M := (Submodule.Quotient.mk_eq_zero M).mp
      (show π (y-B c) = 0 by rw [map_sub,hc,sub_self])
    obtain ⟨u,hu⟩ := hy
    refine ⟨(u,c),?_⟩
    change d u + B c = y
    exact (congrArg (· + B c) (show d u = y - B c from hu)).trans (sub_add_cancel _ _)
  exact ⟨ContinuousLinearEquiv.ofBijective L hi hs,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
