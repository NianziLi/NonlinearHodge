import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {E F B : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup B] [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ B]
  [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℂ B]

/-- Augment a coboundary by the negative variation of the target family.
Only injectivity modulo coboundaries is needed once the dimensions agree. -/
theorem lift_variation (d : F →L[ℂ] E) (C : B →L[ℂ] E)
    [FiniteDimensional ℂ (E ⧸ LinearMap.range d.toLinearMap)]
    (hfin : Module.finrank ℂ B = Module.finrank ℂ (E ⧸ LinearMap.range d.toLinearMap))
    (hd : Function.Injective d)
    (hi : ∀ b u, C b = d u → b = 0) :
    ∃ L : (F × B) ≃L[ℂ] E, ∀ x, L x = d x.1 - C x.2 := by
  let M := LinearMap.range d.toLinearMap
  let π := M.mkQ
  let q := π.comp C.toLinearMap
  have hq : Function.Injective q := by
    apply (LinearMap.ker_eq_bot (f := q)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b hb
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero M).mp (show π (C b) = 0 from hb)
    exact hi b u hu.symm
  have hs : Function.Surjective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hq
  let L := d.coprod (-C)
  have he (x : F × B) : L x = d x.1 - C x.2 := by
    change d x.1 + -C x.2 = _
    rw [sub_eq_add_neg]
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,b⟩ (h : L (u,b) = 0)
    rw [he,sub_eq_zero] at h
    have hu := hi b u h.symm
    subst b
    have hz := hd ((show d u = C 0 from h).trans
      ((map_zero C).trans (map_zero d).symm))
    rw [hz]
    rfl
  have hr : LinearMap.range L.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨b,hb⟩ := hs (-π y)
    have hy : y + C b ∈ M := (Submodule.Quotient.mk_eq_zero M).mp
      (show π (y + C b) = 0 by rw [map_add,show π (C b) = -π y from hb,add_neg_cancel])
    obtain ⟨u,hu⟩ := hy
    refine ⟨(u,b),?_⟩
    change L (u,b) = y
    rw [he]
    exact sub_eq_iff_eq_add.mpr hu
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr,he⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
