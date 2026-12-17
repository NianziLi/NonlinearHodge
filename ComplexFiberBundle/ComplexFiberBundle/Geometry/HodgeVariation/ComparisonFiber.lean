import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonVertical

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}



variable (p : D → S) (plots : Plots D) (s : S)
    (h : {z : D // p z = s} ≃ FiberSpace L (curveCoordinates A) s)

/-- The differential content of the known fixed-curve comparison,
formulated on the two fixed fibers in their quotient coordinates.
Only functions on the indicated slices are tested. The correspondence
is given at a single base point. -/
def FixedRegular : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts) (hx : p (C.c x) = s),
    (h ⟨C.c x,hx⟩).val = chartPoint B y →
    ∃ (F : Coord C.D.dim → Coord B.D.dim) (G : Coord B.D.dim → Coord C.D.dim),
      DifferentiableWithinAt ℝ F (dolSlice p C s) x.val ∧
      DifferentiableWithinAt ℝ G (slice B s) y.val ∧
      (∀ᶠ z in 𝓝 x, ∀ hz : p (C.c z) = s,
        ∃ v : B.D.Pts, v.val = F z.val ∧ (h ⟨C.c z,hz⟩).val = chartPoint B v) ∧
      (∀ᶠ w in 𝓝 y, ∀ hw : (B.c w).1 = s,
        ∃ u : C.D.Pts, u.val = G w.val ∧ (h.symm ⟨chartPoint B w,hw⟩).val = C.c u)

private theorem lift_near {P : Parameter} (hP : IsOpen P.region)
    (x : P.Pts) {q : P.Pts → Prop} (hq : ∀ᶠ t in 𝓝 x, q t) :
    ∀ᶠ z in 𝓝 x.val, ∃ t : P.Pts, t.val = z ∧ q t := by
  have hh := hP.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hq
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

theorem fixed_tangents (hr : FixedRegular p plots s h)
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts) (hx : p (C.c x) = s)
    (hxy : (h ⟨C.c x,hx⟩).val = chartPoint B y)
    {P : Submodule ℝ (Coord C.D.dim)} {Q : Submodule ℝ (Coord B.D.dim)}
    (hp : ∀ v, v ∈ P ↔ Speed (dolSlice p C s) x.val v)
    (hq : ∀ v, v ∈ Q ↔ FiberVelocity B s y v) :
    Nonempty (P ≃ₗ[ℝ] Q) := by
  obtain ⟨F,G,hf,hg,hF,hG⟩ := hr C B x y hx hxy
  let x₀ : {z : D // p z = s} := ⟨C.c x,hx⟩
  have hy : (B.c y).1 = s := by
    change (chartPoint B y).val.1 = s
    rw [← hxy]
    exact (h x₀).property
  have ex : F x.val = y.val := by
    obtain ⟨v,hv,he⟩ := hF.self_of_nhds hx
    have e : v = y := B.inj (congrArg Subtype.val (he.symm.trans hxy))
    exact hv.symm.trans (congrArg Subtype.val e)
  have ey : G y.val = x.val := by
    obtain ⟨u,hu,he⟩ := hG.self_of_nhds hy
    have e : (⟨chartPoint B y,hy⟩ : FiberSpace L (curveCoordinates A) s) = h x₀ :=
      Subtype.ext hxy.symm
    rw [e,h.symm_apply_apply] at he
    exact hu.symm.trans (congrArg Subtype.val (C.inj he.symm))
  have hL : ∀ᶠ z in 𝓝 x.val, z ∈ dolSlice p C s →
      F z ∈ slice B s ∧ G (F z) = z := by
    have ht : Tendsto F (𝓝[dolSlice p C s] x.val) (𝓝 y.val) :=
      ex ▸ hf.continuousWithinAt
    have hh : ∀ᶠ z in 𝓝[dolSlice p C s] x.val,
        F z ∈ slice B s ∧ G (F z) = z := by
      filter_upwards [self_mem_nhdsWithin,
        (lift_near C.openD x hF).filter_mono nhdsWithin_le_nhds,
        ht.eventually (lift_near B.openD y hG)] with z hz h₁ h₂
      obtain ⟨a,ha,hf'⟩ := h₁
      obtain ⟨b,hb,hg'⟩ := h₂
      obtain ⟨c,hc,hc'⟩ := hz
      have h₀ : p (C.c a) = s := by rw [show a = c from Subtype.ext (ha.trans hc.symm),hc']
      obtain ⟨v,hv,hv'⟩ := hf' h₀
      have ev : v = b := Subtype.ext (hv.trans (by rw [ha,hb]))
      subst v
      have h₀' : (B.c b).1 = s := by
        change (chartPoint B b).val.1 = s
        rw [← hv']
        exact (h ⟨C.c a,h₀⟩).property
      obtain ⟨u,hu,hu'⟩ := hg' h₀'
      have e : (⟨chartPoint B b,h₀'⟩ : FiberSpace L (curveCoordinates A) s) =
          h ⟨C.c a,h₀⟩ := Subtype.ext hv'.symm
      rw [e,h.symm_apply_apply] at hu'
      have eu : a = u := C.inj hu'
      exact ⟨⟨b,hb,h₀'⟩,by rw [← hb,← hu,← eu,ha]⟩
    exact eventually_nhdsWithin_iff.mp hh
  have hR : ∀ᶠ z in 𝓝 y.val, z ∈ slice B s →
      G z ∈ dolSlice p C s ∧ F (G z) = z := by
    have ht : Tendsto G (𝓝[slice B s] y.val) (𝓝 x.val) := ey ▸ hg.continuousWithinAt
    have hh : ∀ᶠ z in 𝓝[slice B s] y.val,
        G z ∈ dolSlice p C s ∧ F (G z) = z := by
      filter_upwards [self_mem_nhdsWithin,
        (lift_near B.openD y hG).filter_mono nhdsWithin_le_nhds,
        ht.eventually (lift_near C.openD x hF)] with z hz h₁ h₂
      obtain ⟨a,ha,hg'⟩ := h₁
      obtain ⟨b,hb,hf'⟩ := h₂
      obtain ⟨c,hc,hc'⟩ := hz
      have h₀ : (B.c a).1 = s := by rw [show a = c from Subtype.ext (ha.trans hc.symm),hc']
      obtain ⟨v,hv,hv'⟩ := hg' h₀
      have ev : v = b := Subtype.ext (hv.trans (by rw [ha,hb]))
      subst v
      have h₀' : p (C.c b) = s := by
        rw [← hv']
        exact (h.symm ⟨chartPoint B a,h₀⟩).property
      obtain ⟨u,hu,hu'⟩ := hf' h₀'
      have e : (⟨C.c b,h₀'⟩ : {z : D // p z = s}) = h.symm ⟨chartPoint B a,h₀⟩ :=
        Subtype.ext hv'.symm
      rw [e,h.apply_symm_apply] at hu'
      have eu : a = u := B.inj (congrArg Subtype.val hu')
      exact ⟨⟨b,hb,h₀'⟩,by rw [← hb,← hu,← eu,ha]⟩
    exact eventually_nhdsWithin_iff.mp hh
  obtain ⟨e,_⟩ := speed_equiv hp (fun w => (hq w).trans (flat_speeds s B y w))
    hf hg ex ey hL hR
  exact ⟨e⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
