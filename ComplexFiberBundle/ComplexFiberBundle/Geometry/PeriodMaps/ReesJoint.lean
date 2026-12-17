import ComplexFiberBundle.Geometry.PeriodMaps.ReesConnection

/-! The Rees connection matrix is holomorphic in all coordinates up to the
central fiber, and the coefficient of the section derivative is exactly t. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}
    (c : Frame E A) {x : E} {z w : E → Pair k}

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

def coeff (x : E) (w : Pair k) (ξ : E) (t : ℂ) : Pair k :=
  encode (c.loc x) t
    ((fderiv ℂ (fun y => (c.loc y).j) x ξ) w.1 +
      t • (fderiv ℂ (fun y => (c.loc y).t) x ξ) w.2)

theorem encode_linear (a : HodgeFiber k) (t : ℂ) (w : Pair k) :
    encode a t (a.j w.1 + t • a.t w.2) = t • w := by
  rw [encode_apply]
  simp only [map_add,map_smul,rt,a.rj,a.pj,a.pt,smul_zero,add_zero,zero_add]
  rfl

theorem leibniz (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x) (ξ : E) (t : ℂ) :
    extension c z x ξ t = coeff c x (z x) ξ t + t • (fderiv ℂ z x ξ) := by
  have hj : formDerivative c z x ξ =
      (fderiv ℂ (fun y => (c.loc y).j) x ξ) (z x).1 + (c.loc x).j (fderiv ℂ z x ξ).1 := by
    change fderiv ℂ (fun y => (c.loc y).j (Prod.fst (z y))) x ξ = _
    rw [fderiv_clm_apply (c.jhol x hx) hz.fst]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      hz.hasFDerivAt.fst.fderiv]
    exact add_comm _ _
  have hb : liftDerivative c z x ξ =
      (fderiv ℂ (fun y => (c.loc y).t) x ξ) (z x).2 + (c.loc x).t (fderiv ℂ z x ξ).2 := by
    change fderiv ℂ (fun y => (c.loc y).t (Prod.snd (z y))) x ξ = _
    rw [fderiv_clm_apply (c.thol x hx) hz.snd]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      hz.hasFDerivAt.snd.fderiv]
    exact add_comm _ _
  rw [extension,hj,hb,smul_add,add_add_add_comm,map_add,encode_linear]
  rfl

theorem coeff_zero (x : E) (w : Pair k) (ξ : E) :
    coeff c x w ξ 0 = (0, c.ks x w.1 ξ) := by
  rw [coeff,encode_apply,zero_smul,zero_smul,add_zero]
  rfl

abbrev Args (E : Type*) (k : ℕ) := (E × Pair k) × E × ℂ

theorem coeff_hol [FiniteDimensional ℂ E] (v : Args E k)
    (hv : v.1.1 ∈ c.base.target) :
    DifferentiableAt ℂ (fun z : Args E k => coeff c z.1.1 z.1.2 z.2.1 z.2.2) v := by
  have hj : AnalyticAt ℂ (fun y => (c.loc y).j) v.1.1 :=
    differentiableOn_analyticOnNhd c.base.open_target
      (fun y hy => (c.jhol y hy).differentiableWithinAt) _ hv
  have hb : AnalyticAt ℂ (fun y => (c.loc y).t) v.1.1 :=
    differentiableOn_analyticOnNhd c.base.open_target
      (fun y hy => (c.thol y hy).differentiableWithinAt) _ hv
  have h : DifferentiableAt ℂ (fun z : Args E k => z) v := differentiableAt_id
  have h₁ := ((hj.fderiv.differentiableAt.comp v h.fst.fst).clm_apply h.snd.fst).clm_apply
    h.fst.snd.fst
  have h₂ := ((hb.fderiv.differentiableAt.comp v h.fst.fst).clm_apply h.snd.fst).clm_apply
    h.fst.snd.snd
  have hw := h₁.add (h.snd.snd.smul h₂)
  exact (h.snd.snd.smul (((c.rhol _ hv).comp v h.fst.fst).clm_apply hw)).prodMk
    (((c.phol _ hv).comp v h.fst.fst).clm_apply hw)

theorem scaledGM_matrix (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) {t : ℂ} (ht : t ≠ 0) :
    scaledGM c z x ξ t = coeff c x (z x) ξ t + t • (fderiv ℂ z x ξ) :=
  (extension_nonzero c hx hz ξ ht).trans (leibniz c hx hz ξ t)

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
