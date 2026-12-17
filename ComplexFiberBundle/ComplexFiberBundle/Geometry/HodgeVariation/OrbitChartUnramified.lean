import ComplexFiberBundle.Geometry.HodgeVariation.OrbitChartDerivative

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} {r : Plots X} {n : ℕ}

namespace OrbitChart

variable (O : OrbitChart r n) (C : GeometricChart r)

/-- A comparison of the actual parameter classes in both directions,
including the derivatives of the inverse holomorphic parameterizations. -/
theorem unramified_comparison (hr : ParamStable r)
    (p : (openParam O.U O.op).Pts) (x : C.D.Pts) (hx : O.w p = C.c x)
    (hs : ∀ g, O.act g p = p → NoReflection (fderiv ℂ (O.actionMap g) p.val)) :
    ∃ (f : Coord n → Coord C.D.dim) (b : Coord C.D.dim → Coord n)
      (D : Coord n ≃L[ℂ] Coord C.D.dim),
      f p.val = x.val ∧ b x.val = p.val ∧
      AnalyticAt ℂ f p.val ∧ AnalyticAt ℂ b x.val ∧
      HasFDerivAt f D.toContinuousLinearMap p.val ∧
      HasFDerivAt b D.symm.toContinuousLinearMap x.val ∧
      (∀ᶠ z in 𝓝 p.val, b (f z) = z ∧
        ∃ y : (openParam O.U O.op).Pts, ∃ u : C.D.Pts,
          y.val = z ∧ u.val = f z ∧ O.w y = C.c u) ∧
      (∀ᶠ z in 𝓝 x.val, f (b z) = z ∧
        ∃ y : (openParam O.U O.op).Pts, ∃ u : C.D.Pts,
          y.val = b z ∧ u.val = z ∧ O.w y = C.c u) := by
  have hn : n = C.D.dim := O.dimension_eq C hr (x := x) ⟨p,hx⟩
  subst n
  obtain ⟨f,hf,ha,he⟩ := O.coordinate_germ C hr p x hx
  have hi := O.coordinate_derivative C hr p x hx hs ha he
  have hu : IsUnit (fderiv ℂ f p.val) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,
      LinearMap.injective_iff_surjective (f := (fderiv ℂ f p.val).toLinearMap) |>.mp hi⟩
  let D := ContinuousLinearEquiv.ofUnit hu.unit
  have hd : HasStrictFDerivAt f D.toContinuousLinearMap p.val := ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph f
  have hb : AnalyticAt ℂ e.symm (f p.val) := by
    obtain ⟨P,hP⟩ := ha
    apply (e.hasFPowerSeriesAt_symm hd.mem_toOpenPartialHomeomorph_source
      (p := P) hP (i := D) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℂ _ _).injective
    exact (hP.hasFDerivAt.unique hd.hasFDerivAt).trans
      ((continuousMultilinearCurryFin1 ℂ _ _).apply_symm_apply D.toContinuousLinearMap).symm
  refine ⟨f,e.symm,D,hf,?_,ha,?_,hd.hasFDerivAt,?_,hd.eventually_left_inverse.and he,?_⟩
  · rw [← hf]
    exact hd.localInverse_apply_image
  · rwa [← hf]
  · rw [← hf]
    exact hd.to_localInverse.hasFDerivAt
  · rw [← hf]
    filter_upwards [hd.eventually_right_inverse,hd.localInverse_tendsto.eventually he]
      with z hz hez
    obtain ⟨y,u,hy,hu,h⟩ := hez
    exact ⟨hz,y,u,hy,hu.trans hz,h⟩

/-- The stabilizer need not be trivial as an abstract group. Every
element fixing the chosen smooth representative acts trivially as a germ. -/
theorem stabilizer_germ (hr : ParamStable r)
    (p : (openParam O.U O.op).Pts) (x : C.D.Pts) (hx : O.w p = C.c x)
    (hs : ∀ g, O.act g p = p → NoReflection (fderiv ℂ (O.actionMap g) p.val))
    (g : O.Γ) (hg : O.act g p = p) :
    O.actionMap g =ᶠ[𝓝 p.val] id := by
  obtain ⟨f,b,_,_,_,_,_,_,_,he,_⟩ := O.unramified_comparison C hr p x hx hs
  have ht : Tendsto (O.actionMap g) (𝓝 p.val) (𝓝 p.val) := by
    have h : O.actionMap g p.val = p.val := (O.actionMap_apply g p).trans
      (congrArg Subtype.val hg)
    have h' : Tendsto (O.actionMap g) (𝓝 p.val) (𝓝 (O.actionMap g p.val)) :=
      (O.analytic_actionMap g p).continuousAt
    rwa [h] at h'
  filter_upwards [he,ht.eventually he] with z hz hw
  obtain ⟨hl,y,u,hy,hu,h₁⟩ := hz
  obtain ⟨hr',y',u',hy',hu',h₂⟩ := hw
  have hh : O.act g y = y' := Subtype.ext (by rw [← actionMap_apply,hy,hy'])
  have heq : u = u' := C.inj (h₁.symm.trans
    (((O.orbits _ _).mpr ⟨g,hh⟩).trans h₂))
  exact hr'.symm.trans ((congrArg b
    (hu'.symm.trans ((congrArg Subtype.val heq.symm).trans hu))).trans hl)

end OrbitChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
