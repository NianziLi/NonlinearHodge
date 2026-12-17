import ComplexFiberBundle.Geometry.HodgeVariation.VerticalRetraction
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

variable {B E Y : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : B × E → Y} {C : B →L[ℂ] Y} {D : E →L[ℂ] Y}


/-- Even over a singular reduced parameter, it suffices to extend the
ambient coefficients. The prescribed base extension is left unchanged. -/
theorem extend_solution (hz : F 0 = 0) (hs : ContDiffAt ℂ 1 F 0)
    (hd : HasFDerivAt F (C.coprod D) 0) (S : Y →L[ℂ] E)
    (hS : ∀ y, D (S y) = y)
    {T : Parameter} {t : T.Pts} (b : Coord T.dim → B) (q : T.Pts → E)
    (hb : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ b z)
    (hq : ParamAt T q t) (h₀ : (b t.val,q t) = 0)
    (hF : ∀ᶠ y in 𝓝 t, F (b y.val,q y) = 0) :
    ∃ v : Coord T.dim → E,
      (∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ v z ∧ F (b z,v z) = 0) ∧
      ∀ᶠ y in 𝓝 t, v y.val = q y := by
  obtain ⟨r,_,cr,hr⟩ := solution_retraction hz hs hd S hS
  obtain ⟨u,du,eu⟩ := hq
  let a := fun z => (b z,u z)
  have da : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ a z :=
    (hb.and du).mono fun _ h => h.1.prodMk h.2
  have ca : Tendsto a (𝓝 t.val) (𝓝 0) := by
    have h : a t.val = 0 := by simpa only [a,eu.self_of_nhds] using h₀
    simpa only [h] using da.self_of_nhds.continuousAt.tendsto
  refine ⟨fun z => (r (a z)).2,?_,?_⟩
  · filter_upwards [da,ca.eventually hr,ca.eventually (cr.eventually (by simp))] with z dz hz cz
    refine ⟨((cz.differentiableAt one_ne_zero).comp z dz).snd,?_⟩
    have he : (r (a z)).1 = b z := hz.1
    rw [← he]
    exact hz.2.1
  · have ct : ContinuousAt (fun p : T.Pts => p.val) t := continuous_subtype_val.continuousAt
    filter_upwards [eu,hF,ct.eventually (ca.eventually hr)] with y hy hf hr'
    have h : F (a y.val) = 0 := by simp only [a,hy,hf]
    rw [hr'.2.2 h]
    exact hy

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
