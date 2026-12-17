import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyCoverage
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section
open Set Filter
open scoped Topology Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped ContDiff

variable {X : Type*} {r : Plots X} (C : GeometricChart r)

theorem derivative_continuous (u : X → ℂ)
    (h : ∀ t : C.D.Pts, DifferentiableAt ℂ (chartPull C u) t.val) :
    Continuous (fun t : C.D.Pts => fderiv ℂ (chartPull C u) t.val) := by
  let E := Coord C.D.dim
  let i := ContinuousLinearMap.restrictScalarsIsometry ℂ E ℂ ℝ ℝ
  apply i.isometry.isEmbedding.isInducing.continuous_iff.mpr
  have he : i ∘ (fun t : C.D.Pts => fderiv ℂ (chartPull C u) t.val) =
      (fun t : C.D.Pts => fderiv ℝ (chartPull C u) t.val) := by
    funext t
    exact ((h t).hasFDerivAt.restrictScalars ℝ).fderiv.symm
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : ContDiffAt ℝ ∞ (chartPull C u) x.val := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [C.openD.mem_nhds x.property] with y hy
    exact h ⟨y,hy⟩
  exact (hh.continuousAt_fderiv (by simp)).comp continuous_subtype_val.continuousAt

abbrev Triples := (C.D.Pts × Coord C.D.dim) × ℂ

variable {C} {R : Set (Triples C)} {D : C.D.Pts → Coord C.D.dim →L[ℂ] ℂ}

theorem value_of_closure (hD : Continuous D)
    (hR : ∀ y v d, ((y,v),d) ∈ R → d = D y v)
    {x : C.D.Pts} {v : Coord C.D.dim} {d : ℂ}
    (hx : ((x,v),d) ∈ closure R) : d = D x v := by
  have hcl : IsClosed {p : Triples C | p.2 = D p.1.1 p.1.2} :=
    isClosed_eq continuous_snd ((hD.comp continuous_fst.fst).clm_apply continuous_fst.snd)
  exact closure_minimal (fun p hp => hR _ _ _ hp) hcl hx

theorem closure_value (hr : ParamStable r) (hD : Continuous D)
    (hR : ∀ (Q : Parameter) (w : Q.Pts → X), r Q w →
      ∀ y : C.D.Pts, FullAt (P := Q) C w y →
      ∀ v, ((y,v),D y v) ∈ R)
    {x : C.D.Pts} (hx : Covered C x) (v : Coord C.D.dim) :
    ((x,v),D x v) ∈ closure R := by
  obtain ⟨U,hU,w,hw,hw'⟩ := hx
  let a : C.D.Pts → Triples C := fun y => ((y,v),D y v)
  have ha : Continuous a :=
    (continuous_id.prodMk continuous_const).prodMk (hD.clm_apply continuous_const)
  have hx' := closure_full C hr hw x hw'
  have hs : a '' {y | FullAt (P := openParam U hU) C w y} ⊆ R := by
    rintro _ ⟨y,hy,rfl⟩
    exact hR _ _ hw y hy v
  exact closure_mono hs (image_closure_subset_closure_image ha ⟨x,hx',rfl⟩)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
