import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGraphGerm
import ComplexFiberBundle.Geometry.HodgeVariation.SectionProjection
import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

structure ChartFibration (r : Plots X) (p : X → U) (M : ComplexBase U) : Prop where
  stable : ParamStable r
  atlas : ∀ z, ∃ C : GeometricChart r, z ∈ range C.c
  base : ∀ T a, Saturated r T a → M.plots T (p ∘ a)
  sections : ChartSections r p M

/-- Holomorphic inverse on a pullback graph implies joint holomorphicity
of the forward map, using just its fixed-fiber restrictions. -/
theorem comparison_plots (hp : ChartFibration r p M) (hq : ChartFibration s q N)
    (hφ : ComplexBase.Hol M N φ) (hh : PairInverse p q φ H G)
    (hH : VerticalRead r s p H) (hG : GraphRead r s M q φ G)
    {T : Parameter} {a : T.Pts → X} (ha : Saturated r T a) :
    Saturated s T (H ∘ a) := by
  apply Saturated.locality
  intro D k hk t
  let v := a ∘ k
  have hv : Saturated r D v := Descent.stable r T D a k ha hk
  obtain ⟨A,x,hx⟩ := hp.atlas (v t)
  obtain ⟨C,y,hy⟩ := hq.atlas (H (A.c x))
  obtain ⟨P,hP⟩ := chart_projection hp.stable hp.base hp.sections A x
  obtain ⟨Q,hQ⟩ := chart_projection hq.stable hq.base hq.sections C y
  obtain ⟨J,_,dj,ej⟩ := comparison_germ hp.stable hq.stable
    (show ProjectionAt p M A x P from hP) (show ProjectionAt q N C y Q from hQ)
      hφ hh hH hG hy.symm
  obtain ⟨f,hf,df,ef⟩ := chart_lift hp.stable A hv t x hx.symm
  have tt : Tendsto f (𝓝 t.val) (𝓝 x.val) := by rw [← hf]; exact df.continuousAt
  have hjf : ∀ᶠ z in 𝓝 t.val, AnalyticAt ℂ (J ∘ f) z :=
    ((show AnalyticAt ℂ J (f t.val) from hf.symm ▸ dj).comp df).eventually_analyticAt
  have tc : ContinuousAt (fun z : D.Pts => z.val) t := continuous_subtype_val.continuousAt
  have hn : ∀ᶠ z in 𝓝 t, (J ∘ f) z.val ∈ C.D.region ∧
      AnalyticAt ℂ (J ∘ f) z.val ∧ coord C y ((J ∘ f) z.val) = H (v z) := by
    filter_upwards [ef,tc.eventually (tt.eventually ej),tc.eventually hjf] with z hz h₁ h₂
    exact ⟨h₁.1,h₂,h₁.2.trans (congrArg H hz.2)⟩
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp hn
  refine ⟨W,oW,mW,?_⟩
  let D' := paramPart D W oW
  let i := pin D W oW
  have hi (z : D'.Pts) : i z ∈ W := by
    obtain ⟨w,hw,he⟩ := z.property
    rwa [show i z = w from Subtype.ext he.symm]
  have hm (z : D'.Pts) : (J ∘ f) z.val ∈ C.D.region := (hW (hi z)).1
  have ht (z : D'.Pts) : ParamAt D' (fun u => (J ∘ f) u.val) z :=
    ⟨J ∘ f,((hW (hi z)).2.1.eventually_analyticAt.mono fun _ h => h.differentiableAt),
      Eventually.of_forall fun _ => rfl⟩
  have hz := chart_param C y ht hm
  have he : (fun z : D'.Pts => C.c (ret y ((J ∘ f) z.val))) =
      fun z : D'.Pts => H (a (k (i z))) := funext fun z => (hW (hi z)).2.2
  rw [he] at hz
  exact hz

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
