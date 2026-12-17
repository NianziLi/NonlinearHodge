import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHodgeHomeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.ModelFibrationCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s : S}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    (g : ProductGerm.FiberCoordinates B s b)

theorem fiber_inv {m : ℕ} {p : Coord m}
    (v : Coord m → Coord B.D.dim) (hv : v p = b.val) (hd : ContDiffAt ℝ ∞ v p) :
    (g.inv ∘ v) p = 0 ∧ ContDiffAt ℝ ∞ (g.inv ∘ v) p ∧
    ∀ᶠ z in 𝓝 p, ∀ w : B.D.Pts, w.val = v z → ∀ hw : (chartPoint B w).val.1 = s,
      g.value ((g.inv ∘ v) z) = flatValue (L := L) (A := A) ⟨chartPoint B w,hw⟩ := by
  have e : (g.inv ∘ v) p = 0 := by
    rw [Function.comp_apply,hv,← g.center]
    exact g.inverse.self_of_nhds
  have d₀ : ContDiffAt ℝ ∞ (g.inv ∘ v) p := by
    refine ContDiffAt.comp p ?_ hd
    rw [hv]
    exact (g.hi.contDiffAt (n := ∞)).restrict_scalars ℝ
  have tv : Tendsto v (𝓝 p) (𝓝 b.val) := hv ▸ hd.continuousAt.tendsto
  have tg : Tendsto (g.inv ∘ v) (𝓝 p) (𝓝 0) := e ▸ d₀.continuousAt.tendsto
  refine ⟨e,d₀,?_⟩
  have hb := B.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds g.onto
  filter_upwards [tv.eventually hb,tg.eventually g.value_spec] with z hz he
  intro w hw hw'
  obtain ⟨w',hh,hw₁⟩ := hz
  obtain ⟨u,hu,eu,ee⟩ := he
  have e₁ : w' = w := Subtype.ext (hw₁.trans hw.symm)
  subst w'
  have e₂ : u = w := Subtype.ext (eu.symm.trans ((congrArg (g.ψ ∘ g.inv) hw.symm).trans (hh hw')))
  subst u
  exact ee

variable {E Z ι κ η Δ Y : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → Y → Type*} [∀ a t, TopologicalSpace (V a t)]
    (J : ∀ a t, Atlas (V a t) E (CurveFiber f s) G ι)
    (c : Y → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (χ : ∀ t, Marked.AtBase J c K k t ≃ FiberSpace L (curveCoordinates A) s)
    (T : ComplexBase Y)

theorem product_on_plot (hχ : ProductReadout J c K k χ T ∞)
    {P : Parameter} (ho : IsOpen P.region) (p : P.Pts)
    (v : P.Pts → Marked.Total J c K k)
    (hv : Saturated (Marked.totalPlots J c K k T) P v)
    (hc : chartPoint B b = (character J c K k χ (v p)).val) :
    ∃ w : Coord P.dim → Coord B.D.dim, w p.val = b.val ∧ ContDiffAt ℝ ∞ w p.val ∧
      ∀ᶠ z in 𝓝 p.val, ∃ (a : P.Pts) (u : B.D.Pts),
        a.val = z ∧ u.val = w z ∧ chartPoint B u = (character J c K k χ (v a)).val := by
  obtain ⟨U,u,R,y,hu,hy,h,hh,dh,eh⟩ := hχ (v p)
  obtain ⟨l,hl,dl,el⟩ := saturated_analytic (total_stable J c K k T) ho U u hv p hu
  obtain ⟨m,hm,dm,em⟩ := saturated_analytic (classifying_stable L _) R.openD B b
    R.saturated y (congrArg Subtype.val (hc.trans hy.symm))
  have tl : Tendsto l (𝓝 p.val) (𝓝 u.val) := hl ▸ dl.continuousAt.tendsto
  have th : Tendsto h (𝓝 u.val) (𝓝 y.val) := hh ▸ dh.continuousAt.tendsto
  refine ⟨m ∘ h ∘ l,by rw [Function.comp_apply,Function.comp_apply,hl,hh,hm],?_,?_⟩
  · refine ContDiffAt.comp _ ?_ (ContDiffAt.comp _ ?_ (dl.of_le le_top))
    · rw [Function.comp_apply,hl,hh]
      exact dm.of_le le_top
    · rw [hl]
      exact dh
  filter_upwards [el,tl.eventually eh,(th.comp tl).eventually em] with z hz he hm'
  obtain ⟨a,r,ha,hr,et⟩ := hz
  obtain ⟨r',u',hr',hu',e₁⟩ := he
  obtain ⟨u'',d',hu'',hd',e₂⟩ := hm'
  have e₃ : r' = r := Subtype.ext (hr'.trans hr.symm)
  have e₄ : u'' = u' := Subtype.ext (hu''.trans hu'.symm)
  subst r' u''
  refine ⟨a,d',ha,hd',?_⟩
  rw [et] at e₁
  exact (Subtype.ext e₂ : chartPoint B d' = chartPoint R u').trans e₁

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
