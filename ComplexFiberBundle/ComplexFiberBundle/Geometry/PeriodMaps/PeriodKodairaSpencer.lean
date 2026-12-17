import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedPeriodCharts
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The second fundamental form of F in the flat integral marking. -/

noncomputable section
open Set Filter
open scoped Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts


variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}

namespace Frame

variable (c : Frame E A)

/-- The second fundamental form in a local flat marking and an adapted frame. -/
def ks (x : E) (u : D k) : E →L[ℂ] D k :=
  (c.loc x).p.comp ((fderiv ℂ (fun y => (c.loc y).j) x).flip u)

theorem ks_apply (x : E) (u : D k) (ξ : E) :
    c.ks x u ξ = (c.loc x).p (fderiv ℂ (fun y => (c.loc y).j) x ξ u) := rfl

/-- The derivative of the chosen extension does not contribute after projection to B. -/
theorem ks_extension {x : E} (hx : x ∈ c.base.target) {a : E → D k}
    (ha : DifferentiableAt ℂ a x) (ξ : E) :
    (c.loc x).p (fderiv ℂ (fun y => (c.loc y).j (a y)) x ξ) = c.ks x (a x) ξ := by
  rw [fderiv_clm_apply (c.jhol x hx) ha]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add, HodgeFiber.pj, zero_add, ks_apply]

theorem ks_hol [FiniteDimensional ℂ E] {x : E} (hx : x ∈ c.base.target) (u : D k) (ξ : E) :
    DifferentiableAt ℂ (fun z : (E × D k) × E => c.ks z.1.1 z.1.2 z.2) ((x, u), ξ) := by
  have hj : AnalyticAt ℂ (fun y => (c.loc y).j) x :=
    differentiableOn_analyticOnNhd c.base.open_target
      (fun y hy => (c.jhol y hy).differentiableWithinAt) x hx
  have h1 : DifferentiableAt ℂ (fun z : (E × D k) × E => z.1.1) ((x, u), ξ) :=
    differentiableAt_fst.fst
  have h2 : DifferentiableAt ℂ (fun z : (E × D k) × E => z.1.2) ((x, u), ξ) :=
    differentiableAt_fst.snd
  have h3 : DifferentiableAt ℂ (fun z : (E × D k) × E => z.2) ((x, u), ξ) :=
    differentiableAt_snd
  exact ((c.phol x hx).comp _ h1).clm_apply
    (((hj.fderiv.differentiableAt.comp _ h1).clm_apply h3).clm_apply h2)

theorem ks_zero (x ξ : E) : c.ks x 0 ξ = 0 := by simp [ks_apply]

theorem ks_add (x : E) (u v : D k) (ξ : E) :
    c.ks x (u + v) ξ = c.ks x u ξ + c.ks x v ξ := by simp [ks_apply]

theorem ks_smul (x : E) (r : ℂ) (u : D k) (ξ : E) :
    c.ks x (r • u) ξ = r • c.ks x u ξ := by simp [ks_apply]

end Frame

namespace Variation

variable (V : Variation S E I k)

/-- A flat change of markings has zero derivative. The derivative of the transition
of the F coordinates lies in the filtration and vanishes after projection. -/
theorem ks_change (i j : I) (s : S) (hi : s ∈ (V.ch i).base.source)
    (hj : s ∈ (V.ch j).base.source) (u : D k) (ξ : E) :
    (V.ch j).ks ((V.ch j).base s) ((V.ch j).ff s (((V.ch i).ff s).symm u))
      (fderiv ℂ (fun y => (V.ch j).base ((V.ch i).base.symm y)) ((V.ch i).base s) ξ) =
    (V.ch j).bb s (((V.ch i).bb s).symm ((V.ch i).ks ((V.ch i).base s) u ξ)) := by
  let c := V.ch i
  let d := V.ch j
  let x := c.base s
  let φ : E → E := fun y => d.base (c.base.symm y)
  let a : E → D k := fun y => d.ff (c.base.symm y) ((c.ff (c.base.symm y)).symm u)
  let T := ((c.flat s).symm.trans (d.flat s)).toContinuousLinearMap
  have hx : x ∈ c.base.target := c.base.map_source hi
  have hs : c.base.symm x = s := c.base.left_inv hi
  have hd : c.base.symm x ∈ d.base.source := hs.symm ▸ hj
  have he : φ x = d.base s := congrArg d.base hs
  have ha : a x = d.ff s ((c.ff s).symm u) := by dsimp [a]; rw [hs]
  have hφ : DifferentiableAt ℂ φ x := V.baseHol i j x hx hd
  have hpair : DifferentiableAt ℂ (fun y : E => (y, u)) x :=
    (show DifferentiableAt ℂ (fun y : E => y) x from differentiableAt_id).prodMk (differentiableAt_const u)
  have hA' := V.fHol i j x hx hd u
  have hA'' := hA'.comp (f := fun y : E => (y, u)) x hpair
  have hA : DifferentiableAt ℂ a x := hA''
  have hjx : φ x ∈ d.base.target := d.base.map_source hd
  have heq : (fun y => (d.loc (φ y)).j (a y)) =ᶠ[𝓝 x]
      (fun y => T ((c.loc y).j u)) := by
    have ht : Tendsto c.base.symm (𝓝 x) (𝓝 s) := hs ▸ c.base.symm.continuousAt hx
    filter_upwards [ht (V.flatChange i j s hi hj), ht (d.base.open_source.mem_nhds hj),
      c.base.open_target.mem_nhds hx] with y hT hy hyx
    let v := c.base.symm y
    change ((c.flat v).symm.trans (d.flat v)) = (c.flat s).symm.trans (d.flat s) at hT
    change (d.loc (d.base v)).j (d.ff v ((c.ff v).symm u)) =
      ((c.flat s).symm.trans (d.flat s)) ((c.loc y).j u)
    have huc := c.jchange v (c.base.map_target hyx) ((c.ff v).symm u)
    have hv : c.base v = y := c.base.right_inv hyx
    rw [ContinuousLinearEquiv.apply_symm_apply, hv] at huc
    rw [d.jchange v hy, ← hT, huc]
    simp
  have hjφ := (d.jhol (φ x) hjx).comp x hφ
  have hU : DifferentiableAt ℂ (fun y => (c.loc y).j u) x :=
    (c.jhol x hx).clm_apply (differentiableAt_const u)
  change (fun y => (((fun r => (d.loc r).j) ∘ φ) y) (a y)) =ᶠ[𝓝 x]
    (T ∘ (fun y => (c.loc y).j u)) at heq
  have he' := congrArg (fun L : E →L[ℂ] H k => (d.loc (φ x)).p (L ξ)) heq.fderiv_eq
  rw [fderiv_clm_apply hjφ hA, fderiv_comp x (d.jhol (φ x) hjx) hφ,
    fderiv_comp x T.differentiableAt hU, T.fderiv] at he'
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add, HodgeFiber.pj, zero_add] at he'
  rw [ha, he] at he'
  have hp (v : H k) : (d.loc (d.base s)).p (T v) =
      d.bb s ((c.bb s).symm ((c.loc x).p v)) := by
    change (d.loc (d.base s)).p (d.flat s ((c.flat s).symm v)) = _
    have eq := c.pchange s hi ((c.flat s).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at eq
    rw [d.pchange s hj]
    dsimp only [x]
    rw [eq, ContinuousLinearEquiv.symm_apply_apply]
  rw [hp, c.ks_extension hx (differentiableAt_const u)] at he'
  exact he'

end Variation
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
