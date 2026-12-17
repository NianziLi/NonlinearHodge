import ComplexFiberBundle.Geometry.PeriodMaps.FlatStalkRank

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (p : Products f) {s : S} {V : Opens S}

abbrev invO (f : X → S) := invCoeff f (analyticGerms E) (analyticCoordinates E)

include p in
theorem locally_constant (x : CurveFiber f s) {v : X → ℂ} (hv : v ∈ invO E f x.val) :
    (fun y : CurveFiber f s => v y.val) ∈ complexCoeff (CurveFiber f s) x := by
  obtain ⟨_,_,a,_,ha⟩ := (invCoeff_analytic_iff E p.cont _ _).mp hv
  refine ⟨a s,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually ha] with y hy
  exact hy.2.trans (congrArg a y.property)

def traceCode (hs : s ∈ V) (u : Code (invO E f) (preOpen p.cont V)) :
    Code (complexCoeff (CurveFiber f s)) ⊤ where
  rep x y := u.rep x.val y.val
  lift x _ := by
    have hx : x.val ∈ preOpen p.cont V := by
      change f x.val ∈ V
      rw [x.property]
      exact hs
    obtain ⟨b,hb⟩ := u.lift x.val hx
    refine ⟨fun z => b z.val,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hb] with y hy
    exact locally_constant E p y hy

def traceOne (hs : s ∈ V) :
    HOne (invO E f) (preOpen p.cont V) → TopOne (CurveFiber f s) := by
  refine Quot.lift (fun u => cls _ (traceCode E p hs u)) ?_
  rintro u v ⟨a,ha⟩
  apply (eq_classes _ _).mpr
  refine ⟨fun z => a z.val,fun x _ => locally_constant E p x (ha x.val ?_)⟩
  change f x.val ∈ V
  rw [x.property]
  exact hs

def traceGerm (s : S) : holomorphic E p s → TopOne (CurveFiber f s) := by
  refine Quot.lift (fun u : NeighborhoodClass p.cont (invO E f) s =>
    traceOne E p u.mem u.cls) ?_
  intro u v h
  obtain ⟨i,hi⟩ := h
  rw [← hi]
  generalize u.cls = a
  exact Quot.inductionOn a (fun _ => rfl)

theorem trace_mixed (s : S) (m n : AnalyticStalk E s) (x y : holomorphic E p s) :
    traceGerm E p s (m • x + n • y) =
      analyticValue E s m • traceGerm E p s x + analyticValue E s n • traceGerm E p s y := by
  obtain ⟨U,hs,a,d,_,_,u,v,w,ea,ed,hx,hy,hz,e⟩ :=
    (mixed_actual p (analytic_local E) (analyticCoordinates E) analytic_ring s m n x y _).mpr rfl
  rw [hz,hx,hy,analyticValue_rep (show m.val = ↑a from ea),
    analyticValue_rep (show n.val = ↑d from ed)]
  change cls _ (traceCode E p hs w) =
    a s • cls _ (traceCode E p hs u) + d s • cls _ (traceCode E p hs v)
  rw [← cls_smul,← cls_smul,← cls_add]
  apply cls_ext
  intro r t
  change w.rep r.val t.val = a s * u.rep r.val t.val + d s * v.rep r.val t.val
  rw [e]
  simp only [mixFn,t.property]

def specialization (s : S) :
    holomorphic E p s →ₛₗ[analyticValue E s] TopOne (CurveFiber f s) where
  toFun := traceGerm E p s
  map_add' x y := by
    simpa only [one_smul,map_one] using trace_mixed E p s 1 1 x y
  map_smul' a x := by
    simpa only [zero_smul,add_zero,map_zero] using trace_mixed E p s a 0 x x

variable {E} {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

theorem specialization_flat (hs : s ∈ V) (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    specialization E (productsOfCurve family) s (MovingData.flatCodeGerm hf family hs a) =
      cls _ (flatRestrictCode hf.continuous hs a) := rfl

theorem specialization_commutes [ChartedSpace (Coord 1) (CurveFiber f s)]
    (hin : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f s => x.val))
    (u : holomorphic E p s) :
    fiberRestriction hf hin (analyticToOxLinear E D hf p s u) =
      projection 1 (CurveFiber f s) (specialization E p s u) := by
  refine Quot.inductionOn u ?_
  rintro ⟨U,hs,a⟩
  exact Quot.inductionOn a (fun _ => rfl)

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
