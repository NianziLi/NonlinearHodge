import ComplexFiberBundle.Geometry.HodgeVariation.CrossVelocityCoordinates

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {s t r r' : S}
    {N : MarkedNeighborhood A s} {M : MarkedNeighborhood A t}
    {D D' : Type*} {plots : Plots D} {plots' : Plots D'} {U U' : Set S}
    {H : D ≃ Part L A U} {H' : D' ≃ Part L A U'}
    {C : GeometricChart plots} {C' : GeometricChart plots'} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}
    (k : ProductGerm H (flatProduct N L).product C a B b r)
    (k' : ProductGerm H' (flatProduct M L).product C' a' B' b' r)

theorem cross_germ
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val)
    {F : Coord C.D.dim → Coord C'.D.dim} (he : F a.val = a'.val)
    (hd : DifferentiableAt ℂ F a.val)
    (hm : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z ∧ u'.val = F z ∧ (H (C.c u)).val = (H' (C'.c u')).val)
    {W : Coord B.D.dim → Coord B'.D.dim}
    (hw : OverTransition (fiberChange N M L (k.overlapPoint k' hc)) B B' b b' W) :
    (fun z => k'.Z (F z)) =ᶠ[𝓝 a.val]
      (fun z => ((k.Z z).1,W (k.Z z).2)) := by
  have ht : Tendsto F (𝓝 a.val) (𝓝 a'.val) := he ▸ hd.continuousAt.tendsto
  have hw₀ : Tendsto (fun z => (k.Z z).2) (𝓝 a.val) (𝓝 b.val) := by
    have hz : (k.Z a.val).2 = b.val := by rw [k.zero]
    exact hz ▸ k.diff.continuousAt.snd.tendsto
  filter_upwards [hm,k.reads,ht.eventually k'.reads,hw₀.eventually hw.2.2,
    k.fiber_change_near k' genus hs hc] with z hz h h' hW hA
  obtain ⟨u,w,hu,eu,ez,hz'⟩ := h
  obtain ⟨v,p,hv,ev,ez',hp⟩ := h'
  obtain ⟨u',v',eu',ev',eq⟩ := hz
  have hu' : u' = u := Subtype.ext (eu'.trans eu.symm)
  have hv' : v' = v := Subtype.ext (ev'.trans ev.symm)
  subst u' v'
  have h₁ : ((flatProduct N L).τ ⟨(H (C.c u)).val,hu⟩).1.val =
      ((flatProduct M L).τ ⟨(H' (C'.c v)).val,hv⟩).1.val := by
    exact ((flatProduct N L).base_eq ⟨(H (C.c u)).val,hu⟩).trans
      ((congrArg (fun y : SmoothPart L (curveCoordinates A) => y.val.1) eq).trans
        ((flatProduct M L).base_eq ⟨(H' (C'.c v)).val,hv⟩).symm)
  have hx : (B.c w).1 = s := by
    change (chartPoint B w).val.1 = s
    rw [← ez]
    exact ((flatProduct N L).τ ⟨(H (C.c u)).val,hu⟩).2.property
  obtain ⟨p',hp',hJ⟩ := hW w (by rw [hz']) hx
  have hi : (⟨chartPoint B w,hx⟩ : FiberSpace L (curveCoordinates A) s) =
      ((flatProduct N L).τ ⟨(H (C.c u)).val,hu⟩).2 := Subtype.ext ez.symm
  rw [hi,hA u v eu eq hu hv] at hJ
  have hpp : p' = p := B'.inj (congrArg Subtype.val (hJ.symm.trans ez'))
  subst p'
  rw [hp]
  have h₂ : (k.Z z).1 = (k'.Z (F z)).1 := by
    rw [hp,hz']
    exact congrArg ((Common.base A).c r) h₁
  exact Prod.ext (by rw [h₂,hp]) hp'

theorem cross_velocity
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val)
    {F : Coord C.D.dim → Coord C'.D.dim} (he : F a.val = a'.val)
    (hd : DifferentiableAt ℂ F a.val)
    (hm : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z ∧ u'.val = F z ∧ (H (C.c u)).val = (H' (C'.c u')).val)
    {W : Coord B.D.dim → Coord B'.D.dim}
    (hw : OverTransition (fiberChange N M L (k.overlapPoint k' hc)) B B' b b' W)
    (v : Coord C.D.dim) :
    (k'.E (fderiv ℂ F a.val v)).2.val = fderiv ℂ W b.val (k.E v).2.val ∧
    (k'.E (fderiv ℂ F a.val v)).1 = (k.E v).1 := by
  have d₁ := k'.diff.hasFDerivAt
  rw [← he] at d₁
  have e₁ := d₁.comp a.val (hd.hasFDerivAt.restrictScalars ℝ)
  rw [he] at e₁
  have e₀ : (k.Z a.val).2 = b.val := by rw [k.zero]
  have d₂ := hw.2.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [← e₀] at d₂
  have e₂ := d₂.comp a.val k.diff.hasFDerivAt.snd
  rw [e₀] at e₂
  have hg := k.cross_germ k' genus hs hc he hd hm hw
  have hh := e₁.unique ((k.diff.hasFDerivAt.fst.prodMk e₂).congr_of_eventuallyEq hg)
  have hv := DFunLike.congr_fun hh v
  change fderiv ℝ k'.Z a'.val (fderiv ℂ F a.val v) =
    ((fderiv ℝ k.Z a.val v).1,fderiv ℂ W b.val (fderiv ℝ k.Z a.val v).2) at hv
  rw [k'.velocity,k.velocity] at hv
  exact ⟨congrArg Prod.snd hv,congrArg Prod.fst hv⟩

/-- At an intersection of two marking neighborhoods the map on the
de Rham velocity is the actual differential of the fixed change of
marking. It intertwines the entire real derivative, its base component,
and the normalized complex-linear component. -/
theorem cross_equiv
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val)
    {F : Coord C.D.dim → Coord C'.D.dim} (he : F a.val = a'.val)
    (hd : DifferentiableAt ℂ F a.val)
    (hm : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z ∧ u'.val = F z ∧ (H (C.c u)).val = (H' (C'.c u')).val) :
    ∃ E : ↥(verticalTangent B s b) ≃ₗ[ℂ] ↥(verticalTangent B' t b'),
      (∀ v, (k'.E (fderiv ℂ F a.val v)).2.val = (E (k.E v).2).val) ∧
      (∀ v, (k'.E (fderiv ℂ F a.val v)).1 = (k.E v).1) ∧
      (∀ v, k'.complexComponent (fderiv ℂ F a.val v) = E (k.complexComponent v)) ∧
      ∃ (W : Coord B.D.dim → Coord B'.D.dim) (W' : Coord B'.D.dim → Coord B.D.dim),
        OverTransition (fiberChange N M L (k.overlapPoint k' hc)) B B' b b' W ∧
        OverTransition (fiberChange N M L (k.overlapPoint k' hc)).symm B' B b' b W' ∧
        (∀ v, (E v).val = fderiv ℂ W b.val v.val) ∧
        (∀ w, (E.symm w).val = fderiv ℂ W' b'.val w.val) := by
  let j := k.overlapPoint k' hc
  obtain ⟨W,W',E,hW,hW',hE,hE'⟩ := fiber_equiv N M (fiberChange N M L j)
    (fiberChange_hol N M L j) (fiberChange_inv_hol N M L j)
    B B' b b' k.chart_base (k.fiber_center k' hc) k.velocities k'.velocities
  have hh := k.cross_velocity k' genus hs hc he hd hm hW
  have eq (v : Coord C.D.dim) :
      ((k'.E (fderiv ℂ F a.val v)).2 : ↥(verticalTangent B' t b')) = E (k.E v).2 :=
    Subtype.ext ((hh v).1.trans (hE _).symm)
  refine ⟨E,fun v => congrArg Subtype.val (eq v),fun v => (hh v).2,?_,
    W,W',hW,hW',hE,hE'⟩
  intro v
  unfold complexComponent
  rw [← map_smul (fderiv ℂ F a.val) Complex.I,eq,eq]
  exact normal_change E (k.E v).2 (k.E (Complex.I • v)).2

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
