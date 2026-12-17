import ComplexFiberBundle.Geometry.HodgeVariation.RecenterProduct
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace ProductGerm

/-- Extend inverse derivatives from the moving images to fixed ambient
coordinates by choosing a left inverse at the center. -/
theorem smooth_left_inverse {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : V → W} {a : V}
    (hd : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ F z)
    (hi : Function.Injective (fderiv ℝ F a)) :
    ∃ L : V → W →L[ℝ] V, ∀ᶠ z in 𝓝 a,
      ContDiffAt ℝ ∞ L z ∧ ∀ v, L z (fderiv ℝ F z v) = v := by
  obtain ⟨g,hg⟩ := (fderiv ℝ F a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let G := g.toContinuousLinearMap
  let P : V → V →L[ℝ] V := fun z => G.comp (fderiv ℝ F z)
  have e : P a = 1 := by
    ext v
    exact DFunLike.congr_fun hg v
  have dp : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ P z := by
    filter_upwards [hd] with z hz
    exact contDiffAt_const.clm_comp (hz.fderiv_right (by simp))
  have hp : ∀ᶠ z in 𝓝 a, IsUnit (P z) :=
    dp.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (P a) by rw [e]; exact isUnit_one))
  refine ⟨fun z => (Ring.inverse (P z)).comp G,?_⟩
  filter_upwards [dp,hp] with z dz hz
  have hi : ContDiffAt ℝ ∞ Ring.inverse (P z) := by
    obtain ⟨u,he⟩ := hz
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  refine ⟨(hi.comp z dz).clm_comp contDiffAt_const,fun v => ?_⟩
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel (P z) hz) v

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    {r : S}

variable (k : ProductGerm H T C a B b r)

theorem injective_derivative : Function.Injective (fderiv ℝ k.Z a.val) := by
  intro v u he
  rw [k.velocity,k.velocity] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact k.E.injective (Prod.ext h₁ (Subtype.ext h₂))

private theorem lift_eventually {P : Parameter} (hp : IsOpen P.region) (x : P.Pts)
    {p : P.Pts → Prop} (h : ∀ᶠ t in 𝓝 x, p t) :
    ∀ᶠ v in 𝓝 x.val, ∃ t : P.Pts, t.val = v ∧ p t := by
  have hh := hp.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

/-- The vertical subspace does not depend on the choice of base coordinates. -/
theorem vertical_fst {u : C.D.Pts} {w : B.D.Pts}
    (J : ProductGerm H T C u B w (H (C.c u)).val.val.1)
    (hd : ContDiffAt ℝ ∞ k.Z u.val)
    (hb : (H (C.c u)).val.val.1 ∈ ((Common.base A).c r).source)
    (hs : SmoothInCharts H plots)
    (hh : ∀ᶠ z in 𝓝 u.val, ∃ i : C.D.Pts, i.val = z ∧
      (k.Z z).1 = (Common.base A).c r (H (C.c i)).val.val.1)
    (v : Coord C.D.dim) (hv : (J.E v).1 = 0) :
    (fderiv ℝ k.Z u.val v).1 = 0 := by
  let M := Common.base A
  let t := (H (C.c u)).val.val.1
  let g := (M.c r) ∘ (M.c t).symm
  have hm : t ∈ (M.c t).source := M.mem t
  have hu : (J.Z u.val).1 = M.c t t := by
    obtain ⟨i,j,h,ei,_,ej⟩ := J.reads.self_of_nhds
    have ii : i = u := Subtype.ext ei
    subst i
    rw [ej,T.base_eq]
  have dg : DifferentiableAt ℂ g (J.Z u.val).1 := by
    rw [hu]
    exact M.change t r _ ((M.c t).map_source hm) (by rw [(M.c t).left_inv hm]; exact hb)
  have he : (fun z => (k.Z z).1) =ᶠ[𝓝 u.val] g ∘ (fun z => (J.Z z).1) := by
    have hn := (source_base_cont hs C u).eventually ((M.c t).open_source.eventually_mem hm)
    filter_upwards [hh,J.reads,lift_eventually C.openD u hn] with z hz hj hk
    obtain ⟨i,ei,eq⟩ := hz
    obtain ⟨j,_,_,ej,_,eq'⟩ := hj
    obtain ⟨l,el,hl⟩ := hk
    have ij : j = i := Subtype.ext (ej.trans ei.symm)
    have il : l = i := Subtype.ext (el.trans ei.symm)
    subst j l
    change (k.Z z).1 = g (J.Z z).1
    rw [eq',T.base_eq,eq]
    exact (congrArg (M.c r) ((M.c t).left_inv hl)).symm
  have hcomp := (dg.hasFDerivAt.restrictScalars ℝ).comp u.val J.diff.hasFDerivAt.fst
  have eq := (hd.differentiableAt (by simp)).hasFDerivAt.fst.unique
    (hcomp.congr_of_eventuallyEq he)
  have hv' := DFunLike.congr_fun eq v
  change (fderiv ℝ k.Z u.val v).1 = fderiv ℂ g (J.Z u.val).1 (fderiv ℝ J.Z u.val v).1 at hv'
  rw [hv',J.velocity]
  change fderiv ℂ g (J.Z u.val).1 (J.E v).1 = 0
  rw [hv]
  exact (fderiv ℂ g (J.Z u.val).1).map_zero

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (ss : SemisimpleGroup G)

include genus ss in
theorem recenter_inverse (hs : SmoothInCharts H plots) (hbase : (H (C.c a)).val.val.1 = r) :
    ∃ P : Coord C.D.dim → (Coord (A.baseDimension r) × Coord B.D.dim →L[ℝ] Coord C.D.dim),
    ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (w : B.D.Pts)
        (J : ProductGerm H T C u B w (H (C.c u)).val.val.1),
      u.val = z ∧ w.val = (k.Z z).2 ∧ ContDiffAt ℝ ∞ k.Z z ∧ ContDiffAt ℝ ∞ P z ∧
      (∀ v, (J.E v).2.val = (fderiv ℝ k.Z z v).2) ∧
      ∀ v : ↥(HolProduct.velocities B s w), J.E.symm (0,v) = P z (0,v.val) := by
  obtain ⟨P,hP⟩ := smooth_left_inverse (k.smooth_near hs hbase) k.injective_derivative
  have hb : (H (C.c a)).val.val.1 ∈ ((Common.base A).c r).source := by
    rw [hbase]; exact (Common.base A).mem r
  have hn := (source_base_cont hs C a).eventually (((Common.base A).c r).open_source.eventually_mem hb)
  refine ⟨P,?_⟩
  filter_upwards [k.recenter genus ss hs hbase,hP,eventually_eventually_nhds.mpr k.reads,
    lift_eventually C.openD a hn] with z hz hp hh hk
  obtain ⟨u,w,J,eu,ew,hd,hv⟩ := hz
  subst z
  obtain ⟨i,ei,hi⟩ := hk
  have ii : i = u := Subtype.ext ei
  subst i
  refine ⟨u,w,J,rfl,ew,hd,hp.1,hv,?_⟩
  intro v
  let x := J.E.symm (0,v)
  have h₀ : J.E x = (0,v) := J.E.apply_symm_apply _
  have hx : (fderiv ℝ k.Z u.val x).1 = 0 := by
    apply k.vertical_fst J hd hi hs _ x (by rw [h₀])
    filter_upwards [hh] with y hy
    obtain ⟨j,_,_,ej,_,eq⟩ := hy
    exact ⟨j,ej,by rw [eq,T.base_eq]⟩
  have ex : fderiv ℝ k.Z u.val x = (0,v.val) :=
    Prod.ext hx (by rw [← hv,h₀])
  exact (hp.2 x).symm.trans (congrArg (P u.val) ex)

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
