import ComplexFiberBundle.Geometry.HodgeVariation.HodgeComparisonReadout

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison.Universal

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


/-- Local holomorphic sections through the points of the given
holomorphic fibration, tested on the original classifying families.
No derivative, tangent dimension or normal form is prescribed. -/
def HolomorphicSections (A : SmoothProjectiveCurves f) (plots : Plots D) (p : D → S) : Prop :=
  ∀ z : D, ∃ (U : Set S) (_ : IsOpen U) (hz : p z ∈ U) (σ : U → D),
    σ ⟨p z,hz⟩ = z ∧ (∀ t, p (σ t) = t.val) ∧
    ∀ (P : Parameter) (a : P.Pts → U), BasePlot A P (fun t => (a t).val) →
      Saturated plots P (fun t => σ (a t))

private def openParam {n : ℕ} (W : Set (Coord n)) (h : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,h,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

private theorem base_parameter (A : SmoothProjectiveCurves f)
    {s : S} {U : Set S} (hU : IsOpen U) (hs : s ∈ U) :
    ∃ (W : Set (Coord (A.baseDimension s))) (hW : IsOpen W) (h₀ : 0 ∈ W)
      (b : W → U), BasePlot A (openParam W hW) (fun t => (b t).val) ∧
      b ⟨0,h₀⟩ = ⟨s,hs⟩ ∧ ∀ t, (Common.base A).c s (b t).val = t.val := by
  let R := Common.base A
  let a := R.c s
  have ha : s ∈ a.source := R.mem s
  have h₀ : a s = 0 := by
    change Common.lin _ ((A.localChart s).e s) = 0
    rw [(A.localChart s).center,map_zero]
  let W := a.target ∩ a.symm ⁻¹' U
  have hW : IsOpen W := a.symm.isOpen_inter_preimage hU
  have hm : (0 : Coord (R.dim s)) ∈ W := by
    rw [← h₀]
    exact ⟨a.map_source ha,by rw [Set.mem_preimage,a.left_inv ha];exact hs⟩
  let b := fun t : W => (⟨a.symm t.val,t.property.2⟩ : U)
  refine ⟨W,hW,hm,b,?_,?_,fun t => a.right_inv t.property.1⟩
  · rw [← Common.plots_eq]
    refine ⟨a.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun t => t.property.1),?_⟩
    intro t i hi
    have ho := a.symm.isOpen_inter_preimage (R.c i).open_source
    refine ⟨(R.c i) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [ho.eventually_mem (show t.val ∈ a.target ∩ a.symm ⁻¹' (R.c i).source from
      ⟨t.property.1,hi⟩)] with z hz
    exact R.change s i z hz.1 hz.2
  · apply Subtype.ext
    change a.symm 0 = s
    rw [← h₀,a.left_inv ha]

private theorem coord_lift {P : Parameter} (hP : IsOpen P.region)
    (x : P.Pts) {q : P.Pts → Prop} (hq : ∀ᶠ t in 𝓝 x, q t) :
    ∀ᶠ z in 𝓝 x.val, ∃ t : P.Pts, t.val = z ∧ q t := by
  have hh := hP.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hq
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

/-- Read a genuine local holomorphic section in an arbitrary
Dolbeault quotient chart. -/
theorem coordinate_section (A : SmoothProjectiveCurves f)
    (p : D → S) (h : HolomorphicSections A plots p)
    (hd : ParamStable plots) (C : GeometricChart plots) (x : C.D.Pts) :
    LocalSection p C x A (p (C.c x)) := by
  obtain ⟨U,hU,h₀,σ,hx,hp,hσ⟩ := h (C.c x)
  obtain ⟨W,hW,hm,b,hb,he,hcoord⟩ := base_parameter A hU h₀
  let P := openParam W hW
  let t : P.Pts := ⟨0,hm⟩
  let q := fun t : P.Pts => σ (b t)
  have hq : Saturated plots P q := hσ P b hb
  have ht : q t = C.c x := (congrArg σ he).trans hx
  have ho := saturated_preimage_open C.open_range hq
  let V := q ⁻¹' range C.c
  let R := paramPart P V ho
  let u : R.Pts := ⟨t.val,t,⟨x,ht.symm⟩,rfl⟩
  have hR : IsOpen R.region := hW.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  obtain ⟨a,ha,ea⟩ := C.inverse_on_plot hd hq
  obtain ⟨g,hg,eg⟩ := ha.2 u
  have ha₀ : a u = x := C.inj ((ea u).trans ht)
  refine ⟨g,eg.self_of_nhds.trans (congrArg Subtype.val ha₀),
    hg.self_of_nhds.restrictScalars ℝ,?_⟩
  filter_upwards [coord_lift hR u eg] with z hz
  obtain ⟨v,rfl,hv⟩ := hz
  refine ⟨a v,hv.symm,?_⟩
  rw [ea,show p (q (pin P V ho v)) = _ from hp (b (pin P V ho v))]
  exact hcoord (pin P V ho v)


section
variable (p : D → S) (C : GeometricChart plots) (x : C.D.Pts) (s : S)

/-- Coordinate domain of the actual fixed Dolbeault fiber. -/
def branchSlice : Set (Coord C.D.dim) :=
  {z | ∃ t : C.D.Pts, t.val = z ∧ p (C.c t) = s}

end

section
variable (p : D → S) (plots : Plots D) (s : S)
    (h : {z : D // p z = s} ≃ FiberSpace L (curveCoordinates A) s)

/-- The differential content of the known fixed-curve comparison,
formulated on the two fixed fibers in their quotient coordinates.
Only functions on the indicated slices are tested. The correspondence
is given at a single base point. -/
def FixedRegular : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts) (hx : p (C.c x) = s),
    (h ⟨C.c x,hx⟩).val = chartPoint B y →
    ∃ (F : Coord C.D.dim → Coord B.D.dim) (G : Coord B.D.dim → Coord C.D.dim),
      DifferentiableWithinAt ℝ F (branchSlice p C s) x.val ∧
      DifferentiableWithinAt ℝ G (slice B s) y.val ∧
      (∀ᶠ z in 𝓝 x, ∀ hz : p (C.c z) = s,
        ∃ v : B.D.Pts, v.val = F z.val ∧ (h ⟨C.c z,hz⟩).val = chartPoint B v) ∧
      (∀ᶠ w in 𝓝 y, ∀ hw : (B.c w).1 = s,
        ∃ u : C.D.Pts, u.val = G w.val ∧ (h.symm ⟨chartPoint B w,hw⟩).val = C.c u)

end

private theorem extend_at {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : U} {s : Set U} {f : U → V}
    (hf : DifferentiableWithinAt ℝ f s x) :
    ∃ g : U → V, DifferentiableAt ℝ g x ∧ EqOn g f s := by
  classical
  let d := fderivWithin ℝ f s x
  let a := fun z => d z + (f x - d x)
  let g := s.piecewise f a
  have hg : EqOn g f s := fun z hz => by simp [g,hz]
  have ha : a x = f x := by simp [a]
  have hx : g x = f x := by
    by_cases hm : x ∈ s
    · exact hg hm
    · simp [g,hm,ha]
  have hs : HasFDerivWithinAt g d s x := hf.hasFDerivWithinAt.congr hg hx
  have ht : HasFDerivWithinAt g d sᶜ x := by
    have h : HasFDerivAt a d x := d.hasFDerivAt.add_const _
    apply h.hasFDerivWithinAt.congr _ (hx.trans ha.symm)
    intro z hz
    simp [g,show z ∉ s from hz]
  have h := hs.union ht
  rw [union_compl_self,hasFDerivWithinAt_univ] at h
  exact ⟨g,h.differentiableAt,hg⟩

private theorem lift_eventually {P : Parameter} (hp : IsOpen P.region) (x : P.Pts)
    {p : P.Pts → Prop} (h : ∀ᶠ t in 𝓝 x, p t) :
    ∀ᶠ v in 𝓝 x.val, ∃ t : P.Pts, t.val = v ∧ p t := by
  have hh := hp.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

variable (H : D → SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts)
    {F : Coord C.D.dim → Coord B.D.dim} {r : Coord B.D.dim → Coord C.D.dim}
    {s : S}

private theorem fiber_equations (hy : (B.c y).1 = s)
    (hc : F x.val = y.val) (hf : ContinuousAt F x.val) (hr : ContinuousAt r y.val)
    (he : Presents H C B x F) (hj : Function.Injective H)
    (hi : ∀ᶠ b in 𝓝 y, (B.c b).1 = s → ∃ a : C.D.Pts,
      a.val = r b.val ∧ H (C.c a) = chartPoint B b) :
    (∀ᶠ z in 𝓝 x.val, (projectionIn B s ∘ F) z = 0 → r (F z) = z) ∧
    ∀ᶠ z in 𝓝 y.val, projectionIn B s z = 0 → F (r z) = z := by
  have ht : Tendsto F (𝓝 x.val) (𝓝 y.val) := hc ▸ hf.tendsto
  have ei := lift_eventually B.openD y ((projection_regular B y hy).2.2.and hi)
  have er : r y.val = x.val := by
    obtain ⟨a,b,ha,hb,h⟩ := he.self_of_nhds
    have ea : a = x := Subtype.ext ha
    have eb : b = y := Subtype.ext (hb.trans hc)
    subst a b
    obtain ⟨a',ha',h'⟩ := hi.self_of_nhds hy
    rw [← ha',C.inj (hj (h'.trans h.symm))]
  have tr : Tendsto r (𝓝 y.val) (𝓝 x.val) := er ▸ hr.tendsto
  constructor
  · filter_upwards [he,ht.eventually ei] with z hz ht'
    rintro h0
    obtain ⟨a,b,ha,hb,h⟩ := hz
    obtain ⟨b',hb',hb0,hb1⟩ := ht'
    have eb : b' = b := Subtype.ext (hb'.trans hb.symm)
    subst b'
    obtain ⟨a',ha',h'⟩ := hb1 (hb0.mpr (by rw [hb]; exact h0))
    rw [hb,C.inj (hj (h'.trans h.symm))] at ha'
    exact ha'.symm.trans ha
  · filter_upwards [ei,tr.eventually he] with z hz he'
    intro h0
    obtain ⟨b,hb,hb0,hb1⟩ := hz
    obtain ⟨a,ha,h⟩ := hb1 (hb0.mpr (by rw [hb]; exact h0))
    obtain ⟨a',b',ha',hb',h'⟩ := he'
    have ea : a' = a := Subtype.ext (ha'.trans (by rw [ha,hb]))
    rw [ea,h] at h'
    have eb : b = b' := B.inj (congrArg Subtype.val h')
    exact hb'.symm.trans ((congrArg Subtype.val eb).symm.trans hb)


private theorem projection_dol (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hsec : LocalSection p C x A s) (hf : ContDiffAt ℝ 1 ((projectionIn B s) ∘ F) x.val)
    (he : Presents H C B x F) :
    ∃ j : Coord (A.baseDimension s) →L[ℝ] Coord C.D.dim,
      ∀ u, fderiv ℝ (projectionIn B s ∘ F) x.val (j u) = u := by
  obtain ⟨k,hk,hdk,eh⟩ := hsec
  have ht : Tendsto k (𝓝 0) (𝓝 x.val) := hk ▸ hdk.continuousAt.tendsto
  have hh : id =ᶠ[𝓝 (0:Coord (A.baseDimension s))] (projectionIn B s ∘ F) ∘ k := by
    filter_upwards [eh,ht.eventually he] with z hz hz'
    obtain ⟨a,ha,h⟩ := hz
    obtain ⟨a',b,ha',hb,h'⟩ := hz'
    have ea : a' = a := Subtype.ext (ha'.trans ha.symm)
    have eq : (B.c b).1 = p (C.c a) := by
      rw [← ea,← ho,h']
      rfl
    rw [Function.comp_apply,Function.comp_apply,← hb,projectionIn_apply,eq]
    exact h.symm
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [← hk] at hd
  have hc := hd.comp 0 hdk.hasFDerivAt
  rw [hk] at hc
  have ee := (hc.congr_of_eventuallyEq hh).unique (hasFDerivAt_id _)
  exact ⟨fderiv ℝ k 0,fun u => DFunLike.congr_fun ee u⟩

variable [T2Space G] [ConnectedSpace G]

/-- In an open comparison chart, extend only the inverse of the
fixed-curve map off its slice. Use the genuine submersion section and
the intrinsic de Rham velocities to construct a right inverse to the
total differential, and the fixed-fiber inverse for injectivity. -/
theorem branch_derivative (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hj : Function.Injective H) (h : {z : D // p z = s} ≃ FiberSpace L (curveCoordinates A) s)
    (eh : ∀ z : {z : D // p z = s}, H z.val = (h z).val)
    (hfixed : FixedRegular p plots s h) (hx : p (C.c x) = s)
    (hsec : LocalSection p C x A s) (hxy : H (C.c x) = chartPoint B y)
    (hc : F x.val = y.val) (hf : ContDiffAt ℝ ∞ F x.val)
    (he : Presents H C B x F) : Function.Bijective (fderiv ℝ F x.val) := by
  have hy : (B.c y).1 = s := by rw [← hx,← ho,hxy];rfl
  obtain ⟨_,g,_,hg,_,hg'⟩ := hfixed C B x y hx ((eh ⟨C.c x,hx⟩).symm.trans hxy)
  obtain ⟨r,hr,eq⟩ := extend_at hg
  have hi : ∀ᶠ b in 𝓝 y, (B.c b).1 = s → ∃ a : C.D.Pts,
      a.val = r b.val ∧ H (C.c a) = chartPoint B b := by
    filter_upwards [hg'] with b hb
    intro hbs
    obtain ⟨u,hu,hcu⟩ := hb hbs
    rw [eq (show b.val ∈ slice B s from ⟨b,rfl,hbs⟩)]
    refine ⟨u,hu,?_⟩
    rw [← hcu,eh,Equiv.apply_symm_apply]
  obtain ⟨h0,hd,hez⟩ := projection_regular B y hy
  let q := projectionIn B s
  have hq : ContDiffAt ℝ 1 q y.val := by
    obtain ⟨U,hU,hoU,hyU⟩ := _root_.mem_nhds_iff.mp hd
    have h := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex hoU
      (show DifferentiableOn ℂ q U from fun z hz => (hU hz).differentiableWithinAt)
    exact ((h.contDiffAt (hoU.mem_nhds hyU)).restrict_scalars ℝ).of_le (by simp)
  have hq' : ContDiffAt ℝ 1 q (F x.val) := hc.symm ▸ hq
  have hp : ContDiffAt ℝ 1 (q ∘ F) x.val := hq'.comp _ (hf.of_le (by simp))
  obtain ⟨j,hj'⟩ := projection_dol H C B x p ho hsec hp he
  obtain ⟨hL,hR⟩ := fiber_equations H C B x y hy hc hf.continuousAt hr.continuousAt he hj hi
  have hpx : (q ∘ F) x.val = 0 := by rw [Function.comp_apply,hc]; exact h0
  refine full_derivative (hf.differentiableAt (by simp)) (hc.symm ▸ hr)
      hp hpx j hj' (hq'.differentiableAt one_ne_zero) EventuallyEq.rfl hL (hc.symm ▸ hR) ?_
  rw [hc]
  intro w hw
  have hw' : w ∈ verticalTangent B s y := by
    rw [(hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ).fderiv] at hw
    exact hw
  obtain ⟨γ,hγ,dγ,hπ⟩ := (fiberVelocity_iff genus hsemi B y hy w).mpr hw'
  have ht : Tendsto γ (𝓝 0) (𝓝 y) := hγ ▸
    (show ContinuousAt γ 0 from tendsto_subtype_rng.mpr dγ.continuousAt).tendsto
  refine ⟨fun t => (γ t).val,congrArg Subtype.val hγ,dγ,?_⟩
  filter_upwards [ht.eventually hez,hπ] with t h h'
  exact h.mp h'


end Comparison.Universal
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
