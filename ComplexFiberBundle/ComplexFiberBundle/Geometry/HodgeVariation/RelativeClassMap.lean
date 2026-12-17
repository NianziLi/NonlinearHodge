import ComplexFiberBundle.Geometry.HodgeVariation.DifferentialFlatFamilies

noncomputable section

open Set Filter Metric
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}
  {R : AdaptedSurface f P b} {D E : DifferentialAtlas e R}

/-- A holomorphic, connection-preserving map in local bundle frames.
The ambient holomorphic representative is required to preserve all
horizontal tangent vectors over the given parameter locus. -/
def Gauge (D E : DifferentialAtlas e R) (v : Incidence f P b → G) : Prop :=
  ∀ i, ∃ T : ℂ × Coord P.dim → G, HolomorphicGroupLift e (0,i.val.1.val) T ∧
    (∀ᶠ y in 𝓝 i, v y * D.frame i y =
      E.frame i y * T ((R.chart i y).1,y.val.1.val)) ∧
    ∀ᶠ q in 𝓝 ((0 : ℂ),i.val.1),
      ∀ u : ℂ → G, HolomorphicGroupLift e q.1 u →
        HorizontalAt e (fun z => D.coeff i (z,q.2.val)) u q.1 →
        HorizontalAt e (fun z => E.coeff i (z,q.2.val))
          (fun z => T (z,q.2.val) * u z) q.1

/-- In coordinates translated on the right, the derivative of the
product depends on the right logarithmic derivative of the second
factor, independently of its initial value. -/
private theorem product_deriv (L : ComplexLieChart e)
    {T u : ℂ → G} {α : ℂ → Coord d} {z : ℂ}
    (hT : HolomorphicGroupLift e z T) (hu : HolomorphicGroupLift e z u)
    (du : HorizontalAt e α u z) :
    HasDerivAt (fun s => e (T s * u s * (T z * u z)⁻¹))
      (fderiv ℂ (binaryInRightCharts e (· * ·) (T z) 1) (e 1,e 1)
        (deriv (rightChartRep e (T z) T) z,-α z)) z := by
  let M := binaryInRightCharts e (· * ·) (T z) 1
  let p := fun s => (rightChartRep e (T z) T s,e (u s * (u z)⁻¹))
  have hp : HasDerivAt p (deriv (rightChartRep e (T z) T) z,-α z) z :=
    hT.self_of_nhds.2.hasDerivAt.prodMk du
  have hz : p z = (e 1,e 1) := by simp only [p,rightChartRep,mul_inv_cancel]
  have hM : HasFDerivAt M (fderiv ℂ M (e 1,e 1)) (p z) := by
    rw [hz]
    exact (L.mul (T z) 1).self_of_nhds.2.hasFDerivAt
  apply (hM.comp_hasDerivAt z hp).congr_of_eventuallyEq
  filter_upwards [hT,hu] with s hs hs'
  simp only [Function.comp_apply,M,binaryInRightCharts,p,rightChartRep,e.left_inv hs.1,
    e.left_inv hs'.1,inv_mul_cancel_left,mul_one,mul_inv_rev,mul_assoc]

private theorem test_one (L : ComplexLieChart e) {T u w : ℂ → G}
    {α β : ℂ → Coord d} {z : ℂ} (hT : HolomorphicGroupLift e z T)
    (hw : HolomorphicGroupLift e z w) (dw : HorizontalAt e α w z)
    (dTw : HorizontalAt e β (fun s => T s * w s) z)
    (hu : HolomorphicGroupLift e z u) (du : HorizontalAt e α u z) :
    HorizontalAt e β (fun s => T s * u s) z :=
  (product_deriv L hT hu du).congr_deriv ((product_deriv L hT hw dw).unique dTw)

variable [IsTopologicalGroup G]

omit [TopologicalSpace S] in
/-- In holomorphic horizontal frames the differential gauge condition
is equivalent to a holomorphic change of frame from the base. -/
theorem gauge_iff (L : ComplexLieChart e) (H : Solution D) (K : Solution E)
    (v : Incidence f P b → G) :
    Gauge D E v ↔ ∀ i, ∃ k : Coord P.dim → G,
      LieNear (LieCharts.ofComplex e L) k i.val.1.val ∧
        ∀ᶠ y in 𝓝 i, v y * H.sectionAt i y = K.sectionAt i y * k y.val.1.val := by
  constructor
  · intro hv i
    obtain ⟨T,hT,he,hd⟩ := hv i
    let p₀ := ((0:ℂ),i.val.1.val)
    let g := fun p => T p * H.value i p
    let u := fun p => (K.value i p)⁻¹ * g p
    have hol : HolomorphicGroupLift e p₀ g :=
      HolomorphicGroupLift.binary (op := (· * ·)) L.mul hT (H.solved i).self_of_nhds.1
    have holu : HolomorphicGroupLift e p₀ u :=
      HolomorphicGroupLift.binary (op := fun a b : G => a⁻¹ * b) L.leftDiv
        (K.solved i).self_of_nhds.1 hol
    have hg : ∀ᶠ q in 𝓝 ((0:ℂ),i.val.1),
        HorizontalAt e (fun z => E.coeff i (z,q.2.val))
          (fun z => g (z,q.2.val)) q.1 := by
      filter_upwards [hd,ambientParam.eventually (H.solved i)] with q hq hq'
      exact hq _ (restrict_hol hq'.1) hq'.2
    have hlocal : ∀ᶠ q in 𝓝 ((0:ℂ),i.val.1),
        ∀ᶠ z in 𝓝 q.1, u (z,q.2.val) = u (q.1,q.2.val) := by
      filter_upwards [ambientParam.eventually (eventually_eventually_nhds.mpr (K.solved i)),
        eventually_eventually_nhds.mpr hg,
        ambientParam.eventually (HolomorphicGroupLift.near L.atlas hol)] with q hk hgq hgg
      apply horizontal_relative_constant L (restrict_hol hk.self_of_nhds.1) (restrict_hol hgg)
      · exact (show ContinuousAt (fun z : ℂ => (z,q.2.val)) q.1 by fun_prop).eventually
          (hk.mono (fun _ ht => ht.2))
      · exact (show ContinuousAt (fun z : ℂ => (z,q.2)) q.1 by fun_prop).eventually hgq
    have hre := basic (fun q : ℂ × P.Pts => u (q.1,q.2.val)) i.val.1 hlocal
    refine ⟨fun t => u (0,t),(lieNear_ofComplex_iff L _ _).mpr
      (holu.precomp (fun t => ((0:ℂ),t)) (by fun_prop) rfl),?_⟩
    have hi : Tendsto (R.chart i) (𝓝 i) (𝓝 (0,i.val.1)) := by
      rw [← R.center i]
      exact (R.chart i).continuousAt (R.mem i)
    filter_upwards [he,hi.eventually hre] with y hy hy'
    simp only [R.snd] at hy'
    unfold Solution.sectionAt
    rw [← mul_assoc,hy,← hy']
    simp only [u,g,mul_assoc,mul_inv_cancel_left]
  · intro hv i
    obtain ⟨k,hk,he⟩ := hv i
    let p₀ := ((0:ℂ),i.val.1.val)
    let T := fun p : ℂ × Coord P.dim => K.value i p * k p.2 * (H.value i p)⁻¹
    have holk : HolomorphicGroupLift e p₀ (fun p => k p.2) :=
      ((lieNear_ofComplex_iff L _ _).mp hk).precomp Prod.snd differentiable_snd rfl
    have hinv : HolomorphicGroupLift e p₀ (fun p => (H.value i p)⁻¹) := by
      have h := HolomorphicGroupLift.binary (op := fun a b : G => a⁻¹ * b) L.leftDiv
        (H.solved i).self_of_nhds.1 (HolomorphicGroupLift.const L p₀ 1)
      simpa only [mul_one] using h
    have hT : HolomorphicGroupLift e p₀ T :=
      HolomorphicGroupLift.binary (op := (· * ·)) L.mul
        (HolomorphicGroupLift.binary (op := (· * ·)) L.mul (K.solved i).self_of_nhds.1 holk)
        hinv
    refine ⟨T,hT,?_,?_⟩
    · filter_upwards [he] with y hy
      unfold Solution.sectionAt at hy
      rw [← mul_assoc] at hy
      unfold T
      rw [← mul_assoc,← mul_assoc,← hy,mul_inv_cancel_right]
    · filter_upwards [ambientParam.eventually (H.solved i),ambientParam.eventually (K.solved i),
        ambientParam.eventually (HolomorphicGroupLift.near L.atlas hT)] with q hH hK hT'
      intro u hu du
      apply test_one L (restrict_hol hT') (restrict_hol hH.1) hH.2 _ hu du
      unfold HorizontalAt
      simp only [T,mul_inv_rev,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
      exact hK.2

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialAtlas
end

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}

namespace DifferentialAtlas

variable {R : AdaptedSurface f P b} {D : DifferentialAtlas e R}

/-- Parallel transport obtained from local solutions of the differential
equation. Only its germ at the diagonal will be used. -/
def Solution.transport (H : Solution D) (t : P.Pts) (x y : CurveFiber f (b t)) : G :=
  H.sectionAt (place f P b t x) (place f P b t y) *
    (H.sectionAt (place f P b t x) (place f P b t x))⁻¹

omit [TopologicalSpace S] in
theorem place_continuous (t : P.Pts) : Continuous (place f P b t) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk (fun x => x.property)

omit [TopologicalSpace S] in
theorem Solution.transport_cocycle (L : ComplexLieChart e) (H : Solution D)
    (t : P.Pts) (x : CurveFiber f (b t)) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, H.transport t y z * H.transport t x y = H.transport t x z := by
  let j := place f P b t
  have hj : Continuous j := place_continuous t
  filter_upwards [hj.continuousAt.eventually (H.basic_overlap L (j x))] with y hy
  obtain ⟨a,_,h⟩ := hy
  have h' : ∀ᶠ z in 𝓝 y, H.sectionAt (j x) (j z) = H.sectionAt (j y) (j z) * a t.val :=
    hj.continuousAt.eventually h
  filter_upwards [h'] with z hz
  unfold transport
  rw [h'.self_of_nhds,hz]
  simp only [j,mul_assoc,inv_mul_cancel_left]

omit [TopologicalSpace S] in
/-- The germ does not depend on any of the chosen solutions or
initial frames. -/
theorem Solution.transport_unique (L : ComplexLieChart e) (H K : Solution D)
    (t : P.Pts) (x : CurveFiber f (b t)) :
    ∀ᶠ y in 𝓝 x, H.transport t x y = K.transport t x y := by
  let i := place f P b t x
  have h₀ : ContinuousAt (fun z : ℂ => (z,t.val)) 0 := by fun_prop
  have hH := (h₀.eventually (H.solved i)).mono fun _ hz => hz.2
  have hK := (h₀.eventually (K.solved i)).mono fun _ hz => hz.2
  have h := horizontal_relative_constant L
    (restrict_hol (K.solved i).self_of_nhds.1)
    (restrict_hol (H.solved i).self_of_nhds.1) hK hH
  have hc : Tendsto (fun y => (R.chart i (place f P b t y)).1) (𝓝 x) (𝓝 0) := by
    have ha : Tendsto (R.chart i) (𝓝 i) (𝓝 (0,t)) := by
      rw [show ((0:ℂ),t) = R.chart i i from (R.center i).symm]
      exact (R.chart i).continuousAt (R.mem i)
    exact ha.fst_nhds.comp (place_continuous t).continuousAt
  let a := (K.value i (0,t.val))⁻¹ * H.value i (0,t.val)
  have he : ∀ᶠ y in 𝓝 x, H.sectionAt i (place f P b t y) =
      K.sectionAt i (place f P b t y) * a := by
    filter_upwards [hc.eventually h] with y hy
    unfold sectionAt
    rw [mul_assoc]
    exact congrArg (D.frame i (place f P b t y) * ·) ((inv_mul_eq_iff_eq_mul.mp hy))
  filter_upwards [he] with y hy
  unfold transport
  rw [hy,he.self_of_nhds]
  simp only [i,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

/-- A relative principal connection is irreducible if on each fiber
there is no parallel reduction to a proper parabolic. -/
def Irreducible (L : ComplexLieChart e) (D : DifferentialAtlas e R) : Prop :=
  ∀ H : Solution D, ∀ t : P.Pts, ∀ l : ℂ → G, Cocharacter (LieCharts.ofComplex e L) l →
    (∃ g : G, ¬ InParabolic l g) →
      ¬ ∃ r : CurveFiber f (b t) → G, ∀ x, ∀ᶠ y in 𝓝 x,
        InParabolic l ((r y)⁻¹ * H.transport t x y * r x)

def Solution.fiber (L : ComplexLieChart e) (H : Solution D) (h : D.Irreducible L)
    (t : P.Pts) : Connection (LieCharts.ofComplex e L) (CurveFiber f (b t)) :=
  ⟨H.transport t, fun _ => mul_inv_cancel _, H.transport_cocycle L t, h H t⟩

def classOf (L : ComplexLieChart e) (D : DifferentialAtlas e R) (h : D.Irreducible L)
    (t : P.Pts) : FlatClass (LieCharts.ofComplex e L) (CurveFiber f (b t)) :=
  Quot.mk _ ((Classical.choice (solvable L D)).fiber L h t)

omit [TopologicalSpace S] in
theorem Solution.classOf_eq (L : ComplexLieChart e) (H : Solution D)
    (h : D.Irreducible L) (t : P.Pts) :
    D.classOf L h t = Quot.mk _ (H.fiber L h t) := by
  refine Quot.sound ⟨fun _ => 1,fun x => ?_⟩
  filter_upwards [(Classical.choice (solvable L D)).transport_unique L H t x] with y hy
  rwa [one_mul,mul_one]

omit [TopologicalSpace S] in
theorem horizontal (L : ComplexLieChart e) (D : DifferentialAtlas e R) (h : D.Irreducible L) :
    HorizontalFamily (LieCharts.ofComplex e L) f P b (D.classOf L h) := by
  let H := Classical.choice (solvable L D)
  refine ⟨H.fiber L h,fun _ => rfl,H.sectionAt,?_,H.basic_overlap L⟩
  intro i
  filter_upwards with y
  change H.sectionAt i (place f P b i.val.1 y) =
    H.sectionAt i (place f P b i.val.1 y) * (H.sectionAt i i)⁻¹ * H.sectionAt i i
  rw [mul_assoc,inv_mul_cancel,mul_one]

omit [TopologicalSpace S] in
/-- Conversely each horizontal family defines an ordinary relative
holomorphic principal connection, in frames with zero one-form. -/
theorem of_horizontal (L : ComplexLieChart e) (R : AdaptedSurface f P b)
    (q : ∀ t, FlatClass (LieCharts.ofComplex e L) (CurveFiber f (b t)))
    (hq : HorizontalFamily (LieCharts.ofComplex e L) f P b q) :
    ∃ D : DifferentialAtlas e R, ∃ h : D.Irreducible L, D.classOf L h = q := by
  obtain ⟨a,ha,σ,hs,ht⟩ := hq
  have hD : ∃ D : DifferentialAtlas e R, D.frame = σ ∧ D.coeff = fun _ _ => 0 := by
    refine ⟨⟨σ,fun _ _ => 0,fun _ => Eventually.of_forall (fun _ => differentiableAt_const _),
      ?_⟩,rfl,rfl⟩
    intro i
    filter_upwards [ht i,(R.chart i).open_source.eventually_mem (R.mem i)] with j hj hi
    obtain ⟨u,hu,hw⟩ := hj
    have ho : HolomorphicGroupLift e j.val.1.val u := (lieNear_ofComplex_iff L _ _).mp hu
    refine ⟨fun p => u p.2,ho.precomp Prod.snd (by fun_prop) rfl,?_,?_⟩
    · have hc : ((0:ℂ),j.val.1) ∈ (R.chart j).target := by
        rw [← R.center j]
        exact (R.chart j).map_source (R.mem j)
      have hj' : Tendsto (R.chart j).symm (𝓝 (0,j.val.1)) (𝓝 j) := by
        have h := (R.chart j).symm.continuousAt hc
        rwa [ContinuousAt,← R.center j,(R.chart j).left_inv (R.mem j),R.center j] at h
      filter_upwards [hj'.eventually hw,(R.chart j).open_target.eventually_mem hc] with p hp hh
      rw [hp,R.symm_snd j hh]
    · obtain ⟨φ,hφ,hφ',_⟩ := restricted_change hi
      filter_upwards [ambientParam.eventually hφ,eventually_eventually_nhds.mpr hφ']
        with p hp hp'
      let ψ := fun z : ℂ => (R.chart i ((R.chart j).symm (z,p.2))).1
      have hψ : DifferentiableAt ℂ ψ p.1 := by
        apply (hp.comp p.1 (show DifferentiableAt ℂ (fun z : ℂ => (z,p.2.val)) p.1
          by fun_prop)).congr_of_eventuallyEq
        exact (show ContinuousAt (fun z : ℂ => (z,p.2)) p.1 by fun_prop).eventually hp'
      intro _ g hg hd
      exact constant_change_horizontal L (u p.2.val) hg hψ hd
  obtain ⟨D,hσ,hα⟩ := hD
  let H : Solution D := ⟨fun _ _ => 1,fun i => by
    rw [hα]
    exact Eventually.of_forall fun p => ⟨HolomorphicGroupLift.const L p 1,
      constant_horizontal e 1 _⟩⟩
  have htrans (t : P.Pts) (x : CurveFiber f (b t)) :
      ∀ᶠ y in 𝓝 x, H.transport t x y = (a t).val x y := by
    have he : ∀ᶠ y in 𝓝 x, σ (place f P b t x) (place f P b t y) =
        (a t).val x y * σ (place f P b t x) (place f P b t x) := hs (place f P b t x)
    filter_upwards [he] with y hy
    simp only [Solution.transport,Solution.sectionAt,H,hσ,mul_one,hy,mul_inv_cancel_right]
  have hirr : D.Irreducible L := by
    intro K t l hl hprop hr
    obtain ⟨r,hr⟩ := hr
    refine (a t).property.2.2 l hl hprop ⟨r,fun x => ?_⟩
    filter_upwards [K.transport_unique L H t x,htrans t x,hr x] with y hy he hh
    rwa [hy,he] at hh
  refine ⟨D,hirr,?_⟩
  funext t
  rw [H.classOf_eq L hirr,← ha]
  refine Quot.sound ⟨fun _ => 1,fun x => ?_⟩
  filter_upwards [htrans t x] with y hy
  rwa [one_mul,mul_one]

end DifferentialAtlas

variable {A : SmoothProjectiveCurves f}

/-- The family locus used for the analytic geometric quotient. A test
map is classified by a holomorphic principal bundle with a relative
connection one-form over the actual base change. No parameter-dependent
parallel transport or horizontal trivialization is input. -/
def DifferentialFamilies (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Plots (Moduli (LieCharts.ofComplex e L) f) :=
  fun P q => ∃ hb : BasePlot A P (fun t => (q t).1),
    ∃ D : DifferentialAtlas e (surface C hb), ∃ h : D.Irreducible L,
      D.classOf L h = fun t => (q t).2

/-- Relative Riemann-Hilbert on classifying maps for arbitrary reduced
analytic test spaces, including singular ones. -/
theorem differentialFamilies_eq (L : ComplexLieChart e) (C : CurveCoordinates A) :
    DifferentialFamilies L C = Families (LieCharts.ofComplex e L) A := by
  funext P q
  apply propext
  constructor
  · rintro ⟨hb,D,h,he⟩
    refine ⟨hb,fun Q k hk => ?_⟩
    have hh := D.horizontal L h
    rw [he] at hh
    exact horizontal_precomp _ f P (fun t => (q t).1) (fun t => (q t).2) hh Q k hk
  · intro h
    exact ⟨h.1,DifferentialAtlas.of_horizontal L (surface C h.1) _
      (h.2 P id (ParamHol.ident P))⟩

theorem differentialSaturated_eq (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Saturated (DifferentialFamilies L C) = AnalyticPlots (LieCharts.ofComplex e L) A := by
  rw [differentialFamilies_eq,analyticPlots_saturated]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}

namespace DifferentialAtlas

variable {A : SmoothProjectiveCurves f} {C : CurveCoordinates A}
  {hb : BasePlot A P b}

abbrev pointParam := Parameter.affine 0

def origin : pointParam.Pts := ⟨0,mem_univ _⟩

abbrev pointIncidence (f : X → S) (s : S) := Incidence f pointParam (fun _ => s)

abbrev pointSurface (C : CurveCoordinates A) (s : S) :=
  surface C (BasePlot.const A pointParam s)

/-- The actual inclusion of the fiber in the base change. -/
def insertFiber (t : P.Pts) (x : pointIncidence f (b t)) : Incidence f P b :=
  ⟨(t,x.val.2),x.property⟩

omit [TopologicalSpace S] in
theorem insertFiber_continuous (t : P.Pts) :
    Continuous (insertFiber (f := f) (b := b) t) :=
  (continuous_const.prodMk (continuous_subtype_val.snd)).subtype_mk (fun x => x.property)

theorem slice_symm (C : CurveCoordinates A) (hb : BasePlot A P b) (t : P.Pts)
    (j : pointIncidence f (b t)) :
    ∀ᶠ q in 𝓝 ((0 : ℂ),j.val.1),
      insertFiber (b := b) t (((pointSurface C (b t)).chart j).symm q) =
        ((surface C hb).chart (insertFiber t j)).symm (q.1,t) := by
  let B := pointSurface C (b t)
  let U := surface C hb
  let l := insertFiber (f := f) (b := b) t
  have ht : ((0 : ℂ),j.val.1) ∈ (B.chart j).target := by
    rw [← B.center j]
    exact (B.chart j).map_source (B.mem j)
  have hc : Tendsto (B.chart j).symm (𝓝 (0,j.val.1)) (𝓝 j) := by
    have h := (B.chart j).symm.continuousAt ht
    rwa [ContinuousAt,← B.center j,(B.chart j).left_inv (B.mem j),B.center j] at h
  have hl : ContinuousAt l j := (insertFiber_continuous t).continuousAt
  filter_upwards [hc.eventually (hl.eventually
    ((U.chart (l j)).open_source.eventually_mem (U.mem (l j)))),
    (B.chart j).open_target.eventually_mem ht] with q hq ht'
  have eq : U.chart (l j) (l ((B.chart j).symm q)) = (q.1,t) :=
    by
      have he := congrArg Prod.fst ((B.chart j).right_inv ht')
      exact Prod.ext he rfl
  change l _ = (U.chart (l j)).symm _
  rw [← eq,(U.chart (l j)).left_inv hq]

def restrict (D : DifferentialAtlas e (surface C hb)) (t : P.Pts) :
    DifferentialAtlas e (pointSurface C (b t)) := by
  let l := insertFiber (f := f) (b := b) t
  let ι := fun p : ℂ × Coord pointParam.dim => (p.1,t.val)
  let κ := fun q : ℂ × pointParam.Pts => (q.1,t)
  have hι : Differentiable ℂ ι := by unfold ι; fun_prop
  have hκ : Continuous κ := by unfold κ; fun_prop
  refine ⟨fun i y => D.frame (l i) (l y),fun i p => D.coeff (l i) (ι p),?_,?_⟩
  · intro i
    filter_upwards [hι.continuous.continuousAt.eventually (D.regular (l i))] with p hp
    exact hp.comp p (hι p)
  · intro i
    have hl : ContinuousAt l i := (insertFiber_continuous t).continuousAt
    filter_upwards [hl.eventually (D.change (l i))] with j hj
    obtain ⟨T,hT,hg,hd⟩ := hj
    have hk : ContinuousAt κ ((0:ℂ),j.val.1) := hκ.continuousAt
    refine ⟨fun p => T (ι p),hT.precomp ι hι rfl,?_,?_⟩
    · filter_upwards [hk.eventually hg,slice_symm C hb t j] with q hq he
      unfold l
      rw [he]
      exact hq
    · filter_upwards [hk.eventually hd,eventually_eventually_nhds.mpr (slice_symm C hb t j)] with q hq he
      have hf : ((pointSurface C (b t)).chart i
          (((pointSurface C (b t)).chart j).symm q)).1 =
          ((surface C hb).chart (l i) (((surface C hb).chart (l j)).symm (q.1,t))).1 := by
        rw [← he.self_of_nhds]
        rfl
      intro φ u hu hx
      change φ q.1 = _ at hf
      rw [hf] at hu hx
      apply congr_horizontal (hq u hu hx)
      have hh : ContinuousAt (fun z : ℂ => (z,q.2)) q.1 := by fun_prop
      filter_upwards [hh.eventually he] with z hz
      dsimp only [κ]
      rw [← hz]
      rfl

def Solution.restrict {D : DifferentialAtlas e (surface C hb)} (H : Solution D)
    (t : P.Pts) : Solution (D.restrict t) := by
  let ι := fun p : ℂ × Coord pointParam.dim => (p.1,t.val)
  have hι : Differentiable ℂ ι := by unfold ι; fun_prop
  refine ⟨fun i p => H.value (insertFiber t i) (ι p),fun i => ?_⟩
  have hc : ContinuousAt ι (0,i.val.1.val) := hι.continuous.continuousAt
  filter_upwards [hc.eventually (H.solved (insertFiber t i))] with p hp
  exact ⟨hp.1.precomp ι hι rfl,hp.2⟩

theorem irreducible_restrict (L : ComplexLieChart e)
    {D : DifferentialAtlas e (surface C hb)} (h : D.Irreducible L) (t : P.Pts) :
    (D.restrict t).Irreducible L := by
  let H := Classical.choice (solvable L D)
  intro K c a ha hn hr
  obtain ⟨u,hu⟩ := hr
  refine h H t a ha hn ⟨u,fun x => ?_⟩
  filter_upwards [hu x,K.transport_unique L (H.restrict t) c x] with y hy he
  rw [he] at hy
  exact hy

theorem classOf_restrict (L : ComplexLieChart e)
    {D : DifferentialAtlas e (surface C hb)} (h : D.Irreducible L) (t : P.Pts) :
    (D.restrict t).classOf L (irreducible_restrict L h t) origin = D.classOf L h t := by
  let H := Classical.choice (solvable L D)
  rw [(H.restrict t).classOf_eq L (irreducible_restrict L h t)]
  rfl

end DifferentialAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
