import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

noncomputable section

open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/-- Complex Lie group coordinates with holomorphic multiplication and inversion. -/
structure LieCharts (G : Type*) [Group G] [TopologicalSpace G] where
  dim : ℕ
  coord : G → OpenPartialHomeomorph G (Coord dim)
  mem : ∀ g, g ∈ (coord g).source
  compatible : ∀ g h, DifferentiableOn ℂ (fun z => coord h ((coord g).symm z))
    {z | z ∈ (coord g).target ∧ (coord g).symm z ∈ (coord h).source}
  contMul : Continuous (fun z : G × G => z.1 * z.2)
  contInv : Continuous (fun g : G => g⁻¹)
  holMul : ∀ g h, DifferentiableAt ℂ (fun z : Coord dim × Coord dim =>
    coord (g*h) ((coord g).symm z.1 * (coord h).symm z.2)) (coord g g,coord h h)
  holInv : ∀ g, DifferentiableAt ℂ (fun z => coord (g⁻¹) (((coord g).symm z)⁻¹))
    (coord g g)

/-- The connected abelian normal subgroup criterion for semisimplicity. -/
def SemisimpleGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, H.Normal → IsPreconnected (H : Set G) →
    (∀ a b : G, a ∈ H → b ∈ H → a*b = b*a) → ∀ a : G, a ∈ H → a = 1

variable {G : Type*} [Group G] [TopologicalSpace G]

def Cocharacter (L : LieCharts G) (l : ℂ → G) : Prop :=
  l 1 = 1 ∧ (∀ z w : ℂ, z ≠ 0 → w ≠ 0 → l (z*w) = l z * l w) ∧
    ∀ z : ℂ, z ≠ 0 → ContinuousAt l z ∧
      DifferentiableAt ℂ (fun w => L.coord (l z) (l w)) z

def InParabolic (l : ℂ → G) (g : G) : Prop :=
  ∃ a : G, Tendsto (fun z => l z * g * (l z)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 a)

/-- In pointwise frames, a flat connection is its germ of parallel
transport. The cocycle condition makes z ↦ a x z a horizontal local
frame. Changes between horizontal frames are locally constant. The last
condition excludes horizontal reductions to proper parabolics P(l). -/
abbrev Connection (L : LieCharts G) (Y : Type*) [TopologicalSpace Y] :=
  {a : Y → Y → G // (∀ x, a x x = 1) ∧
    (∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, a y z * a x y = a x z) ∧
    ∀ l : ℂ → G, Cocharacter L l → (∃ g : G, ¬ InParabolic l g) →
      ¬ ∃ r : Y → G, ∀ x, ∀ᶠ y in 𝓝 x, InParabolic l ((r y)⁻¹ * a x y * r x)}

/-- A change of the pointwise frames intertwines the connection germs. -/
def Gauge (L : LieCharts G) (Y : Type*) [TopologicalSpace Y]
    (a b : Connection L Y) : Prop :=
  ∃ g : Y → G, ∀ x, ∀ᶠ y in 𝓝 x, g y * a.val x y = b.val x y * g x

abbrev FlatClass (L : LieCharts G) (Y : Type*) [TopologicalSpace Y] :=
  Quot (Gauge L Y)

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

def pullConnection (L : LieCharts G) (e : Y ≃ₜ Z) (a : Connection L Z) :
    Connection L Y := by
  refine ⟨fun x y => a.val (e x) (e y),fun x => a.property.1 (e x),?_,?_⟩
  · intro x
    have hx : ContinuousAt e x := e.continuous.continuousAt
    refine (hx.eventually (a.property.2.1 (e x))).mono ?_
    intro y hy
    have hc : ContinuousAt e y := e.continuous.continuousAt
    exact hc.eventually hy
  · intro l hl hp h
    obtain ⟨r,hr⟩ := h
    refine a.property.2.2 l hl hp ⟨fun z => r (e.symm z),?_⟩
    intro z
    have hc : ContinuousAt e.symm z := e.symm.continuous.continuousAt
    filter_upwards [hc.eventually (hr (e.symm z))] with w hw
    simpa only [e.apply_symm_apply] using hw

def pullClass (L : LieCharts G) (e : Y ≃ₜ Z) : FlatClass L Z → FlatClass L Y :=
  Quot.lift (fun a : Connection L Z => Quot.mk (Gauge L Y) (pullConnection L e a)) (by
    intro a b hab
    apply Quot.sound
    obtain ⟨g,hg⟩ := hab
    refine ⟨fun x => g (e x),?_⟩
    intro x
    have hc : ContinuousAt e x := e.continuous.continuousAt
    exact hc.eventually (hg (e x)))

theorem pullClass_cancel (L : LieCharts G) (e : Y ≃ₜ Z) (d : Z ≃ₜ Y)
    (h : ∀ z, e (d z) = z) (q : FlatClass L Z) :
    pullClass L d (pullClass L e q) = q := by
  refine Quot.inductionOn q ?_
  intro a
  change Quot.mk (Gauge L Z) (pullConnection L d (pullConnection L e a)) =
    Quot.mk (Gauge L Z) a
  apply congrArg (Quot.mk (Gauge L Z))
  apply Subtype.ext
  funext z w
  change a.val (e (d z)) (e (d w)) = a.val z w
  rw [h z,h w]

theorem pullClass_self (L : LieCharts G) (e : Y ≃ₜ Y) (h : ∀ y, e y = y)
    (q : FlatClass L Y) : pullClass L e q = q := by
  refine Quot.inductionOn q ?_
  intro a
  change Quot.mk (Gauge L Y) (pullConnection L e a) = Quot.mk (Gauge L Y) a
  apply congrArg (Quot.mk (Gauge L Y))
  apply Subtype.ext
  funext x y
  change a.val (e x) (e y) = a.val x y
  rw [h x,h y]

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

abbrev Incidence (f : X → S) (P : Parameter) (b : P.Pts → S) :=
  {z : P.Pts × X // f z.2 = b z.1}

def fiberPoint (f : X → S) (P : Parameter) (b : P.Pts → S)
    (y : Incidence f P b) : CurveFiber f (b y.val.1) := ⟨y.val.2,y.property⟩

def place (f : X → S) (P : Parameter) (b : P.Pts → S)
    (t : P.Pts) (x : CurveFiber f (b t)) : Incidence f P b := ⟨(t,x.val),x.property⟩

def along (f : X → S) (P : Parameter) (b c : P.Pts → S)
    (e : ∀ t, CurveFiber f (b t) ≃ₜ CurveFiber f (c t))
    (y : Incidence f P b) : Incidence f P c :=
  place f P c y.val.1 (e y.val.1 (fiberPoint f P b y))

/-- A relative flat bundle in horizontal local frames σ. The first law
expresses horizontality on the curve. On overlaps the change of frames
is locally pulled back from a holomorphic G-valued function on the
parameter domain. This is the relative flat connection atlas. -/
def HorizontalFamily (L : LieCharts G) (f : X → S) (P : Parameter) (b : P.Pts → S)
    (q : ∀ t, FlatClass L (CurveFiber f (b t))) : Prop :=
  ∃ a : ∀ t, Connection L (CurveFiber f (b t)),
    (∀ t, Quot.mk (Gauge L (CurveFiber f (b t))) (a t) = q t) ∧
    ∃ σ : Incidence f P b → Incidence f P b → G,
      (∀ y, ∀ᶠ x in 𝓝 (fiberPoint f P b y),
        σ y (place f P b y.val.1 x) =
          (a y.val.1).val (fiberPoint f P b y) x * σ y y) ∧
      ∀ y : Incidence f P b, ∀ᶠ z in 𝓝 y, ∃ u : Coord P.dim → G,
        (∀ᶠ p in 𝓝 z.val.1.val, ContinuousAt u p ∧
          DifferentiableAt ℂ (fun w => L.coord (u p) (u w)) p) ∧
        ∀ᶠ w in 𝓝 z, σ y w = σ z w * u w.val.1.val

omit [TopologicalSpace S] in
/-- The local analytic Riemann-Hilbert argument. A continuous change of
marking preserves precisely the parameter functions on the overlaps.
Both directions are available when the marking is a homeomorphism. -/
theorem pullFamily (L : LieCharts G) (f : X → S) (P : Parameter) (b c : P.Pts → S)
    (e : ∀ t, CurveFiber f (b t) ≃ₜ CurveFiber f (c t))
    (he : Continuous (along f P b c e))
    (q : ∀ t, FlatClass L (CurveFiber f (c t))) (h : HorizontalFamily L f P c q) :
    HorizontalFamily L f P b (fun t => pullClass L (e t) (q t)) := by
  obtain ⟨a,ha,σ,hs,ht⟩ := h
  let j := along f P b c e
  refine ⟨fun t => pullConnection L (e t) (a t),?_,
    fun y z => σ (j y) (j z),?_,?_⟩
  · intro t
    exact congrArg (pullClass L (e t)) (ha t)
  · intro y
    have hc : ContinuousAt (e y.val.1) (fiberPoint f P b y) :=
      (e y.val.1).continuous.continuousAt
    exact hc.eventually (hs (j y))
  · intro y
    have hc : ContinuousAt j y := he.continuousAt
    refine (hc.eventually (ht (j y))).mono ?_
    intro z hz
    obtain ⟨u,hu,hv⟩ := hz
    have hc' : ContinuousAt j z := he.continuousAt
    exact ⟨u,hu,hc'.eventually hv⟩

abbrev Moduli (L : LieCharts G) (f : X → S) :=
  Σ s : S, FlatClass L (CurveFiber f s)

variable {f : X → S}

/-- Classifying maps of families, with holomorphic base change. -/
def Families (L : LieCharts G) (A : SmoothProjectiveCurves f) : Plots (Moduli L f) :=
  fun P q => BasePlot A P (fun t => (q t).1) ∧
    ∀ (D : Parameter) (k : D.Pts → P.Pts), ParamHol D P k →
      HorizontalFamily L f D (fun t => (q (k t)).1) (fun t => (q (k t)).2)

/-- The analytic coarse quotient of the irreducible flat connections. -/
def AnalyticPlots (L : LieCharts G) (A : SmoothProjectiveCurves f) : Plots (Moduli L f) :=
  fun P q => BasePlot A P (fun t => (q t).1) ∧ Saturated (Families L A) P q

theorem families_stable (L : LieCharts G) (A : SmoothProjectiveCurves f) :
    ParamStable (Families L A) := by
  intro P Q q k hq hk
  refine ⟨BasePlot.precomp hq.1 hk,?_⟩
  intro D j hj
  exact hq.2 D (fun t => k (j t)) (ParamHol.comp hk hj)

theorem analytic_stable (L : LieCharts G) (A : SmoothProjectiveCurves f) :
    ParamStable (AnalyticPlots L A) := by
  intro P Q q k hq hk
  refine ⟨BasePlot.precomp hq.1 hk,?_⟩
  intro D j hj F nF sF dF u hu
  exact hq.2 D (fun t => k (j t)) (ParamHol.comp hk hj) F u hu

theorem family_analytic (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (P : Parameter) (q : P.Pts → Moduli L f) (h : Families L A P q) :
    AnalyticPlots L A P q := by
  refine ⟨h.1,?_⟩
  intro D k hk F nF sF dF u hu
  exact hu D id (ParamHol.ident D) (fun t => q (k t))
    (families_stable L A P D q k h hk)

/-- The local holomorphic functions of the quotient are exactly the
functions holomorphic on classifying families, also with parameters. -/
theorem invariant_iff_families (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (P : Parameter) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (u : P.Pts → Moduli L f → Option F) :
    Invariant (AnalyticPlots L A) P u ↔ Invariant (Families L A) P u := by
  constructor
  · intro h D k hk q hq
    exact h D k hk q (family_analytic L A D q hq)
  · intro h D k hk q hq
    refine hq.2 D id (ParamHol.ident D) F (fun t y => u (k t) y) ?_
    intro E j hj d hd
    exact h E (fun t => k (j t)) (ParamHol.comp hk hj) d hd

/-- The smooth locus of the total relative moduli space. -/
abbrev DeRham (L : LieCharts G) (A : SmoothProjectiveCurves f) :=
  {z : Moduli L f // RegularPoint (AnalyticPlots L A) z}

abbrev deRhamProjection (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (z : DeRham L A) : S := z.val.1

open NzLean.VariationNonabelianHodgeStructure

/-- The domain of an adapted curve coordinate in a projective presentation. -/
def InSlice {s : S} {d n : ℕ} (R : Presentation f s d n)
    (a : Slice (locus f R.e R.j)) (z : X) : Prop :=
  f z ∈ R.e.source ∧
    ∃ v, (R.e (f z),v) ∈ a.U ∧ a.g (R.e (f z),v) = R.j z

/-- Choose adapted coordinates from the complex atlas of the original
family. Their fiber coordinates are the affine projective coordinates
in `Presentation.coordinates`. -/
structure CurveCoordinates (A : SmoothProjectiveCurves f) where
  atPoint : ∀ x : X,
    {a : Slice (locus f (A.localChart (f x)).e (A.localChart (f x)).j) //
      a ∈ (A.localChart (f x)).charts ∧ InSlice (A.localChart (f x)) a x}

/-- The covering condition of the projective presentation supplies all
of the coordinates needed for flat principal bundle families. -/
def curveCoordinates (A : SmoothProjectiveCurves f) : CurveCoordinates A where
  atPoint x := by
    let R := A.localChart (f x)
    have hx : (R.e (f x),R.j x) ∈ locus f R.e R.j := ⟨x,R.mem,rfl,rfl⟩
    have h := R.cover (R.e (f x)) (R.j x) hx
    let a := Classical.choose h
    have ha := Classical.choose_spec h
    refine ⟨a,ha.1,R.mem,?_⟩
    exact ⟨a.k (R.j x),ha.2⟩

def LieNear (L : LieCharts G) {n : ℕ} (u : Coord n → G) (x : Coord n) : Prop :=
  ∀ᶠ p in 𝓝 x, ContinuousAt u p ∧
    DifferentiableAt ℂ (fun w => L.coord (u p) (u w)) p

def LieGerm (L : LieCharts G) (P : Parameter) (v : P.Pts → G) (x : P.Pts) : Prop :=
  ∃ u : Coord P.dim → G, LieNear L u x.val ∧ ∀ᶠ z in 𝓝 x, v z = u z.val

private theorem lie_precomp (L : LieCharts G) {P Q : Parameter}
    (k : Q.Pts → P.Pts) (hk : ParamHol Q P k) (t : Q.Pts)
    (u : Coord P.dim → G) (hu : LieNear L u (k t).val) :
    LieGerm L Q (fun z => u (k z).val) t := by
  obtain ⟨g,hg,eg⟩ := hk.2 t
  have ht : Tendsto g (𝓝 t.val) (𝓝 (k t).val) := by
    have hgt : g t.val = (k t).val := eg.self_of_nhds
    rw [← hgt]
    exact hg.self_of_nhds.continuousAt
  refine ⟨u ∘ g,?_,?_⟩
  · unfold LieNear at hu ⊢
    filter_upwards [hg,ht.eventually hu] with z hz h
    exact ⟨h.1.comp hz.continuousAt,h.2.comp z hz⟩
  · exact eg.mono (fun _ h => congrArg u h.symm)

omit [TopologicalSpace S] in
/-- Base change of a horizontal atlas is obtained by precomposing its
parameter-dependent transition functions. -/
theorem horizontal_precomp (L : LieCharts G) (f : X → S) (P : Parameter)
    (b : P.Pts → S) (q : ∀ t, FlatClass L (CurveFiber f (b t)))
    (h : HorizontalFamily L f P b q) (Q : Parameter) (k : Q.Pts → P.Pts)
    (hk : ParamHol Q P k) :
    HorizontalFamily L f Q (fun t => b (k t)) (fun t => q (k t)) := by
  obtain ⟨a,ha,σ,hs,ht⟩ := h
  let I := Incidence f Q (fun t => b (k t))
  let j : I → Incidence f P b := fun y => ⟨(k y.val.1,y.val.2),y.property⟩
  have hv : Continuous (fun y : I => y.val) := continuous_subtype_val
  have hj : Continuous j :=
    ((hk.1.comp hv.fst).prodMk hv.snd).subtype_mk (fun y => y.property)
  refine ⟨fun t => a (k t),fun t => ha (k t),fun y z => σ (j y) (j z),?_,?_⟩
  · intro y
    exact hs (j y)
  · intro y
    have hjy : ContinuousAt j y := hj.continuousAt
    filter_upwards [hjy.eventually (ht (j y))] with z hz
    obtain ⟨u,hu,eu⟩ := hz
    obtain ⟨v,hv',ev⟩ := lie_precomp L k hk z.val.1 u hu
    refine ⟨v,hv',?_⟩
    have hjz : ContinuousAt j z := hj.continuousAt
    have hp : ContinuousAt (fun y : I => y.val.1) z := hv.fst.continuousAt
    filter_upwards [hjz.eventually eu,hp.eventually ev] with w hw hw'
    change σ (j y) (j w) = σ (j z) (j w) * u (k w.val.1).val at hw
    rw [hw,hw']

/-- Every isomorphism class occurs in a classifying family, including
on a parameter space of dimension zero. -/
theorem families_const (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (P : Parameter) (z : Moduli L f) : Families L A P (fun _ => z) := by
  rcases z with ⟨s,q⟩
  refine Quot.inductionOn q ?_
  intro a
  let b : P.Pts → S := fun _ => s
  let I := Incidence f P b
  let j : I → CurveFiber f s := fun y => ⟨y.val.2,y.property⟩
  have hv : Continuous (fun y : I => y.val) := continuous_subtype_val
  have hj : Continuous j := hv.snd.subtype_mk (fun y => y.property)
  refine ⟨BasePlot.const A P s,fun Q k hk => ?_⟩
  refine horizontal_precomp L f P b (fun _ => Quot.mk (Gauge L (CurveFiber f s)) a) ?_ Q k hk
  refine ⟨fun _ => a,fun _ => rfl,fun y w => a.val (j y) (j w),?_,?_⟩
  · intro y
    filter_upwards with w
    change a.val (j y) w = a.val (j y) w * a.val (j y) (j y)
    rw [a.property.1,mul_one]
  · intro y
    have h : ContinuousAt j y := hj.continuousAt
    filter_upwards [h.eventually (a.property.2.1 (j y))] with z hz
    refine ⟨fun _ => a.val (j y) (j z),?_,?_⟩
    · filter_upwards with p
      exact ⟨continuous_const.continuousAt,by fun_prop⟩
    · have h' : ContinuousAt j z := hj.continuousAt
      exact (h'.eventually hz).mono (fun _ e => e.symm)

/-- The projection is detected by invariant local functions. Its
coordinate functions are defined on the inverse images of the base
charts, so saturation already imposes holomorphy over the base. -/
theorem analyticPlots_saturated (L : LieCharts G) (A : SmoothProjectiveCurves f) :
    AnalyticPlots L A = Saturated (Families L A) := by
  classical
  funext P q
  apply propext
  constructor
  · exact fun h => h.2
  · intro h
    have hb : Continuous (fun t => (q t).1) := by
      refine ⟨?_⟩
      intro V hV
      have ho : PlotOpen (Families L A) {z : Moduli L f | z.1 ∈ V} :=
        fun _ _ hd => hV.preimage hd.1.1
      exact saturated_preimage_open ho h
    refine ⟨⟨hb,?_⟩,h⟩
    intro x s hx
    let e := (A.localChart s).e
    change (q x).1 ∈ e.source at hx
    let u : P.Pts → Moduli L f → Option (Base (A.baseDimension s)) :=
      fun _ z => if z.1 ∈ e.source then some (e z.1) else none
    have hu : Invariant (Families L A) P u := by
      intro Q k _ d hd y v hv
      have hy : (d y).1 ∈ e.source := by
        by_contra hn
        simp only [u,ite_eq_right hn] at hv
        cases hv
      obtain ⟨g,hg,eg⟩ := hd.1.2 y s hy
      refine ⟨g,hg,?_⟩
      have hc : ContinuousAt (fun t => (d t).1) y := hd.1.1.continuousAt
      filter_upwards [hc.eventually (e.open_source.eventually_mem hy),eg] with z hz he
      change (if (d z).1 ∈ e.source then some (e (d z).1) else none) = some (g z.val)
      rw [ite_eq_left hz]
      exact congrArg some he.symm
    have ht := h P id (ParamHol.ident P) (Base (A.baseDimension s)) u hu
    obtain ⟨g,hg,eg⟩ := ht x (e (q x).1) (by simp only [u,id_eq,ite_eq_left hx])
    refine ⟨g,hg,?_⟩
    have hc : ContinuousAt (fun t => (q t).1) x := hb.continuousAt
    filter_upwards [hc.eventually (e.open_source.eventually_mem hx),eg] with z hz he
    change (if (q z).1 ∈ e.source then some (e (q z).1) else none) =
      some (g z.val) at he
    rw [ite_eq_left hz] at he
    exact (Option.some.inj he).symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
