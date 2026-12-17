import ComplexFiberBundle.Geometry.AssociatedBundles.QuotientPrincipalCharts

noncomputable section
open Set Filter
open scoped Manifold Topology
namespace NzLean.HolomorphicConnections
namespace ReductionCharts

section AssociatedBundle

variable {S ι G P : Type*} [TopologicalSpace S] {U : Domains S ι}
  [Group G] [TopologicalSpace G] [TopologicalSpace P] (D : Principal U G P)

/-- The diagonal orbit relation expresses [pg,y] = [p,g • y]. -/
def diagonal (Y : Type*) [MulAction G Y] : Setoid (P × Y) where
  r u v := ∃ g : G, D.right u.1 g = v.1 ∧ g • v.2 = u.2
  iseqv := {
    refl := fun u => ⟨1,D.right_one u.1,one_smul G u.2⟩
    symm := by
      rintro u v ⟨g,hg,hy⟩
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hg,D.right_mul,mul_inv_cancel,D.right_one]
      · rw [← hy,← mul_smul,inv_mul_cancel,one_smul]
    trans := by
      rintro u v w ⟨g,hg,hy⟩ ⟨k,hk,hz⟩
      refine ⟨g * k,?_,?_⟩
      · rw [← D.right_mul,hg,hk]
      · rw [mul_smul,hz,hy]
  }

abbrev Associated (Y : Type*) [MulAction G Y] := Quotient (diagonal D Y)

variable {Y : Type*} [MulAction G Y]

def assocClass (p : P) (y : Y) : Associated D Y :=
  Quotient.mk (diagonal D Y) (p,y)

theorem assoc_eq (p r : P) (y w : Y) :
    assocClass D p y = assocClass D r w ↔
      ∃ g : G, D.right p g = r ∧ g • w = y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem assoc_move (p : P) (g : G) (y : Y) :
    assocClass D (D.right p g) y = assocClass D p (g • y) :=
  ((assoc_eq D p (D.right p g) (g • y) y).mpr ⟨g,rfl,rfl⟩).symm

theorem pair_rep (z : Associated D Y) : ∃ p y, assocClass D p y = z :=
  ⟨(Quotient.out z).1,(Quotient.out z).2,Quotient.out_eq z⟩

def assocProj : Associated D Y → S :=
  Quotient.lift (fun z : P × Y => D.proj z.1) (by
    intro u v h
    change ∃ g : G, D.right u.1 g = v.1 ∧ g • v.2 = u.2 at h
    obtain ⟨g,hg,_⟩ := h
    exact (D.over_right u.1 g).symm.trans (congrArg D.proj hg))

def assocFiber (i : ι) (z : Associated D Y) : Y :=
  D.fiber i (Quotient.out z).1 • (Quotient.out z).2

theorem assocFiber_mk (i : ι) (p : P) (y : Y) (hp : D.proj p ∈ U.dom i) :
    assocFiber D i (assocClass D p y) = D.fiber i p • y := by
  let z := assocClass D p y
  let w := Quotient.out z
  have e : assocClass D p y = assocClass D w.1 w.2 := (Quotient.out_eq z).symm
  obtain ⟨g,hg,hy⟩ := (assoc_eq D p w.1 y w.2).mp e
  change D.fiber i w.1 • w.2 = D.fiber i p • y
  rw [← hg,D.fiber_right i p hp,mul_smul,hy]

variable [TopologicalSpace Y]

def associated (ha : Continuous (fun z : G × Y => z.1 • z.2)) :
    ProductAtlas U Y (Associated D Y) where
  proj := assocProj D
  fiber := assocFiber D
  frame := fun i s y => assocClass D (D.frame i s 1) y
  cont_proj := by
    have c : Continuous (fun z : P × Y => D.proj z.1) :=
      D.cont_proj.comp continuous_fst
    exact liftContinuous (r := diagonal D Y) (v := assocProj (Y := Y) D) c
  proj_frame := fun i s hi _ => D.proj_frame i s hi 1
  fiber_frame := by
    intro i s hi y
    have hp : D.proj (D.frame i s 1) ∈ U.dom i := by
      rw [D.proj_frame i s hi]
      exact hi
    rw [assocFiber_mk D i (D.frame i s 1) y hp,D.fiber_frame i s hi,one_smul]
  frame_fiber := by
    intro i z hz
    obtain ⟨p,y,rfl⟩ := pair_rep D z
    change D.proj p ∈ U.dom i at hz
    change assocClass D (D.frame i (D.proj p) 1) (assocFiber D i (assocClass D p y)) =
      assocClass D p y
    rw [assocFiber_mk D i p y hz,← assoc_move,D.equivariant i (D.proj p) hz,
      one_mul,D.frame_fiber i p hz]
  cont_fiber := by
    intro i z hz
    refine descendAt (f := Quotient.mk (diagonal D Y))
      (O := assocProj (Y := Y) D ⁻¹' U.dom i)
      (u := fun x : P × Y => D.fiber i x.1 • x.2)
      (v := assocFiber (Y := Y) D i) (fun _ h => h) ?_ ?_ ?_ z hz
    · have cp : Continuous (fun x : P × Y => D.proj x.1) :=
        D.cont_proj.comp continuous_fst
      exact (U.opens i).preimage cp
    · intro x hx
      change D.proj x.1 ∈ U.dom i at hx
      have c₁ : ContinuousAt (Prod.fst : P × Y → P) x := continuous_fst.continuousAt
      have c : ContinuousAt (fun w : P × Y => D.fiber i w.1) x :=
        Filter.Tendsto.comp (D.cont_fiber i x.1 hx) c₁
      exact (ha.tendsto (D.fiber i x.1,x.2)).comp (c.prodMk continuous_snd.continuousAt)
    · rintro ⟨p,y⟩ hp
      exact assocFiber_mk D i p y hp
  cont_frame := by
    intro i s hi y
    have c : Continuous (fun z : S × Y => (z.1,(1 : G))) :=
      continuous_fst.prodMk continuous_const
    have d : ContinuousAt (fun z : S × Y => D.frame i z.1 1) (s,y) :=
      Filter.Tendsto.comp (D.cont_frame i s hi 1) (c.tendsto (s,y))
    exact ((mkContinuous (diagonal D Y)).tendsto (D.frame i s 1,y)).comp
      (d.prodMk continuous_snd.continuousAt)

theorem assoc_change (ha : Continuous (fun z : G × Y => z.1 • z.2))
    (i j : ι) (s : S) (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) (y : Y) :
    (associated D ha).fiber i ((associated D ha).frame j s y) =
      D.transition i j s • y := by
  have hp : D.proj (D.frame j s 1) ∈ U.dom i := by
    rw [D.proj_frame j s hj]
    exact hi
  change assocFiber D i (assocClass D (D.frame j s 1) y) = D.transition i j s • y
  rw [assocFiber_mk D i (D.frame j s 1) y hp,D.fiber_change i j s hi hj,mul_one]

end AssociatedBundle

open OrbitTest

section Holomorphy

variable (B E A V : Type*)
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {S G Q Y : Type*}
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace Q] [ChartedSpace A Q]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- The pointwise version of the imported centered-chart criterion. -/
def BaseHolAt (t : S → G) (s : S) : Prop :=
  ContinuousAt t s ∧ DifferentiableAt ℂ (localMap B E t s) 0

/-- The base coordinate of a map over the identity is the first projection
in centered product coordinates. Both coordinates are tested jointly. -/
def ProductHolAt (k : S → Y → Y) (s : S) : Prop :=
  ∀ y : Y, ContinuousAt (fun z : S × Y => (z.1,k z.1 z.2)) (s,y) ∧
    DifferentiableAt ℂ (fun u : B × V => (u.1,jointCoords B V V k s y u)) (0,0)

/-- The holomorphic principal atlas criterion on a trivializing cover. -/
def Principal.Holomorphic {ι P : Type*} [Group G] [TopologicalSpace P]
    {U : Domains S ι} (D : Principal U G P) : Prop :=
  ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → BaseHolAt B E (D.transition i j) s

/-- A map over S and its holomorphic expressions from chart j to chart i.
For the identity map this is the holomorphic gluing condition for an atlas. -/
structure InCharts {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {U : Domains S ι} (C : ProductAtlas U Y X) (H : ProductAtlas U Y Z)
    (f : X → Z) (k : ι → ι → S → Y → Y) : Prop where
  over : ∀ x, H.proj (f x) = C.proj x
  formula : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ y,
    H.fiber i (f (C.frame j s y)) = k i j s y
  holomorphic : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ProductHolAt B V (k i j) s

omit [NormedSpace ℂ E] in
theorem cancel_center (x z : G) (hz : z ∈ (chartAt E x).source) :
    uncoord E x (coord E x z) = z := by
  unfold uncoord coord
  refine Eq.trans ?_ ((chartAt E x).left_inv hz)
  apply congrArg (fun v : E => (chartAt E x).symm v)
  abel

omit [NormedSpace ℂ B] [NormedSpace ℂ E] in
theorem insert_center (t : S → G) (s : S) (ht : ContinuousAt t s) :
    ∀ᶠ u in 𝓝 (0 : B),
      uncoord E (t s) (localMap B E t s u) = t (uncoord B s u) := by
  have h : Tendsto (fun u : B => t (uncoord B s u)) (𝓝 0) (𝓝 (t s)) :=
    Filter.Tendsto.comp ht (uncoord_tendsto B s)
  have m : ∀ᶠ u in 𝓝 (0 : B),
      t (uncoord B s u) ∈ (chartAt E (t s)).source :=
    h ((chartAt E (t s)).open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [m] with u hu
  exact cancel_center E (t s) (t (uncoord B s u)) hu

variable {B E A V}

theorem base_comp {t : S → G} {s : S} {q : G → Q}
    (ht : BaseHolAt B E t s) (hq : ChartDiff E A q) :
    BaseHolAt B A (fun r => q (t r)) s := by
  refine ⟨(hq.1.tendsto (t s)).comp ht.1,?_⟩
  have d : DifferentiableAt ℂ (localMap E A q (t s)) (localMap B E t s 0) := by
    rw [localMap_zero]
    exact hq.2 (t s)
  have e : localMap B A (fun r => q (t r)) s =ᶠ[𝓝 (0 : B)]
      (localMap E A q (t s) ∘ localMap B E t s) := by
    filter_upwards [insert_center B E t s ht.1] with u hu
    change coord A (q (t s)) (q (t (uncoord B s u))) =
      coord A (q (t s)) (q (uncoord E (t s) (localMap B E t s u)))
    rw [hu]
  exact ((d.comp (0 : B) ht.2).hasFDerivAt.congr_of_eventuallyEq e).differentiableAt

/-- Substitution of a holomorphic transition function into a jointly
holomorphic action, including multiplication as a special case. -/
theorem action_change {t : S → G} {s : S} {m : G → Y → Y}
    (ht : BaseHolAt B E t s) (hm : HolomorphicPair E V V m) :
    ProductHolAt B V (fun r y => m (t r) y) s := by
  intro y
  constructor
  · have c₁ : ContinuousAt (Prod.fst : S × Y → S) (s,y) :=
      continuous_fst.continuousAt
    have c₂ : ContinuousAt (Prod.snd : S × Y → Y) (s,y) :=
      continuous_snd.continuousAt
    have ct : ContinuousAt (fun z : S × Y => t z.1) (s,y) :=
      Filter.Tendsto.comp ht.1 c₁
    have cm : ContinuousAt (fun z : S × Y => m (t z.1) z.2) (s,y) :=
      (hm.1.tendsto (t s,y)).comp (ct.prodMk c₂)
    exact c₁.prodMk cm
  · let d : B × V → E × V := fun u => (localMap B E t s u.1,u.2)
    have d₁ : DifferentiableAt ℂ (Prod.fst : B × V → B) (0,0) :=
      (ContinuousLinearMap.fst ℂ B V).differentiableAt
    have d₂ : DifferentiableAt ℂ (Prod.snd : B × V → V) (0,0) :=
      (ContinuousLinearMap.snd ℂ B V).differentiableAt
    have dt : DifferentiableAt ℂ (localMap B E t s)
        ((Prod.fst : B × V → B) ((0 : B),(0 : V))) := ht.2
    have dc : DifferentiableAt ℂ
        (localMap B E t s ∘ (Prod.fst : B × V → B)) ((0 : B),(0 : V)) :=
      dt.comp ((0 : B),(0 : V)) d₁
    have dd : DifferentiableAt ℂ d (0,0) := dc.prodMk d₂
    obtain ⟨W,hW,hw,dh⟩ := hm.2 (t s) y
    have dj : DifferentiableAt ℂ (jointCoords E V V m (t s) y) (d (0,0)) := by
      have h0 : d (0,0) = (0,0) := Prod.ext (localMap_zero B E t s) rfl
      rw [h0]
      exact (dh _ hw).differentiableAt (hW.mem_nhds hw)
    have e : jointCoords B V V (fun r w => m (t r) w) s y =ᶠ[𝓝 ((0 : B),(0 : V))]
        (jointCoords E V V m (t s) y ∘ d) := by
      have hp : Tendsto (Prod.fst : B × V → B) (𝓝 (0,0)) (𝓝 0) :=
        continuous_fst.tendsto _
      have hi : ∀ᶠ u in 𝓝 ((0 : B),(0 : V)),
          uncoord E (t s) (localMap B E t s u.1) = t (uncoord B s u.1) :=
        hp (insert_center B E t s ht.1)
      filter_upwards [hi] with u hu
      change coord V (m (t s) y) (m (t (uncoord B s u.1)) (uncoord V y u.2)) =
        coord V (m (t s) y)
          (m (uncoord E (t s) (localMap B E t s u.1)) (uncoord V y u.2))
      rw [hu]
    exact d₁.prodMk
      (((dj.comp ((0 : B),(0 : V)) dd).hasFDerivAt.congr_of_eventuallyEq e).differentiableAt)

theorem InCharts.transfer {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {U : Domains S ι} {C : ProductAtlas U Y X} {H : ProductAtlas U Y Z}
    {f : X → Z} {k : ι → ι → S → Y → Y}
    (h : InCharts B V H H id k) (hf : Matches C H f) : InCharts B V C H f k := by
  refine ⟨hf.over,?_,h.holomorphic⟩
  intro i j s hi hj y
  rw [hf j s hj y]
  exact h.formula i j s hi hj y

end Holomorphy

/-- The constructed quotient atlas, the two associated atlases and their
canonical biholomorphic identification. The principal and associated chart
changes are recorded with the orientation from j to i. -/
structure Comparison (B A V : Type*)
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S ι G P Q : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [Group G] [TopologicalSpace G] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q] [ChartedSpace A Q]
    {U : Domains S ι} (D : Principal U G P) (q : G →* Q)
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y]
    [MulAction G Y] [MulAction Q Y] where
  bundle : Principal U Q (Reduced D q)
  quotient_topology : ∀ W : Set (Reduced D q),
    IsOpen W ↔ IsOpen (coset D q ⁻¹' W)
  base_class : ∀ p, bundle.proj (coset D q p) = D.proj p
  act_class : ∀ p g, bundle.right (coset D q p) (q g) = coset D q (D.right p g)
  section_class : ∀ i s, bundle.frame i s 1 = coset D q (D.frame i s 1)
  frame_class : ∀ i s, s ∈ U.dom i → ∀ g,
    bundle.frame i s (q g) = coset D q (D.right (D.frame i s 1) g)
  fiber_class : ∀ i p, D.proj p ∈ U.dom i →
    bundle.fiber i (coset D q p) = q (D.fiber i p)
  transition_class : ∀ i j s, bundle.transition i j s = q (D.transition i j s)
  product_charts : ∀ i : ι,
    ∃ e : ({s : S // s ∈ U.dom i} × Q) ≃ₜ
        {z : Reduced D q // bundle.proj z ∈ U.dom i},
      ∀ (s : {s : S // s ∈ U.dom i}) (a : Q),
        (e (s,a)).1 = bundle.frame i s.1 a
  surjective : Function.Surjective bundle.proj
  torsor : ∀ p r, bundle.proj r = bundle.proj p → ∃! a : Q, bundle.right p a = r
  continuous_action : Continuous (fun z : Reduced D q × Q => bundle.right z.1 z.2)
  hol_principal : Principal.Holomorphic B A bundle
  principal_changes : InCharts B A bundle.toProductAtlas bundle.toProductAtlas id
    (fun i j s a => q (D.transition i j s) * a)
  original : ProductAtlas U Y (Associated D Y)
  effective : ProductAtlas U Y (Associated bundle Y)
  original_proj : ∀ p y, original.proj (assocClass D p y) = D.proj p
  effective_proj : ∀ p y, effective.proj (assocClass bundle p y) = bundle.proj p
  original_frame : ∀ i s y, original.frame i s y = assocClass D (D.frame i s 1) y
  effective_frame : ∀ i s y,
    effective.frame i s y = assocClass bundle (bundle.frame i s 1) y
  original_coord : ∀ i p, D.proj p ∈ U.dom i → ∀ y,
    original.fiber i (assocClass D p y) = D.fiber i p • y
  effective_coord : ∀ i p, D.proj p ∈ U.dom i → ∀ y,
    effective.fiber i (assocClass bundle (coset D q p) y) = q (D.fiber i p) • y
  original_changes : InCharts B V original original id
    (fun i j s y => D.transition i j s • y)
  effective_changes : InCharts B V effective effective id
    (fun i j s y => D.transition i j s • y)
  iso : Associated D Y ≃ₜ Associated bundle Y
  canonical : ∀ p y, iso (assocClass D p y) = assocClass bundle (coset D q p) y
  frame_identity : Matches original effective iso
  inverse_frame_identity : Matches effective original iso.symm
  local_identity : ∀ i s, s ∈ U.dom i → ∀ y,
    effective.fiber i (iso (original.frame i s y)) = y ∧
    original.fiber i (iso.symm (effective.frame i s y)) = y
  forward : InCharts B V original effective iso
    (fun i j s y => D.transition i j s • y)
  backward : InCharts B V effective original iso.symm
    (fun i j s y => D.transition i j s • y)

/-- The construction works for any specified holomorphic open group quotient
through which the action factors. Its kernel determines the orbit space. -/
theorem compareQuotient
    {B E A V : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S ι G P Q Y : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q] [ChartedSpace A Q]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y] [MulAction Q Y]
    {U : Domains S ι} (D : Principal U G P) (q : G →* Q)
    (hD : Principal.Holomorphic B E D)
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (hq : ChartDiff E A (⇑q)) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hm : HolomorphicPair A A A (fun (a b : Q) => a * b))
    (hact : ∀ (g : G) (y : Y), q g • y = g • y)
    (ha' : HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y)) :
    Nonempty (Comparison B A V D q Y) := by
  let R := reduceBundle D q hs hq.1 ho
  have rr (p : P) (g : G) : R.right (coset D q p) (q g) = coset D q (D.right p g) :=
    quotientRight_mk D q hs p g
  have rs (i : ι) (s : S) : R.frame i s 1 = coset D q (D.frame i s 1) :=
    quotientFrame_one D q hs i s
  have rf (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) :
      R.fiber i (coset D q p) = q (D.fiber i p) := quotientFiber_mk D q i p hp
  have hR : Principal.Holomorphic B A R := by
    intro i j s hi hj
    change BaseHolAt B A (fun r => q (D.transition i j r)) s
    exact base_comp (B := B) (E := E) (A := A)
      (t := D.transition i j) (s := s) (q := ⇑q) (hD i j s hi hj) hq
  have hmul : InCharts B A R.toProductAtlas R.toProductAtlas id
      (fun i j s a => q (D.transition i j s) * a) := by
    refine ⟨fun _ => rfl,?_,?_⟩
    · intro i j s hi hj a
      exact R.fiber_change i j s hi hj a
    · intro i j s hi hj
      exact action_change (t := R.transition i j) (m := fun a b : Q => a * b)
        (hR i j s hi hj) hm
  let X := associated (Y := Y) D ha.1
  let Z := associated (Y := Y) R ha'.1
  let t : ι → ι → S → Y → Y := fun i j s y => D.transition i j s • y
  have hX : InCharts B V X X id t := by
    refine ⟨fun _ => rfl,?_,?_⟩
    · intro i j s hi hj y
      exact assoc_change D ha.1 i j s hi hj y
    · intro i j s hi hj
      exact action_change (t := D.transition i j) (m := fun (g : G) (y : Y) => g • y)
        (hD i j s hi hj) ha
  have hZ : InCharts B V Z Z id t := by
    refine ⟨fun _ => rfl,?_,hX.holomorphic⟩
    intro i j s hi hj y
    exact (assoc_change R ha'.1 i j s hi hj y).trans (hact (D.transition i j s) y)
  have hv (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) (y : Y) :
      Z.fiber i (assocClass R (coset D q p) y) = q (D.fiber i p) • y := by
    have hp' : R.proj (coset D q p) ∈ U.dom i := hp
    change assocFiber R i (assocClass R (coset D q p) y) = q (D.fiber i p) • y
    rw [assocFiber_mk R i (coset D q p) y hp',rf i p hp]
  let f : Associated D Y → Associated R Y :=
    Quotient.lift (fun z : P × Y => assocClass R (coset D q z.1) z.2) (by
      intro u v h
      change ∃ g : G, D.right u.1 g = v.1 ∧ g • v.2 = u.2 at h
      obtain ⟨g,hg,hy⟩ := h
      apply (assoc_eq R (coset D q u.1) (coset D q v.1) u.2 v.2).mpr
      exact ⟨q g,(rr u.1 g).trans (congrArg (coset D q) hg),(hact g v.2).trans hy⟩)
  have hf : Matches X Z f := by
    intro i s _ y
    change assocClass R (coset D q (D.frame i s 1)) y = assocClass R (R.frame i s 1) y
    rw [rs i s]
  obtain ⟨e,he,hem,hes⟩ := Matches.homeomorph hf
  exact ⟨{
    bundle := R
    quotient_topology := fun _ => Iff.rfl
    base_class := fun _ => rfl
    act_class := rr
    section_class := rs
    frame_class := fun i s _ g => quotientRight_mk D q hs (D.frame i s 1) g
    fiber_class := rf
    transition_class := fun _ _ _ => rfl
    product_charts := fun i => ⟨R.toProductAtlas.trivialization i,fun _ _ => rfl⟩
    surjective := by
      intro s
      obtain ⟨i,hi⟩ := U.covers s
      exact ⟨R.frame i s 1,R.proj_frame i s hi 1⟩
    torsor := R.torsor
    continuous_action := R.cont_right hm.1
    hol_principal := hR
    principal_changes := hmul
    original := X
    effective := Z
    original_proj := fun _ _ => rfl
    effective_proj := fun _ _ => rfl
    original_frame := fun _ _ _ => rfl
    effective_frame := fun _ _ _ => rfl
    original_coord := fun i p hp y => assocFiber_mk D i p y hp
    effective_coord := hv
    original_changes := hX
    effective_changes := hZ
    iso := e
    canonical := fun p y => he (assocClass D p y)
    frame_identity := hem
    inverse_frame_identity := hes
    local_identity := by
      intro i s hi y
      constructor
      · rw [hem i s hi y,Z.fiber_frame i s hi]
      · rw [hes i s hi y,X.fiber_frame i s hi]
    forward := InCharts.transfer hZ hem
    backward := InCharts.transfer hX hes
  }⟩

end ReductionCharts

open OrbitTest ReductionCharts

/-- Compatibility of the principal quotient charts and associated fiber
charts for the ineffective kernel. The imported quotient-atlas theorem
supplies the complex Lie quotient and the descended action. The construction
above proves the bundle assertions for that quotient and for every given
holomorphic principal product atlas. -/
theorem quotientBundleChartCompatibility
    {B E V S G Y P ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    [MulAction G Y] [TopologicalSpace P]
    {U : Domains S ι} (D : Principal U G P)
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (hD : Principal.Holomorphic B E D) :
    let N := CosetChart.ineffective G Y
    ∃ hn : N.Normal,
      letI := hn
      let Q := G ⧸ N
      let q := QuotientGroup.mk' N
      ∃ n : ℕ,
        let A := Fin n → ℂ
        ∃ (C : ChartedSpace A Q) (act : MulAction Q Y),
          letI := C
          letI := act
          IsManifold 𝓘(ℂ,A) 1 Q ∧ IsTopologicalGroup Q ∧ T2Space Q ∧
          Continuous (⇑q) ∧ IsOpenMap (⇑q) ∧ Function.Surjective (⇑q) ∧
          (HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
            ChartDiff A A (fun a : Q => a⁻¹)) ∧
          ChartDiff E A (⇑q) ∧
          (∀ (g : G) (y : Y), q g • y = g • y) ∧
          HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y) ∧
          (∀ p r : P, coset D q p = coset D q r ↔
            ∃ g : G, g ∈ N ∧ D.right p g = r) ∧
          Nonempty (Comparison B A V D q Y) := by
  obtain ⟨hn,_,hc,ho,hs,ht,hT,_,C,act,hM,hm,hd,_,_,hact,ha',_⟩ :=
    holomorphicActionQuotientAtlas (E := E) (V := V) (G := G) (Y := Y) hG ha
  letI := hn
  letI := C
  letI := act
  refine ⟨hn,_,C,act,hM,ht,hT,hc,ho,hs,hm,hd,hact,ha',?_,?_⟩
  · intro p r
    rw [coset_eq]
    change (∃ g : G, (QuotientGroup.mk g : G ⧸ CosetChart.ineffective G Y) = 1 ∧
      D.right p g = r) ↔ _
    simp only [QuotientGroup.eq_one_iff]
  · exact compareQuotient D (QuotientGroup.mk' (CosetChart.ineffective G Y))
      hD ha hd ho hs hm.1 hact ha'

end NzLean.HolomorphicConnections

end
