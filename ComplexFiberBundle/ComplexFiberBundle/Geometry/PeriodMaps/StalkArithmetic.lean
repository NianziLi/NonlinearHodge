import ComplexFiberBundle.Geometry.PeriodMaps.ProductCechDirectImageStalk
import Mathlib.Tactic.Ring
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
variable {S X C A : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace C] [CommRing A]
  {f : X → S} {s : S} {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, CommRing (M t)]
  {B : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [ChartedSpace B S]
  (hf : Continuous f)
  (b : FamilyChart f s C) (G : ∀ t, GermCoordinates t P (M t))

def RingCoordinates : Prop :=
  ∀ t (u v : M t), (G t).write (u*v) = (G t).write u * (G t).write v

theorem integral_ring : RingCoordinates (M := fun _ : S => ℤ) integerCoordinates :=
  fun _ _ _ => rfl
theorem analytic_ring :
    RingCoordinates (M := fun t : S => AnalyticStalk B t) (analyticCoordinates B) :=
  fun _ _ _ => rfl

variable (hm : RingCoordinates G)
include hm
theorem write_combination (t : S) (a d u v : M t) :
    (G t).write (a • u + d • v) =
      (G t).write a * (G t).write u + (G t).write d * (G t).write v := by
  obtain ⟨f,hf⟩ := (G t).representative (a*u)
  obtain ⟨h,hh⟩ := (G t).representative (d*v)
  change (G t).write (a*u + d*v) = _
  rw [← (G t).add_rep _ _ f h hf hh,← hm,← hm,← hf,← hh]
  rfl

theorem mix_allowed (t : S) {a d u v : Germ (𝓝 t) A}
    (ha : P t a) (hd : P t d) (hu : P t u) (hv : P t v) :
    P t (a * u + d * v) := by
  obtain ⟨a,rfl⟩ := (G t).onto _ ha
  obtain ⟨d,rfl⟩ := (G t).onto _ hd
  obtain ⟨u,rfl⟩ := (G t).onto _ hu
  obtain ⟨v,rfl⟩ := (G t).onto _ hv
  rw [← write_combination G hm]
  exact (G t).allowed _

theorem mix_section (x : X) {a d : S → A} {u v : X → A}
    (ha : P (f x) a) (hd : P (f x) d) (hu : u ∈ invCoeff f P G x)
    (hv : v ∈ invCoeff f P G x) :
    (fun y => a (f y) * u y + d (f y) * v y) ∈ invCoeff f P G x := by
  obtain ⟨j,hj,ej⟩ := hu
  obtain ⟨k,hk,ek⟩ := hv
  refine ⟨fun t => a t * j t + d t * k t,mix_allowed G hm _ ha hd hj hk,?_⟩
  filter_upwards [ej,ek] with y hy hy'
  rw [hy,hy']

def mixProduct (hm : RingCoordinates G) (p q : ProductOne C s P)
    (D : CompactCechCover C) (i : D.J → p.D.J) (j : D.J → q.D.J)
    (hi : ∀ l, D.patch l ⊆ p.D.patch (i l))
    (hj : ∀ l, D.patch l ⊆ q.D.patch (j l))
    (a d : S → A) (ha : ∀ᶠ t in 𝓝 s, P t a) (hd : ∀ᶠ t in 𝓝 s, P t d) :
    ProductOne C s P where
  D := D
  val l m z := a z.1 * p.val (i l) (i m) z + d z.1 * q.val (j l) (j m) z
  sections := by
    filter_upwards [ha,hd,p.sections,q.sections] with t ht ht' hp hq
    intro l m z hz
    obtain ⟨hu,u,eu⟩ := hp (i l) (i m) z ⟨hi l hz.1,hi m hz.2⟩
    obtain ⟨hv,v,ev⟩ := hq (j l) (j m) z ⟨hj l hz.1,hj m hz.2⟩
    refine ⟨mix_allowed G hm t ht ht' hu hv,fun y => a y * u y + d y * v y,?_⟩
    filter_upwards [eu,ev] with y hy hy'
    rw [hy,hy']
  cocycle := by
    filter_upwards [p.cocycle,q.cocycle] with t hp hq
    intro l m n z hz
    rw [hp (i l) (i m) (i n) z ⟨⟨hi l hz.1.1,hi m hz.1.2⟩,hi n hz.2⟩,
      hq (j l) (j m) (j n) z ⟨⟨hj l hz.1.1,hj m hz.1.2⟩,hj n hz.2⟩]
    ring

variable [CompactSpace C] [RegularSpace C]

theorem mixProduct_class (hP : BaseGermsLocal s P) (p q : ProductOne C s P)
    (D : CompactCechCover C) (i : D.J → p.D.J) (j : D.J → q.D.J)
    (hi : ∀ l, D.patch l ⊆ p.D.patch (i l))
    (hj : ∀ l, D.patch l ⊆ q.D.patch (j l))
    (a d : S → A) (ha : ∀ᶠ t in 𝓝 s, P t a) (hd : ∀ᶠ t in 𝓝 s, P t d)
    (m n : M s) (ea : (G s).write m = a) (ed : (G s).write n = d) :
    productCechComparison C hP (G s) (Quot.mk ProductOne.refines
      (mixProduct G hm p q D i j hi hj a d ha hd)) =
      m • productCechComparison C hP (G s) (Quot.mk ProductOne.refines p) +
      n • productCechComparison C hP (G s) (Quot.mk ProductOne.refines q) := by
  apply ordinaryCechOperations C hP (G s) p q _ i j hi hj
  intro l k z hz
  have h1 := (p.toFiber hP).sections (i l) (i k) z
    ⟨hi l (interior_subset hz.1), hi k (interior_subset hz.2)⟩
  have h2 := (q.toFiber hP).sections (j l) (j k) z
    ⟨hj l (interior_subset hz.1), hj k (interior_subset hz.2)⟩
  rw [write_combination G hm, (G s).write_read _ h1.1,(G s).write_read _ h2.1,ea,ed]
  rfl

def mixFn (f : X → S) (a d : S → A) (u v : X → A) : X → A :=
  fun x => a (f x) * u x + d (f x) * v x

omit hm [TopologicalSpace S] [TopologicalSpace X] in
theorem mixFn_sub (f : X → S) (a d : S → A) (u v w z : X → A) :
    mixFn f a d u v - mixFn f a d w z = mixFn f a d (u - w) (v - z) := by
  funext x
  simp only [mixFn,Pi.sub_apply]
  ring

def mixRepresentative (hm : RingCoordinates G) {U : Opens S} (a d : S → A)
    (ha : ∀ t ∈ U, P t a) (hd : ∀ t ∈ U, P t d)
    (u v : Code (invCoeff f P G) (preOpen hf U)) :
    Code (invCoeff f P G) (preOpen hf U) where
  rep x := mixFn f a d (u.rep x) (v.rep x)
  lift x hx := by
    obtain ⟨w,hw⟩ := u.lift x hx
    obtain ⟨z,hz⟩ := v.lift x hx
    refine ⟨mixFn f a d w z,?_⟩
    filter_upwards [hw,hz,(preOpen hf U).isOpen.eventually_mem hx] with y hy hy' hU
    rw [mixFn_sub]
    exact mix_section G hm y (ha _ hU) (hd _ hU) hy hy'

omit [CompactSpace C] [RegularSpace C] in
theorem mix_on_actual_cover (p q : ProductOne C s P)
    (D : CompactCechCover C) (i : D.J → p.D.J) (j : D.J → q.D.J)
    (hi : ∀ l, D.patch l ⊆ p.D.patch (i l))
    (hj : ∀ l, D.patch l ⊆ q.D.patch (j l))
    (a d : S → A) (ha : ∀ᶠ t in 𝓝 s, P t a) (hd : ∀ᶠ t in 𝓝 s, P t d)
    (U : Opens S) (hA : ∀ t ∈ U, P t a) (hD : ∀ t ∈ U, P t d)
    (hp : Fits b p U) (hq : Fits b q U)
    (hr : Fits b (mixProduct G hm p q D i j hi hj a d ha hd) U) :
    let c := overFamily hf b G p hp
    let e := overFamily hf b G q hq
    let z := overFamily hf b G _ hr
    let cg := invCoeff_germs f G
    comparison cg (Cech.cl z) = clQ (mixRepresentative hf G hm a d hA hD
      (encode cg c _ (freeLift_diff c)) (encode cg e _ (freeLift_diff e))) := by
  intro c e z cg
  have patch : ∀ l x, x ∈ z.patch l → x ∈ c.patch (i l) ∧ x ∈ e.patch (j l) := by
    rintro l _ ⟨y,h,rfl⟩
    exact ⟨⟨y,⟨trivial,interior_mono (hi l) h.2⟩,rfl⟩,
      ⟨y,⟨trivial,interior_mono (hj l) h.2⟩,rfl⟩⟩
  let u : z.I → X → A := fun l => mixFn f a d (freeLift c (i l)) (freeLift e (j l))
  have h : Splits z u := by
    intro l m x hx hl hM
    have hc := freeLift_diff c (i l) (i m) x hx (patch l x hl).1 (patch m x hM).1
    have he := freeLift_diff e (j l) (j m) x hx (patch l x hl).2 (patch m x hM).2
    change (mixFn f a d (freeLift c (i m)) (freeLift e (j m)) -
      mixFn f a d (freeLift c (i l)) (freeLift e (j l))) x = _
    rw [mixFn_sub]
    unfold mixFn
    simp only [Pi.sub_apply,hc,he]
    have hu := (hp.2 _ hx).1
    obtain ⟨w,hw⟩ := full_back b x hu
    change a (f x) * put b (p.val (i l) (i m)) x + d (f x) * put b (q.val (j l) (j m)) x =
      put b ((mixProduct G hm p q D i j hi hj a d ha hd).val l m) x
    rw [← hw,put_back,put_back,put_back,back_base b]
    rfl
  rw [comparison_rep cg z u h]
  apply (eq_classes _ _).mpr
  refine ⟨0,?_⟩
  intro x hx
  let l := pick z x hx
  have hl := patch l x (pick_mem z x hx)
  change mixFn f a d (selected c (freeLift c) x) (selected e (freeLift e) x)
    - selected z u x - 0 ∈ invCoeff f P G x
  rw [sub_zero,selected_on z u _ hx]
  unfold u
  rw [mixFn_sub]
  exact mix_section G hm x (hA _ hx) (hD _ hx)
    (primitive_on_patch cg c _ (freeLift_diff c) _ x hx hl.1)
    (primitive_on_patch cg e _ (freeLift_diff e) _ x hx hl.2)

abbrev FiberClass := ContinuousGerm hf (invCoeff f P G) s

/-- Intrinsic linear operations on a stalk of R¹ are witnessed on a
common neighborhood by the usual operations on sections of the
unrestricted-function resolution. No choice of coordinates on the
fiber occurs in this definition. -/
def Mixed (m n : M s) (x y z : FiberClass (s := s) hf G) : Prop :=
  ∃ (U : Opens S) (hs : s ∈ U) (a d : S → A)
    (_hA : ∀ t ∈ U, P t a) (_hD : ∀ t ∈ U, P t d)
    (p q r : Code (invCoeff f P G) (preOpen hf U)),
    (G s).write m = a ∧ (G s).write n = d ∧
    x = openGerm hf _ U (clQ p) hs ∧ y = openGerm hf _ U (clQ q) hs ∧
    z = openGerm hf _ U (clQ r) hs ∧
    ∀ u, r.rep u = mixFn f a d (p.rep u) (q.rep u)

theorem mixed_unique {m n : M s} {x y z z' : FiberClass (s := s) hf G}
    (ha : Mixed hf G m n x y z) (hb : Mixed hf G m n x y z') : z = z' := by
  obtain ⟨U,hU,a,d,hA,hD,p,q,r,ea,ed,hx,hy,rfl,hr⟩ := ha
  obtain ⟨V,hV,a',d',_,_,p',q',r',ea',ed',hx',hy',rfl,hr'⟩ := hb
  obtain ⟨W,hw,i,j,ew⟩ := (openGerms_equal hf _ _ _ _).mp (hx.symm.trans hx')
  obtain ⟨N,hn,i',j',en⟩ := (openGerms_equal hf _ _ _ _).mp (hy.symm.trans hy')
  obtain ⟨u,hu⟩ := (eq_classes (trim (pre_le hf i) p)
    (trim (pre_le hf j) p')).mp ew
  obtain ⟨v,hv⟩ := (eq_classes (trim (pre_le hf i') q)
    (trim (pre_le hf j') q')).mp en
  have he : ∀ᶠ t in 𝓝 s, a t = a' t := Germ.coe_eq.mp (ea.symm.trans ea')
  have hd : ∀ᶠ t in 𝓝 s, d t = d' t := Germ.coe_eq.mp (ed.symm.trans ed')
  obtain ⟨D,hsub,ho,hs⟩ := mem_nhds_iff.mp
    ((W.isOpen.eventually_mem hw).and ((N.isOpen.eventually_mem hn).and (he.and hd)))
  let L : Opens S := ⟨D,ho⟩
  have iL : L ≤ U := fun _ h => i (hsub h).1
  have jL : L ≤ V := fun _ h => j (hsub h).1
  apply (openGerms_equal hf _ _ _ _).mpr
  refine ⟨L,hs,iL,jL,?_⟩
  apply (eq_classes (trim (pre_le hf iL) r)
    (trim (pre_le hf jL) r')).mpr
  refine ⟨mixFn f a d u v,?_⟩
  intro w hw
  change r'.rep w - r.rep w - mixFn f a d u v ∈ invCoeff f P G w
  rw [hr',hr]
  have e : mixFn f a' d' (p'.rep w) (q'.rep w) =ᶠ[𝓝 w]
      mixFn f a d (p'.rep w) (q'.rep w) := by
    filter_upwards [(preOpen hf L).isOpen.eventually_mem hw] with x hx
    have hx' := (hsub (show f x ∈ D from hx)).2.2
    unfold mixFn
    rw [hx'.1,hx'.2]
  have h1 := hu w (hsub (show f w ∈ D from hw)).1
  have h2 := hv w (hsub (show f w ∈ D from hw)).2.1
  have H := mix_section G hm w (hA _ (iL hw)) (hD _ (iL hw)) h1 h2
  change mixFn f a d (p'.rep w - p.rep w - u) (q'.rep w - q.rep w - v)
    ∈ invCoeff f P G w at H
  rw [← mixFn_sub,← mixFn_sub] at H
  obtain ⟨b,hb,h⟩ := H
  exact ⟨b,hb,((e.sub Filter.EventuallyEq.rfl).sub Filter.EventuallyEq.rfl).trans h⟩

def fiberCoordinates (b : FamilyChart f s C) (hP : BaseGermsLocal s P) :
    FiberClass (s := s) hf G ≃ DiagonalHOne (M s) C (M s) :=
  (continuousStalkEquiv hf b G).symm.trans (productCechComparison C hP (G s))

omit hm in
theorem fiberCoordinates_apply (hP : BaseGermsLocal s P) (p : ProductCechHOne C s P) :
    fiberCoordinates hf G b hP (toContinuousGerm hf b G p) =
      productCechComparison C hP (G s) p :=
  congrArg (productCechComparison C hP (G s)) ((continuousStalkEquiv hf b G).symm_apply_apply p)

/-- Take the two cocycles on their intersection cover and shrink all the
base neighborhoods at once. The resulting class represents the intrinsic
operation in the unrestricted-function resolution. -/
theorem mixed_exists (hP : BaseGermsLocal s P) (m n : M s)
    (x y : FiberClass (s := s) hf G) :
    ∃ z, Mixed hf G m n x y z ∧
      fiberCoordinates hf G b hP z =
        m • fiberCoordinates hf G b hP x + n • fiberCoordinates hf G b hP y := by
  obtain ⟨p,rfl⟩ := (continuousStalkComparison hf b G).1.2 x
  obtain ⟨q,rfl⟩ := (continuousStalkComparison hf b G).1.2 y
  refine Quot.inductionOn p ?_
  intro p
  refine Quot.inductionOn q ?_
  intro q
  let D : CompactCechCover C :=
    { J := p.D.J × q.D.J
      finiteIndex := by
        let _ := p.D.finiteIndex
        let _ := q.D.finiteIndex
        infer_instance
      patch := fun l => p.D.patch l.1 ∩ q.D.patch l.2
      closed := fun l => (p.D.closed l.1).inter (q.D.closed l.2)
      cover := by
        intro z
        obtain ⟨i,hi⟩ := p.D.cover z
        obtain ⟨j,hj⟩ := q.D.cover z
        exact ⟨(i,j), by rw [interior_inter]; exact ⟨hi,hj⟩⟩ }
  let i : D.J → p.D.J := Prod.fst
  let j : D.J → q.D.J := Prod.snd
  have hi : ∀ l, D.patch l ⊆ p.D.patch (i l) := fun _ _ h => h.1
  have hj : ∀ l, D.patch l ⊆ q.D.patch (j l) := fun _ _ h => h.2
  obtain ⟨a,ea⟩ := (G s).representative m
  obtain ⟨d,ed⟩ := (G s).representative n
  have ha := hP a (ea.symm ▸ (G s).allowed m)
  have hd := hP d (ed.symm ▸ (G s).allowed n)
  let r := mixProduct G hm p q D i j hi hj a d ha hd
  refine ⟨toContinuousGerm hf b G (Quot.mk ProductOne.refines r),?_,?_⟩
  · obtain ⟨U,hU⟩ := hasFits b p
    obtain ⟨V,hV⟩ := hasFits b q
    obtain ⟨W,hW⟩ := hasFits b r
    obtain ⟨N,hN,ho,hs⟩ := mem_nhds_iff.mp
      ((U.isOpen.eventually_mem hU.1).and ((V.isOpen.eventually_mem hV.1).and
        ((W.isOpen.eventually_mem hW.1).and (ha.and hd))))
    let L : Opens S := ⟨N,ho⟩
    have hp : Fits b p L := ⟨hs,fun t ht => hU.2 t (hN ht).1⟩
    have hq : Fits b q L := ⟨hs,fun t ht => hV.2 t (hN ht).2.1⟩
    have hr : Fits b r L := ⟨hs,fun t ht => hW.2 t (hN ht).2.2.1⟩
    have hA : ∀ t ∈ L, P t a := fun _ ht => (hN ht).2.2.2.1
    have hD : ∀ t ∈ L, P t d := fun _ ht => (hN ht).2.2.2.2
    let c := overFamily hf b G p hp
    let e := overFamily hf b G q hq
    let cg := invCoeff_germs f G
    let u := encode cg c _ (freeLift_diff c)
    let v := encode cg e _ (freeLift_diff e)
    refine ⟨L,hs,a,d,hA,hD,u,v,mixRepresentative hf G hm a d hA hD u v,
      ea.symm,ed.symm,(continuousStalkComparison hf b G).2 p L hp,
      (continuousStalkComparison hf b G).2 q L hq,?_,fun _ => rfl⟩
    rw [(continuousStalkComparison hf b G).2 r L hr]
    exact congrArg (fun t => openGerm hf _ L t hs)
      (mix_on_actual_cover hf b G hm p q D i j hi hj a d ha hd L hA hD hp hq hr)
  · rw [fiberCoordinates_apply, fiberCoordinates_apply, fiberCoordinates_apply]
    exact mixProduct_class G hm hP p q D i j hi hj a d ha hd m n ea.symm ed.symm

/-- Chart coordinates carry the intrinsic mixed operation of the direct
image stalk to the corresponding linear combination in fiber cohomology. -/
theorem mixed_iff (hP : BaseGermsLocal s P) (m n : M s)
    (x y z : FiberClass (s := s) hf G) :
    Mixed hf G m n x y z ↔
      fiberCoordinates hf G b hP z =
        m • fiberCoordinates hf G b hP x + n • fiberCoordinates hf G b hP y := by
  obtain ⟨w,hw,ew⟩ := mixed_exists hf b G hm hP m n x y
  constructor
  · intro h
    rw [mixed_unique hf G hm h hw]
    exact ew
  · intro e
    rw [(fiberCoordinates hf G b hP).injective (e.trans ew.symm)]
    exact hw

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
