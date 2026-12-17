import ComplexFiberBundle.Geometry.PeriodMaps.InverseImageChartSections
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open Filter Topology TopologicalSpace Set
open scoped Manifold
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
variable {S X C A : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace C] [AddCommGroup A]
  {f : X → S} {s : S} {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, AddCommGroup (M t)]


section ContinuousDirectImage
variable (hf : Continuous f)
def preOpen (V : Opens S) : Opens X :=
  ⟨f ⁻¹' (V : Set S), V.isOpen.preimage hf⟩
theorem pre_le {U V : Opens S} (i : U ≤ V) :
    preOpen hf U ≤ preOpen hf V := fun _ hx => i hx

structure NeighborhoodClass (F : Cech.Coeff X A) (s : S) where
  dom : Opens S
  mem : s ∈ dom
  cls : HOne F (preOpen hf dom)

def Shrinks {F : Cech.Coeff X A} {s : S}
    (p q : NeighborhoodClass hf F s) : Prop :=
  ∃ i : q.dom ≤ p.dom, resH (pre_le hf i) p.cls = q.cls

abbrev ContinuousGerm (F : Cech.Coeff X A) (s : S) :=
  Quot (Shrinks (F := F) (s := s) hf)

def openGerm (F : Cech.Coeff X A) (V : Opens S)
    (a : HOne F (preOpen hf V)) {s : S} (hs : s ∈ V) :
    ContinuousGerm hf F s :=
  Quot.mk (Shrinks (F := F) (s := s) hf) ⟨V,hs,a⟩

variable {F : Cech.Coeff X A} {s : S}

def CommonDomain (p q : NeighborhoodClass hf F s) : Prop :=
  ∃ U : Opens S, s ∈ U ∧ ∃ (i : U ≤ p.dom) (j : U ≤ q.dom),
    resH (pre_le hf i) p.cls = resH (pre_le hf j) q.cls

theorem neighborhood_symm {p q : NeighborhoodClass hf F s} (h : CommonDomain hf p q) :
    CommonDomain hf q p := by
  obtain ⟨U,hs,i,j,e⟩ := h
  exact ⟨U,hs,j,i,e.symm⟩

theorem neighborhood_trans {p q r : NeighborhoodClass hf F s}
    (h : CommonDomain hf p q) (k : CommonDomain hf q r) : CommonDomain hf p r := by
  obtain ⟨U,hs,i,j,e⟩ := h
  obtain ⟨V,ht,l,m,d⟩ := k
  have iu : U ⊓ V ≤ U := inf_le_left
  have iv : U ⊓ V ≤ V := inf_le_right
  have eu := congrArg (resH (F := F) (pre_le hf iu)) e
  have ev := congrArg (resH (F := F) (pre_le hf iv)) d
  simp only [resComp] at eu ev
  exact ⟨U ⊓ V,⟨hs,ht⟩,le_trans iu i,le_trans iv m,eu.trans ev⟩

theorem neighborhood_of_restricts {p q : NeighborhoodClass hf F s}
    (h : Shrinks hf p q) : CommonDomain hf p q := by
  obtain ⟨i,e⟩ := h
  exact ⟨q.dom,q.mem,i,le_refl q.dom,e.trans (resSelf q.cls).symm⟩

/-- Equality in the neighborhood colimit means equality on a common
smaller neighborhood of the base point. -/
theorem openGerms_equal {V W : Opens S} (a : HOne F (preOpen hf V))
    (b : HOne F (preOpen hf W)) (hs : s ∈ V) (ht : s ∈ W) :
    openGerm hf F V a hs = openGerm hf F W b ht ↔
      ∃ U : Opens S, s ∈ U ∧ ∃ (i : U ≤ V) (j : U ≤ W),
        resH (pre_le hf i) a = resH (pre_le hf j) b := by
  let p : NeighborhoodClass hf F s := ⟨V,hs,a⟩
  let q : NeighborhoodClass hf F s := ⟨W,ht,b⟩
  change (Quot.mk (Shrinks (F := F) (s := s) hf) p =
    Quot.mk (Shrinks (F := F) (s := s) hf) q) ↔ CommonDomain hf p q
  constructor
  · intro h
    let test : ContinuousGerm hf F s → Prop :=
      Quot.lift (fun t : NeighborhoodClass hf F s => CommonDomain hf p t) (by
        intro v w e
        have c := neighborhood_of_restricts hf e
        exact propext ⟨fun hv => neighborhood_trans hf hv c,
          fun hw => neighborhood_trans hf hw (neighborhood_symm hf c)⟩)
    have h0 : CommonDomain hf p p := ⟨p.dom,p.mem,le_rfl,le_rfl,rfl⟩
    exact Eq.mp (congrArg test h) h0
  · intro h
    obtain ⟨U,hu,i,j,e⟩ := h
    let r : NeighborhoodClass hf F s := ⟨U,hu,resH (pre_le hf i) p.cls⟩
    have hp : Shrinks hf p r := ⟨i,rfl⟩
    have hq : Shrinks hf q r := ⟨j,e.symm⟩
    exact (Quot.sound hp).trans (Quot.sound hq).symm


end ContinuousDirectImage

section Compatibility
variable {H B : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) 1 X]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  (hf : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) f)

/-- No analytic hypothesis is needed in the construction of the stalk.
On a complex differentiable family this gives the original object,
preserving the representative on every open. -/
def analyticComparison (F : Cech.Coeff X A) (s : S) :
    ContinuousGerm hf.continuous F s ≃ OneGerm hf F s where
  toFun := Quot.lift (fun p : NeighborhoodClass hf.continuous F s =>
    germ hf F p.dom p.cls p.mem) (by
      rintro p q ⟨i,hi⟩
      apply Quot.sound
      exact ⟨i,hi⟩)
  invFun := Quot.lift (fun p : LocalClass hf F s =>
    openGerm hf.continuous F p.dom p.cls p.mem) (by
      rintro p q ⟨i,hi⟩
      apply Quot.sound
      exact ⟨i,hi⟩)
  left_inv z := Quot.inductionOn z (fun _ => rfl)
  right_inv z := Quot.inductionOn z (fun _ => rfl)

theorem analyticComparison_rep (F : Cech.Coeff X A) (V : Opens S) (hs : s ∈ V)
    (a : HOne F (inverseOpen hf V)) :
    analyticComparison hf F s (openGerm hf.continuous F V a hs) =
      germ hf F V a hs := rfl

end Compatibility

section Stalk
variable (hf : Continuous f) (b : FamilyChart f s C) (G : ∀ t, GermCoordinates t P (M t))

def Fits (p : ProductOne C s P) (U : Opens S) : Prop :=
  s ∈ U ∧ ∀ u ∈ U, u ∈ b.U ∧
    (∀ i j, ∀ z ∈ p.D.patch i ∩ p.D.patch j, PulledAt P (p.val i j) (u,z)) ∧
    (∀ i j k, ∀ z ∈ (p.D.patch i ∩ p.D.patch j) ∩ p.D.patch k,
      p.val i k (u,z) = p.val i j (u,z) + p.val j k (u,z))

theorem hasFits (p : ProductOne C s P) : ∃ U : Opens S, Fits b p U := by
  have h := (b.openSet.eventually_mem b.center).and (p.sections.and p.cocycle)
  obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp h
  exact ⟨⟨U,ho⟩,hs,fun _ hu => hU hu⟩

def overFamily (p : ProductOne C s P) {U : Opens S} (hU : Fits b p U) :
    Cech.Cocycle (invCoeff f P G) (preOpen hf U) where
  I := p.D.J
  patch i := fiberPatch b hf (p.D.patch i)
  cover x hx := by
    have hu := (hU.2 _ hx).1
    obtain ⟨z,hz⟩ := full_back b x hu
    obtain ⟨i,hi⟩ := p.D.cover z
    exact ⟨i,hz ▸ (back_patch b hf _ _ hu z).mpr hi⟩
  val i j := put b (p.val i j)
  reg i j x hx hi hj := by
    have hu := (hU.2 _ hx).1
    obtain ⟨z,hz⟩ := full_back b x hu
    rw [← hz] at hi hj ⊢
    apply put_at b G hf hu
    exact (hU.2 _ hx).2.1 i j z
      ⟨interior_subset ((back_patch b hf _ _ hu z).mp hi),
        interior_subset ((back_patch b hf _ _ hu z).mp hj)⟩
  cycle i j k x hx hi hj hk := by
    have hu := (hU.2 _ hx).1
    obtain ⟨z,hz⟩ := full_back b x hu
    rw [← hz] at hi hj hk ⊢
    rw [put_back,put_back,put_back]
    exact ((hU.2 _ hx).2.2 i j k z
      ⟨⟨interior_subset ((back_patch b hf _ _ hu z).mp hi),
        interior_subset ((back_patch b hf _ _ hu z).mp hj)⟩,
        interior_subset ((back_patch b hf _ _ hu z).mp hk)⟩).symm

def classAt (p : ProductOne C s P) {U : Opens S} (hU : Fits b p U) :
    ContinuousGerm hf (invCoeff f P G) s :=
  openGerm hf _ U (comparison (invCoeff_germs f G) (Cech.cl (overFamily hf b G p hU))) hU.1

theorem classAt_refines {p q : ProductOne C s P} {U V : Opens S}
    (hU : Fits b p U) (hV : Fits b q V) (h : p.refines q) :
    classAt hf b G p hU = classAt hf b G q hV := by
  obtain ⟨r,hr,a,ha,he⟩ := h
  obtain ⟨W,hW,ho,hs⟩ := mem_nhds_iff.mp
    ((U.isOpen.eventually_mem hU.1).and ((V.isOpen.eventually_mem hV.1).and (ha.and he)))
  unfold classAt
  apply (openGerms_equal hf _ _ _ _).mpr
  let D : Opens S := ⟨W,ho⟩
  have i : D ≤ U := fun _ hx => (hW hx).1
  have j : D ≤ V := fun _ hx => (hW hx).2.1
  refine ⟨D,hs,i,j,?_⟩
  rw [comparison_res,comparison_res]
  apply congrArg (comparison (invCoeff_germs f G))
  apply Quot.sound
  refine ⟨r,fun k => put b (a k),?_,?_,?_⟩
  · intro k x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨trivial,interior_mono (hr k) hy.2⟩,rfl⟩
  · intro k x hx hk
    have hu := (hU.2 _ (i hx)).1
    obtain ⟨z,hz⟩ := full_back b x hu
    rw [← hz] at hk ⊢
    apply put_at b G hf hu
    exact (hW hx).2.2.1 k z
      (interior_subset ((back_patch b hf _ _ hu z).mp hk))
  · intro k l x hx hk hl
    have hu := (hU.2 _ (i hx)).1
    obtain ⟨z,hz⟩ := full_back b x hu
    change put b (q.val k l) x = put b (p.val (r k) (r l)) x + (put b (a l) x - put b (a k) x)
    rw [← hz] at hk hl ⊢
    rw [put_back,put_back,put_back,put_back]
    have e := (hW hx).2.2.2 k l z
      ⟨interior_subset ((back_patch b hf _ _ hu z).mp hk),
        interior_subset ((back_patch b hf _ _ hu z).mp hl)⟩
    rw [← e,add_comm,sub_add_cancel]

def toContinuousGerm : ProductCechHOne C s P → ContinuousGerm hf (invCoeff f P G) s :=
  Quot.lift (fun p => classAt hf b G p (hasFits b p).choose_spec)
    (fun _ _ h => classAt_refines hf b G _ _ h)

def sharpen (q : ProductOne C s P) (D : CompactCechCover C)
    (r : D.J → q.D.J) (hr : ∀ i, D.patch i ⊆ q.D.patch (r i)) :
    ProductOne C s P where
  D := D
  val i j := q.val (r i) (r j)
  sections := q.sections.mono (fun _ h i j y hy =>
    h _ _ y ⟨hr i hy.1,hr j hy.2⟩)
  cocycle := q.cocycle.mono (fun _ h i j k y hy =>
    h _ _ _ y ⟨⟨hr i hy.1.1,hr j hy.1.2⟩,hr k hy.2⟩)

include G in
theorem sharpen_refines (q : ProductOne C s P) (D : CompactCechCover C)
    (r : D.J → q.D.J) (hr : ∀ i, D.patch i ⊆ q.D.patch (r i)) :
    q.refines (sharpen q D r hr) := by
  refine ⟨r,hr,fun _ _ => 0,Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · intro t i y _
    exact ⟨allowedZero (G t), fun _ => 0, Eventually.of_forall (fun _ => rfl)⟩
  · intro t i j y _
    exact (sub_self _).trans (sub_self _).symm

theorem transferPrimitive
    {D : Opens X} (p q : Cech.Cocycle (invCoeff f P G) D)
    (w : X → A)
    (hw : ∀ x ∈ D, selected q (freeLift q) x - selected p (freeLift p) x - w ∈
      invCoeff f P G x) (i : p.I) (j : q.I) (x : X)
    (hx : x ∈ D) (hi : x ∈ p.patch i) (hj : x ∈ q.patch j) :
    freeLift q j - freeLift p i - w ∈ invCoeff f P G x := by
  have a := primitive_on_patch (invCoeff_germs f G) p _ (freeLift_diff p) i x hx hi
  have c := primitive_on_patch (invCoeff_germs f G) q _ (freeLift_diff q) j x hx hj
  have h := (invCoeff f P G x).add_mem ((invCoeff f P G x).sub_mem (hw x hx) c) a
  convert h using 1
  abel

variable [CompactSpace C] [RegularSpace C]

theorem toContinuousGerm_injective : Function.Injective (toContinuousGerm hf b G) := by
  intro x y
  refine Quot.inductionOn x ?_
  intro p
  refine Quot.inductionOn y ?_
  intro q he
  let U := (hasFits b p).choose
  let V := (hasFits b q).choose
  have hu : Fits b p U := (hasFits b p).choose_spec
  have hv : Fits b q V := (hasFits b q).choose_spec
  change classAt hf b G p hu = classAt hf b G q hv at he
  unfold classAt at he
  obtain ⟨W,hs,i,j,he⟩ := (openGerms_equal hf _ _ _ _).mp he
  rw [comparison_res,comparison_res] at he
  let c := Cech.shrink (pre_le hf i) (overFamily hf b G p hu)
  let d := Cech.shrink (pre_le hf j) (overFamily hf b G q hv)
  let cg := invCoeff_germs f G
  have hmod : Modulo (encode cg c _ (freeLift_diff c)) (encode cg d _ (freeLift_diff d)) :=
    (eq_classes _ _).mp he
  obtain ⟨w,hw⟩ := hmod
  let O : p.D.J × q.D.J → Set C := fun k =>
    interior (p.D.patch k.1) ∩ interior (q.D.patch k.2)
  have hO : ∀ z : C, ∃ k, O k ∈ 𝓝 z := by
    intro z
    obtain ⟨l,hl⟩ := p.D.cover z
    obtain ⟨m,hm⟩ := q.D.cover z
    exact ⟨(l,m),inter_mem (isOpen_interior.mem_nhds hl) (isOpen_interior.mem_nhds hm)⟩
  obtain ⟨R⟩ := existsClosedCechRefinement O hO
  let r : R.J → p.D.J := fun l => (R.index l).1
  let v : R.J → q.D.J := fun l => (R.index l).2
  have hr (l : R.J) : R.patch l ⊆ p.D.patch (r l) :=
    fun _ h => interior_subset (R.sub l h).1
  have hv' (l : R.J) : R.patch l ⊆ q.D.patch (v l) :=
    fun _ h => interior_subset (R.sub l h).2
  refine Eq.trans ?_ (Quot.sound (sharpen_refines G q R.toCover v hv')).symm
  apply Quot.sound
  let a : R.J → X → A := fun l => freeLift d (v l) - freeLift c (r l) - w
  refine ⟨r,hr,fun l => b.sectionValue (a l),?_,?_⟩
  · filter_upwards [W.isOpen.eventually_mem hs] with u hW
    intro l z hz
    have h := (hu.2 u (i hW)).1
    have hx : back b u h z ∈ preOpen hf W := by
      change f (back b u h z) ∈ W
      rw [back_base b]; exact hW
    exact pull_at b G h z _ (transferPrimitive G c d w hw _ _ _ hx
      ((back_patch b hf _ u h z).mpr (R.sub l hz).1)
      ((back_patch b hf _ u h z).mpr (R.sub l hz).2))
  · filter_upwards [W.isOpen.eventually_mem hs] with u hW
    intro l m z hz
    have h := (hu.2 u (i hW)).1
    have hx : back b u h z ∈ preOpen hf W := by
      change f (back b u h z) ∈ W
      rw [back_base b]; exact hW
    have ep := freeLift_diff c (r l) (r m) _ hx
      ((back_patch b hf _ u h z).mpr (R.sub l hz.1).1)
      ((back_patch b hf _ u h z).mpr (R.sub m hz.2).1)
    have eq := freeLift_diff d (v l) (v m) _ hx
      ((back_patch b hf _ u h z).mpr (R.sub l hz.1).2)
      ((back_patch b hf _ u h z).mpr (R.sub m hz.2).2)
    change _ = put b (p.val (r l) (r m)) (back b u h z) at ep
    change _ = put b (q.val (v l) (v m)) (back b u h z) at eq
    rw [put_back] at ep eq
    change q.val (v l) (v m) (u,z) - p.val (r l) (r m) (u,z) =
      b.sectionValue (a m) (u,z) - b.sectionValue (a l) (u,z)
    unfold FamilyChart.sectionValue
    simp only [dite_eq_left h]
    rw [← eq,← ep]
    simp only [a,Pi.sub_apply,back]
    abel

theorem back_section (u : S) (hu : u ∈ b.U) (z : C) (a : X → A) :
    b.sectionValue a (u,z) = a (back b u hu z) := by
  unfold FamilyChart.sectionValue
  rw [dite_eq_left hu]
  rfl

theorem back_mem (u : S) (hu : u ∈ b.U) (z : C) {W : Set X}
    (h : (u,z) ∈ b.patch W) : back b u hu z ∈ W := by
  obtain ⟨⟨⟨v,hv⟩,y⟩,h,e⟩ := h
  change (v,y) = (u,z) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact h

theorem representatives {V : Opens S} (hs : s ∈ V)
    (c : Cech.Cocycle (invCoeff f P G) (preOpen hf V)) :
    ∃ (D : CompactCechCover C) (r : D.J → c.I),
    ∀ᶠ u in 𝓝 s, ∃ hu : u ∈ b.U, u ∈ V ∧
      ∀ i, ∀ z ∈ D.patch i, back b u hu z ∈ c.patch (r i) := by
  have hc : ∀ x, f x = s → ∃ i, (c.patch i : Set X) ∈ 𝓝 x := by
    intro x hx
    obtain ⟨i,hi⟩ := c.cover x (show f x ∈ V by rw [hx]; exact hs)
    exact ⟨i,(c.patch i).isOpen.mem_nhds hi⟩
  obtain ⟨U,J,W,r,ho,hs',hw,hc',hr⟩ := b.cofinal (fun i => c.patch i) hc
  have hW : ∀ y : C, ∃ i : ↥J, W i.val ∈ 𝓝 y := by
    intro y
    obtain ⟨i,h⟩ := mem_iUnion.mp (hc' (Set.mem_univ y))
    obtain ⟨hi,h⟩ := mem_iUnion.mp h
    exact ⟨⟨i,hi⟩,(hw i).mem_nhds h⟩
  obtain ⟨R⟩ := existsClosedCechRefinement (fun i : ↥J => W i.val) hW
  refine ⟨R.toCover,fun l => r (R.index l).val,?_⟩
  filter_upwards [ho.eventually_mem hs',V.isOpen.eventually_mem hs,
    b.openSet.eventually_mem b.center] with u hu hv h
  refine ⟨h,hv,?_⟩
  intro i z hz
  exact back_mem b u h z
    (hr _ (R.index i).property ⟨hu,subset_closure (R.sub i hz)⟩)

theorem toContinuousGerm_surjective : Function.Surjective (toContinuousGerm hf b G) := by
  intro x
  refine Quot.inductionOn x ?_
  rintro ⟨V,hs,cl⟩
  obtain ⟨c,rfl⟩ := (comparison_bijective (invCoeff_germs f G)).surjective cl
  refine Quot.inductionOn c ?_
  intro c
  obtain ⟨D,r,hD⟩ := representatives hf b G hs c
  let p : ProductOne C s P :=
    { D := D
      val i j := b.sectionValue (c.val (r i) (r j))
      sections := by
        filter_upwards [hD] with u h
        obtain ⟨hu,hv,hr⟩ := h
        intro i j z hz
        apply pull_at b G hu
        exact c.reg _ _ _ (show f (back b u hu z) ∈ V by rw [back_base b]; exact hv)
          (hr i z hz.1) (hr j z hz.2)
      cocycle := by
        filter_upwards [hD] with u h
        obtain ⟨hu,hv,hr⟩ := h
        intro i j k z hz
        rw [back_section b u hu,back_section b u hu,back_section b u hu]
        exact (c.cycle _ _ _ _ (show f (back b u hu z) ∈ V by rw [back_base b]; exact hv)
          (hr i z hz.1.1) (hr j z hz.1.2) (hr k z hz.2)).symm }
  refine ⟨Quot.mk ProductOne.refines p,?_⟩
  let U := (hasFits b p).choose
  have hu : Fits b p U := (hasFits b p).choose_spec
  change classAt hf b G p hu =
    openGerm hf _ V (comparison (invCoeff_germs f G) (Cech.cl c)) hs
  unfold classAt
  apply (openGerms_equal hf _ _ _ _).mpr
  obtain ⟨W,hW,ho,hs'⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hu.1).and hD)
  let N : Opens S := ⟨W,ho⟩
  have i : N ≤ U := fun _ hx => (hW hx).1
  have j : N ≤ V := fun _ hx => (hW hx).2.choose_spec.1
  refine ⟨N,hs',i,j,?_⟩
  rw [comparison_res,comparison_res]
  let e := Cech.shrink (pre_le hf i) (overFamily hf b G p hu)
  let d := Cech.shrink (pre_le hf j) c
  have himg : ∀ (l : D.J) (x : X), x ∈ preOpen hf N → x ∈ e.patch l →
      x ∈ d.patch (r l) := by
    intro l x hx hl
    obtain ⟨h,_,hr⟩ := (hW hx).2
    obtain ⟨z,hz⟩ := full_back b x h
    rw [← hz] at hl ⊢
    exact hr l z (interior_subset ((back_patch b hf _ _ h z).mp hl))
  let a : e.I → X → A := fun i => freeLift d (r i)
  have ha : Splits e a := by
    intro l m x hx hl hm
    have he := freeLift_diff d (r l) (r m) x hx (himg l x hx hl) (himg m x hx hm)
    change _ = put b (b.sectionValue (c.val (r l) (r m))) x
    rw [show a m x - a l x = _ from he]
    change c.val (r l) (r m) x = _
    obtain ⟨h,_,_⟩ := (hW hx).2
    obtain ⟨z,hz⟩ := full_back b x h
    rw [← hz,put_back,back_section b _ h]
  let cg := invCoeff_germs f G
  change comparison cg (Cech.cl e) = comparison cg (Cech.cl d)
  rw [comparison_rep cg e a ha,comparison_rep cg d _ (freeLift_diff d)]
  apply (eq_classes _ _).mpr
  refine ⟨0,?_⟩
  intro x hx
  obtain ⟨l,hl⟩ := e.cover x hx
  have h1 := primitive_on_patch cg e a ha l x hx hl
  have h2 := primitive_on_patch cg d _ (freeLift_diff d) (r l) x hx (himg l x hx hl)
  change selected d (freeLift d) x - selected e a x - 0 ∈ invCoeff f P G x
  rw [sub_zero,← sub_sub_sub_cancel_right _ _ (a l)]
  exact (invCoeff f P G x).sub_mem h2 h1

def continuousStalkEquiv : ProductCechHOne C s P ≃ ContinuousGerm hf (invCoeff f P G) s :=
  Equiv.ofBijective (toContinuousGerm hf b G) ⟨toContinuousGerm_injective hf b G,toContinuousGerm_surjective hf b G⟩

/-- The canonical comparison with the actual stalk in DirectImageClassGerms.
It sends every choice of base neighborhood on which a given finite
product cocycle is valid to its ordinary Čech class, via the unrestricted
function resolution. In particular the map is independent of any such
choice. The inverse uses arbitrary covers of the total space. -/
theorem continuousStalkComparison :
    Function.Bijective (toContinuousGerm hf b G) ∧
    ∀ (p : ProductOne C s P) (U : Opens S) (h : Fits b p U),
      toContinuousGerm hf b G (Quot.mk ProductOne.refines p) =
        openGerm hf _ U (comparison (invCoeff_germs f G)
          (Cech.cl (overFamily hf b G p h))) h.1 := by
  refine ⟨(continuousStalkEquiv hf b G).bijective,?_⟩
  intro p U h
  apply classAt_refines hf b G (hasFits b p).choose_spec h
  refine ⟨id,fun _ => Set.Subset.rfl,fun _ _ => 0,
    Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · intro t i y _
    exact ⟨allowedZero (G t),fun _ => 0,Eventually.of_forall (fun _ => rfl)⟩
  · intro t i j y _
    exact (sub_self _).trans (sub_self _).symm


end Stalk

section Differentiable
variable {H B : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) 1 X]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  (hf : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) f)
  (b : FamilyChart f s C) (G : ∀ t, GermCoordinates t P (M t))

abbrev onFamily (p : ProductOne C s P) {U : Opens S} (hU : Fits b p U) :=
  overFamily hf.continuous b G p hU

def toGerm : ProductCechHOne C s P → OneGerm hf (invCoeff f P G) s :=
  fun x => analyticComparison hf _ s (toContinuousGerm hf.continuous b G x)

variable [CompactSpace C] [RegularSpace C]
def geometricStalkEquiv : ProductCechHOne C s P ≃ OneGerm hf (invCoeff f P G) s :=
  (continuousStalkEquiv hf.continuous b G).trans (analyticComparison hf _ s)

theorem geometricStalkComparison :
    Function.Bijective (toGerm hf b G) ∧
    ∀ (p : ProductOne C s P) (U : Opens S) (h : Fits b p U),
      toGerm hf b G (Quot.mk ProductOne.refines p) =
        germ hf _ U (comparison (invCoeff_germs f G)
          (Cech.cl (onFamily hf b G p h))) h.1 := by
  refine ⟨(geometricStalkEquiv hf b G).bijective,?_⟩
  intro p U h
  exact congrArg (analyticComparison hf _ s)
    ((continuousStalkComparison hf.continuous b G).2 p U h)

end Differentiable
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
