import ComplexFiberBundle.Geometry.PeriodMaps.ProductCechDirectImageStalk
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

section ContinuousSections
variable (hf : Continuous f) {F : Cech.Coeff X A}

/-- Sections of the associated sheaf of V ↦ H¹(f⁻¹V,F). -/
abbrev continuousSections (F : Cech.Coeff X A) (V : Opens S) :=
  {g : ((s : V) → ContinuousGerm hf F s.val) //
    ∀ s : V, ∃ (W : Opens S) (_ : s.val ∈ W)
      (a : HOne F (preOpen hf W)),
      ∀ (t : V) (ht : t.val ∈ W), g t = openGerm hf F W a ht}

def continuousEta (F : Cech.Coeff X A) (V : Opens S)
    (a : HOne F (preOpen hf V)) : continuousSections hf F V :=
  ⟨fun s => openGerm hf F V a s.property,
    fun s => ⟨V,s.property,a,fun _ _ => rfl⟩⟩

def continuousRes {U V : Opens S} (i : U ≤ V) (b : continuousSections hf F V) :
    continuousSections hf F U :=
  ⟨fun s => b.val ⟨s.val,i s.property⟩, by
    intro s
    obtain ⟨W,hs,a,ha⟩ := b.property ⟨s.val,i s.property⟩
    exact ⟨W,hs,a,fun t ht => ha ⟨t.val,i t.property⟩ ht⟩⟩

theorem continuousRes_eta (F : Cech.Coeff X A) {U V : Opens S} (i : U ≤ V)
    (a : HOne F (preOpen hf V)) :
    continuousRes hf i (continuousEta hf F V a) = continuousEta hf F U (resH (pre_le hf i) a) := by
  apply Subtype.ext
  funext s
  apply Quot.sound
  exact ⟨i,rfl⟩

theorem locally_continuousEta (V : Opens S) (g : continuousSections hf F V) (s : V) :
    ∃ W : Opens S, s.val ∈ W ∧ ∃ (i : W ≤ V)
      (a : HOne F (preOpen hf W)), continuousRes hf i g = continuousEta hf F W a := by
  obtain ⟨W,hW,a,ha⟩ := g.property s
  have j : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,⟨s.property,hW⟩,inf_le_left,resH (pre_le hf j) a,?_⟩
  rw [← continuousRes_eta hf F j a]
  apply Subtype.ext
  funext t
  exact ha ⟨t.val,t.property.1⟩ t.property.2

theorem continuousGlue (V : Opens S) {I : Type*} (U : I → Opens S)
    (inc : ∀ i, U i ≤ V) (cover : ∀ s : V, ∃ i, s.val ∈ U i)
    (g : ∀ i, continuousSections hf F (U i))
    (agree : ∀ i j (x : S) (hi : x ∈ U i) (hj : x ∈ U j),
      (g i).val ⟨x,hi⟩ = (g j).val ⟨x,hj⟩) :
    ∃! b : continuousSections hf F V, ∀ i, continuousRes hf (inc i) b = g i := by
  let n : V → I := fun t => Classical.choose (cover t)
  have hn (t : V) : t.val ∈ U (n t) := Classical.choose_spec (cover t)
  let z : (t : V) → ContinuousGerm hf F t.val :=
    fun t => (g (n t)).val ⟨t.val,hn t⟩
  have hz (t : V) (i : I) (hi : t.val ∈ U i) :
      z t = (g i).val ⟨t.val,hi⟩ := agree (n t) i t.val (hn t) hi
  let b : continuousSections hf F V := ⟨z, by
    intro t
    obtain ⟨W,hW,c,hc⟩ := (g (n t)).property ⟨t.val,hn t⟩
    have j : U (n t) ⊓ W ≤ W := inf_le_right
    refine ⟨U (n t) ⊓ W,⟨hn t,hW⟩,resH (pre_le hf j) c,?_⟩
    intro y hy
    have e : openGerm hf F W c hy.2 =
        openGerm hf F (U (n t) ⊓ W) (resH (pre_le hf j) c) hy := by
      apply Quot.sound
      exact ⟨j,rfl⟩
    exact (hz y (n t) hy.1).trans ((hc ⟨y.val,hy.1⟩ hy.2).trans e)⟩
  refine ⟨b,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext t
    exact hz ⟨t.val,inc i t.property⟩ i t.property
  · intro d hd
    apply Subtype.ext
    funext t
    exact congrArg (fun a : continuousSections hf F (U (n t)) =>
      a.val ⟨t.val,hn t⟩) (hd (n t))

end ContinuousSections

variable (hf : Continuous f)
  (b : FamilyChart f s C) (G : ∀ t, GermCoordinates t P (M t))

variable {Y T D : Type} [TopologicalSpace Y] [TopologicalSpace T] [AddCommGroup D]
  {N : T → Type} [∀ t, AddCommGroup (N t)]
  {Q : ∀ t : T, Germ (𝓝 t) D → Prop}
  (L : ∀ t, GermCoordinates t Q (N t))
  {h : Y → T} {e : Y → X} {g : T → S}
  (he : Continuous e) (hg : Continuous g) (square : ∀ y, f (e y) = g (h y))
  (k : A →+ D) (hk : PullsBaseGerms P Q g k)
  (hh : Continuous h)

def act (e : Y → X) (k : A →+ D) : (X → A) →+ (Y → D) where
  toFun v := fun y => k (v (e y))
  map_zero' := funext (fun _ => k.map_zero)
  map_add' _ _ := funext (fun _ => k.map_add _ _)

include he square hk in
theorem act_reg (y : Y) (a : X → A) (ha : a ∈ invCoeff f P G (e y)) :
    act e k a ∈ invCoeff h Q L y := by
  obtain ⟨u,hu,ha⟩ := ha
  rw [square] at hu
  refine ⟨_, hk (h y) u hu, ?_⟩
  filter_upwards [(he.continuousAt (x := y)).eventually ha] with z hz
  change k (a (e z)) = k (u (g (h z)))
  rw [hz,square]

def along (g : T → S) (hg : Continuous g) (U : Opens S) : Opens T :=
  ⟨g ⁻¹' U,hg.isOpen_preimage U U.isOpen⟩

def liftCode (he : Continuous e) (hg : Continuous g) (sq : ∀ y, f (e y) = g (h y))
    (hk : PullsBaseGerms P Q g k) {V : Opens S}
    (a : Code (invCoeff f P G) (preOpen hf V)) :
    Code (invCoeff h Q L) (preOpen hh (along g hg V)) where
  rep y := act e k (a.rep (e y))
  lift y hy := by
    have hV : e y ∈ preOpen hf V := by
      change f (e y) ∈ V
      rw [sq]
      exact hy
    obtain ⟨u,hu⟩ := a.lift _ hV
    refine ⟨act e k u,?_⟩
    filter_upwards [(he.continuousAt (x := y)).eventually hu] with z hz
    rw [← map_sub]
    exact act_reg G L he sq k hk z _ hz

def liftOne (he : Continuous e) (hg : Continuous g) (sq : ∀ y, f (e y) = g (h y))
    (hk : PullsBaseGerms P Q g k) (V : Opens S) :
    HOne (invCoeff f P G) (preOpen hf V) →
      HOne (invCoeff h Q L) (preOpen hh (along g hg V)) := by
  refine Quot.lift (fun a => clQ (liftCode hf G L k hh he hg sq hk a)) ?_
  rintro a b ⟨u,hu⟩
  apply Quot.sound
  refine ⟨act e k u,?_⟩
  intro y hy
  have hV : e y ∈ preOpen hf V := by
    change f (e y) ∈ V
    rw [sq]
    exact hy
  have m := act_reg G L he sq k hk y _ (hu _ hV)
  rw [map_sub,map_sub] at m
  exact m

def liftGerm (he : Continuous e) (hg : Continuous g) (sq : ∀ y, f (e y) = g (h y))
    (hk : PullsBaseGerms P Q g k) (t : T) :
    ContinuousGerm hf (invCoeff f P G) (g t) → ContinuousGerm hh (invCoeff h Q L) t := by
  refine Quot.lift (fun a : NeighborhoodClass hf (invCoeff f P G) (g t) =>
    openGerm hh _ (along g hg a.dom) (liftOne hf G L k hh he hg sq hk a.dom a.cls) a.mem) ?_
  rintro ⟨U,hu,a⟩ ⟨V,hv,d⟩ ⟨i,hi⟩
  change V ≤ U at i
  change resH (pre_le hf i) a = d at hi
  subst d
  refine Quot.inductionOn a ?_
  intro c
  apply Quot.sound
  exact ⟨fun _ h => i h,rfl⟩

/-- Pullback of sections of the actual sheaf associated to open-set H¹.
This is defined on arbitrary opens and does not involve any choice of
fiber coordinates or of a product chart. -/
def liftSections (he : Continuous e) (hg : Continuous g)
    (sq : ∀ y, f (e y) = g (h y)) (hk : PullsBaseGerms P Q g k)
    (V : Opens S) (r : continuousSections hf (invCoeff f P G) V) :
    continuousSections hh (invCoeff h Q L) (along g hg V) := by
  refine ⟨fun y => liftGerm hf G L k hh he hg sq hk y.val
    (r.val ⟨g y.val,y.property⟩),?_⟩
  intro y
  obtain ⟨W,hw,u,hu⟩ := r.property ⟨g y.val,y.property⟩
  refine ⟨along g hg W,hw,liftOne hf G L k hh he hg sq hk W u,?_⟩
  intro z hz
  exact congrArg (liftGerm hf G L k hh he hg sq hk z.val) (hu ⟨g z.val,z.property⟩ hz)

include he hg square hk in
theorem liftOne_restrict {U V : Opens S} (i : U ≤ V)
    (a : HOne (invCoeff f P G) (preOpen hf V)) :
    resH (pre_le hh (show along g hg U ≤ along g hg V from fun _ hy => i hy))
        (liftOne hf G L k hh he hg square hk V a) =
      liftOne hf G L k hh he hg square hk U (resH (pre_le hf i) a) := by
  exact Quot.inductionOn a (fun _ => rfl)

include he hg square hk in
theorem liftGerm_open {V : Opens S} (a : HOne (invCoeff f P G) (preOpen hf V))
    (t : T) (ht : g t ∈ V) :
    liftGerm hf G L k hh he hg square hk t (openGerm hf _ V a ht) =
      openGerm hh _ (along g hg V) (liftOne hf G L k hh he hg square hk V a)
        (show t ∈ along g hg V from ht) := rfl

variable {t : T}

/-- Compatible product charts on an arbitrary cartesian square. -/
def OverChart (e : Y → X) (g : T → S) (b : FamilyChart f (g t) C)
    (d : FamilyChart h t C) : Prop :=
  ∀ (u : T) (hu : u ∈ d.U) (hv : g u ∈ b.U) (z : C),
    e (back d u hu z) = back b (g u) hv z

include he hg square hk in
theorem toContinuousGerm_pull (b : FamilyChart f (g t) C) (d : FamilyChart h t C)
    (hbd : OverChart e g b d) (x : ProductCechHOne C (g t) P) :
    liftGerm hf G L k hh he hg square hk t (toContinuousGerm hf b G x) =
      toContinuousGerm hh d L (productCechPull g hg k hk t x) := by
  refine Quot.inductionOn x ?_
  intro p
  let q := ProductOne.pull (t := t) g hg k hk p
  let U := (hasFits b p).choose
  let V := (hasFits d q).choose
  have hu : Fits b p U := (hasFits b p).choose_spec
  have hv : Fits d q V := (hasFits d q).choose_spec
  let c := overFamily hf b G p hu
  let a := overFamily hh d L q hv
  let cG := invCoeff_germs f G
  let cL := invCoeff_germs h L
  let w := encode cG c _ (freeLift_diff c)
  let w' := liftCode hf G L k hh he hg square hk w
  change openGerm hh _ (along g hg U) (clQ w') hu.1 =
    openGerm hh _ V (comparison cL (Cech.cl a)) hv.1
  apply (openGerms_equal hh _ _ _ _).mpr
  let W := along g hg U ⊓ V
  have i : W ≤ along g hg U := inf_le_left
  have j : W ≤ V := inf_le_right
  refine ⟨W,⟨hu.1,hv.1⟩,i,j,?_⟩
  rw [comparison_res]
  let v := Cech.shrink (pre_le hh j) a
  have inPatch : ∀ l : p.D.J, ∀ y ∈ preOpen hh W, y ∈ v.patch l →
      e y ∈ c.patch l := by
    intro l y hy hl
    have hs : h y ∈ d.U := (hv.2 _ (j hy)).1
    have hr : g (h y) ∈ b.U := (hu.2 _ (show g (h y) ∈ U from i hy)).1
    obtain ⟨z,hz⟩ := full_back d y hs
    rw [← hz] at hl ⊢
    rw [hbd _ hs hr z]
    exact (back_patch b hf _ _ hr z).mpr
      ((back_patch d hh _ _ hs z).mp hl)
  let u : v.I → Y → D := fun l => act e k (freeLift c l)
  have split : Splits v u := by
    intro l m y hy hl hm
    have hs : h y ∈ d.U := (hv.2 _ (j hy)).1
    have hr : g (h y) ∈ b.U := (hu.2 _ (show g (h y) ∈ U from i hy)).1
    have hx : e y ∈ preOpen hf U := by
      change f (e y) ∈ U
      rw [square]; exact i hy
    have hc := freeLift_diff c l m _ hx (inPatch l y hy hl) (inPatch m y hy hm)
    change k (freeLift c m (e y)) - k (freeLift c l (e y)) = put d (q.val l m) y
    rw [← map_sub,hc]
    change k (put b (p.val l m) (e y)) = _
    obtain ⟨z,hz⟩ := full_back d y hs
    rw [← hz,hbd _ hs hr z,put_back,put_back]
    rfl
  change clQ (trim (pre_le hh i) w') = comparison cL (Cech.cl v)
  rw [comparison_rep cL v u split]
  apply (eq_classes _ _).mpr
  refine ⟨0,?_⟩
  intro y hy
  obtain ⟨l,hl⟩ := v.cover y hy
  have hx : e y ∈ preOpen hf U := by
    change f (e y) ∈ U
    rw [square]; exact i hy
  have ha := primitive_on_patch cL v u split l y hy hl
  have hc := primitive_on_patch cG c _ (freeLift_diff c) l _ hx (inPatch l y hy hl)
  have hq := act_reg G L he square k hk y _ hc
  rw [map_sub] at hq
  change selected v u y - act e k (selected c (freeLift c) (e y)) - 0 ∈ invCoeff h Q L y
  rw [sub_zero,← sub_sub_sub_cancel_right _ _ (u l)]
  exact (invCoeff h Q L y).sub_mem ha hq

include he hg square hk in
theorem liftSections_restrict {U V : Opens S} (i : U ≤ V)
    (r : continuousSections hf (invCoeff f P G) V) :
    continuousRes hh (show along g hg U ≤ along g hg V from fun _ hy => i hy)
      (liftSections hf G L k hh he hg square hk V r) =
      liftSections hf G L k hh he hg square hk U (continuousRes hf i r) := rfl

include he hg square hk in
theorem liftSections_eta (V : Opens S) (a : HOne (invCoeff f P G) (preOpen hf V)) :
    liftSections hf G L k hh he hg square hk V (continuousEta hf _ V a) =
      continuousEta hh _ (along g hg V) (liftOne hf G L k hh he hg square hk V a) := rfl

variable [CompactSpace C] [RegularSpace C]

/- Naturality of the comparison, on actual sections, arbitrary restrictions
and the stalk of the unrestricted-function resolution. -/
include he hg square hk in
theorem canonicalPullback (b : FamilyChart f (g t) C) (d : FamilyChart h t C)
    (hbd : OverChart e g b d) :
    (∀ (U V : Opens S) (i : U ≤ V) (r : continuousSections hf (invCoeff f P G) V),
      continuousRes hh (show along g hg U ≤ along g hg V from fun _ hy => i hy)
        (liftSections hf G L k hh he hg square hk V r) =
        liftSections hf G L k hh he hg square hk U (continuousRes hf i r)) ∧
    (∀ (V : Opens S) (a : HOne (invCoeff f P G) (preOpen hf V)),
      liftSections hf G L k hh he hg square hk V (continuousEta hf _ V a) =
        continuousEta hh _ (along g hg V) (liftOne hf G L k hh he hg square hk V a)) ∧
    (∀ (V : Opens S) (a : continuousSections hf (invCoeff f P G) V)
        (ht : g t ∈ V),
      (liftSections hf G L k hh he hg square hk V a).val ⟨t,ht⟩ =
        liftGerm hf G L k hh he hg square hk t (a.val ⟨g t,ht⟩)) ∧
    (∀ (x : ProductCechHOne C (g t) P),
      liftGerm hf G L k hh he hg square hk t (continuousStalkEquiv hf b G x) =
        continuousStalkEquiv hh d L (productCechPull g hg k hk t x)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    toContinuousGerm_pull hf G L he hg square k hk hh b d hbd⟩
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
