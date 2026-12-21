import NonlinearBKNMorphism.Algebra.LieTheory.UnitChartBracket
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Quotient

/-!
Li–Sheng, Associated bundles, Definition 2.34. We use the based-path
model of the universal covering group. A path carries an ordered product
of local increments. Small quadrilaterals transport products across a
based homotopy. Surjectivity on fundamental groups therefore kills the
monodromy. Projecting the resulting graph implements descent by the
central kernel without requiring chosen covering manifolds as input.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold

namespace ComplexFiberBundle.Algebra.LieGroups.CentralExtension

set_option maxHeartbeats 2700000

/-- Surjectivity on based loop classes, written with representatives and
relative homotopies. Both the loop and the homotopy take values in the
identity component of the ambient group. -/
def OntoFundamentalGroup {P : Type*} [Group P] [TopologicalSpace P]
    (L : Subgroup P) : Prop :=
  ∀ c : unitInterval → P, Continuous c → c 0 = 1 → c 1 = 1 →
    (∀ t, c t ∈ connectedComponent (1 : P)) →
    ∃ d : unitInterval → L, Continuous d ∧ d 0 = 1 ∧ d 1 = 1 ∧
      ∃ w : unitInterval × unitInterval → P, Continuous w ∧
        (∀ z, w z ∈ connectedComponent (1 : P)) ∧
        (∀ t, w (0,t) = c t) ∧ (∀ t, w (1,t) = L.subtype (d t)) ∧
        (∀ s, w (s,0) = 1) ∧ (∀ s, w (s,1) = 1)

private theorem spread {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (p : X → Prop) (x₀ : X) (h₀ : p x₀)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, p y ↔ p x) : ∀ x, p x := by
  let s := {x | p x}
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ y in 𝓝 x, p y
    exact (h x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ y in 𝓝 x, ¬ p y
    exact (h x).mono fun _ hy hp => hx (hy.mp hp)
  have cl : IsClosed s := by simpa only [compl_compl] using hc.isClosed_compl
  have sc : IsClopen s := by constructor <;> assumption
  have eq := sc.eq_univ (show s.Nonempty from ⟨x₀,h₀⟩)
  intro x
  change x ∈ s
  rw [eq]
  exact mem_univ _

private theorem increment {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] {c : X → G} (hc : Continuous c) (x : X) :
    Tendsto (fun y => (c x)⁻¹ * c y) (𝓝 x) (𝓝 (1 : G)) :=
  tendValue (continuousAt_const.mul hc.continuousAt) (inv_mul_cancel _)

theorem generatedByNeighborhood {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (p : G → Prop) (h1 : p 1)
    (hn : ∀ᶠ x in 𝓝 (1 : G), p x)
    (hm : ∀ x y, p x → p y → p (x*y)) (hi : ∀ x, p x → p x⁻¹) : ∀ x, p x := by
  refine spread p 1 h1 ?_
  intro x
  have tx : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 (1 : G)) :=
    increment continuous_id x
  filter_upwards [tx.eventually hn] with y hy
  constructor
  · intro h
    have e := hm _ _ h (hi _ hy)
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using e
  · intro h
    simpa only [mul_inv_cancel_left] using hm _ _ h hy

theorem openNear {P Q : Type*} [Group P] [Group Q] [TopologicalSpace P]
    [TopologicalSpace Q] (π : P →* Q) (ho : IsOpenMap π) (p : Q → Prop)
    (h : ∀ᶠ x in 𝓝 (1 : P), p (π x)) : ∀ᶠ q in 𝓝 (1 : Q), p q := by
  obtain ⟨V,hV,hVo,h1⟩ := mem_nhds_iff.mp
    (show {x | p (π x)} ∈ 𝓝 (1 : P) from h)
  have hπ : (1 : Q) ∈ π '' V := ⟨1,h1,map_one π⟩
  filter_upwards [(ho V hVo).mem_nhds hπ] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact hV hx

section Paths

variable {P H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group H] {U : Set P} {b : P → H}

private def LocalLaw (U : Set P) (b : P → H) : Prop :=
  ∀ x y, x ∈ U → y ∈ U → x*y ∈ U → b (x*y) = b x * b y

private def Follows (b : P → H) (c : unitInterval → P) (a : unitInterval → H) : Prop :=
  ∀ t, ∀ᶠ s in 𝓝 t, a s = a t * b ((c t)⁻¹ * c s)

private def Ends (b : P → H) (c : unitInterval → P) (y : H) : Prop :=
  ∃ a : unitInterval → H, a 0 = 1 ∧ a 1 = y ∧ Follows b c a

private def Reach (b : P → H) (x : P) (y : H) : Prop :=
  ∃ c : unitInterval → P, Continuous c ∧ c 0 = 1 ∧ c 1 = x ∧ Ends b c y

private def Move (b : P → H) (x : P) (y : H) : Prop :=
  ∀ z w, Reach b z w ↔ Reach b (z*x) (w*y)

private theorem stays {c : unitInterval → P} (hc : Continuous c) (h0 : c 0 = 1)
    (t : unitInterval) : c t ∈ connectedComponent (1 : P) := by
  have h : (1 : P) ∈ Set.range c := ⟨0,h0⟩
  exact (isPreconnected_range hc).subset_connectedComponent h ⟨t,rfl⟩

private theorem triangle (hm : LocalLaw U b) (x y z : P)
    (hxy : x⁻¹*y ∈ U) (hyz : y⁻¹*z ∈ U) (hxz : x⁻¹*z ∈ U) :
    b (x⁻¹*y) * b (y⁻¹*z) = b (x⁻¹*z) := by
  have e : (x⁻¹*y)*(y⁻¹*z) = x⁻¹*z := by rw [mul_assoc,mul_inv_cancel_left]
  rw [← hm _ _ hxy hyz (by rw [e]; exact hxz),e]

/-- Transport along the short sides of a pointwise small quadrilateral. -/
private theorem transport (ho : IsOpen U) (hu : (1 : P) ∈ U) (hm : LocalLaw U b)
    {c d : unitInterval → P} (hc : Continuous c) (hd : Continuous d)
    (close : ∀ t, (c t)⁻¹ * d t ∈ U) {a : unitInterval → H} (ha : Follows b c a) :
    Follows b d (fun t => a t * b ((c t)⁻¹ * d t)) := by
  intro t
  have tcd : Continuous (fun s => (c t)⁻¹ * d s) := continuous_const.mul hd
  filter_upwards [ha t, (increment hc t) (ho.mem_nhds hu),
    (increment hd t) (ho.mem_nhds hu), (tcd.tendsto t) (ho.mem_nhds (close t))]
    with s hs hcs hds hts
  have e₁ := triangle hm (c t) (c s) (d s) hcs (close s) hts
  have e₂ := triangle hm (c t) (d t) (d s) (close t) hds hts
  rw [hs,mul_assoc,mul_assoc,e₁,e₂]

private theorem transportEnd (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) {c d : unitInterval → P}
    (hc : Continuous c) (hd : Continuous d) (close : ∀ t, (c t)⁻¹ * d t ∈ U)
    (h0 : c 0 = d 0) (h1 : c 1 = d 1) {y : H} : Ends b c y → Ends b d y := by
  rintro ⟨a,ha₀,ha₁,ha⟩
  refine ⟨fun t => a t * b ((c t)⁻¹ * d t),?_,?_,transport ho hu hm hc hd close ha⟩
  · simp only [h0,inv_mul_cancel,hb,ha₀,one_mul]
  · simp only [h1,inv_mul_cancel,hb,ha₁,mul_one]

private theorem closeRows (ho : IsOpen U) (hu : (1 : P) ∈ U)
    {w : unitInterval × unitInterval → P} (hw : Continuous w) (s : unitInterval) :
    ∀ᶠ r in 𝓝 s, (∀ t, (w (s,t))⁻¹ * w (r,t) ∈ U) ∧
      (∀ t, (w (r,t))⁻¹ * w (s,t) ∈ U) := by
  let v := fun p : unitInterval × unitInterval => w (s,p.2)
  let V := (fun p => (v p)⁻¹ * w p) ⁻¹' U ∩ (fun p => (w p)⁻¹ * v p) ⁻¹' U
  have hv : Continuous v := hw.comp (continuous_const.prodMk continuous_snd)
  have hV : IsOpen V :=
    (ho.preimage (hv.inv.mul hw)).inter (ho.preimage (hw.inv.mul hv))
  have hc : IsClosed (Prod.fst '' (Vᶜ)) :=
    (hV.isClosed_compl.isCompact.image continuous_fst).isClosed
  have ns : s ∈ (Prod.fst '' (Vᶜ))ᶜ := by
    rintro ⟨⟨r,t⟩,ht,hr⟩
    change r = s at hr
    subst r
    apply ht
    change (w (s,t))⁻¹ * w (s,t) ∈ U ∧ (w (s,t))⁻¹ * w (s,t) ∈ U
    rw [inv_mul_cancel]
    exact ⟨hu,hu⟩
  filter_upwards [hc.isOpen_compl.mem_nhds ns] with r hr
  have mem (t : unitInterval) : (r,t) ∈ V := by
    by_contra h
    exact hr ⟨(r,t),h,rfl⟩
  exact ⟨fun t => (mem t).1,fun t => (mem t).2⟩

private theorem killLoop (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) (L : Subgroup P)
    (hπ : OntoFundamentalGroup L) (f : L →* H)
    (hf : ∀ᶠ x in 𝓝 (1 : L), b (L.subtype x) = f x)
    {y : H} (h : Reach b 1 y) : y = 1 := by
  obtain ⟨c,hc,hc0,hc1,he⟩ := h
  obtain ⟨d,hd,hd0,hd1,w,hw,_,wl,wr,w0,w1⟩ := hπ c hc hc0 hc1 (stays hc hc0)
  let row := fun s t => w (s,t)
  have cr (s : unitInterval) : Continuous (row s) :=
    hw.comp (continuous_const.prodMk continuous_id)
  have start : Ends b (row 0) y := by
    rw [show row 0 = c from funext wl]
    exact he
  have all : ∀ s, Ends b (row s) y := by
    refine spread (fun s => Ends b (row s) y) 0 start ?_
    intro s
    filter_upwards [closeRows ho hu hw s] with r hr
    constructor
    · exact transportEnd ho hu hb hm (cr r) (cr s) hr.2
        ((w0 r).trans (w0 s).symm) ((w1 r).trans (w1 s).symm)
    · exact transportEnd ho hu hb hm (cr s) (cr r) hr.1
        ((w0 s).trans (w0 r).symm) ((w1 s).trans (w1 r).symm)
  have fin := all 1
  rw [show row 1 = (fun t => L.subtype (d t)) from funext wr] at fin
  obtain ⟨a,ha0,ha1,ha⟩ := fin
  have eq : ∀ t, a t = f (d t) := by
    refine spread (fun t => a t = f (d t)) 0 (by rw [ha0,hd0,map_one]) ?_
    intro t
    filter_upwards [ha t,(increment hd t).eventually hf] with s hs hs'
    have e : b ((L.subtype (d t))⁻¹ * L.subtype (d s)) = (f (d t))⁻¹ * f (d s) := by
      simpa only [map_mul,map_inv] using hs'
    have es : f (d s) = f (d t) * b ((L.subtype (d t))⁻¹ * L.subtype (d s)) := by
      rw [e,mul_inv_cancel_left]
    constructor
    · intro h'
      exact mul_right_cancel (hs.symm.trans (h'.trans es))
    · intro h'
      exact hs.trans ((congrArg (fun z => z * b ((L.subtype (d t))⁻¹ *
        L.subtype (d s))) h').trans es.symm)
  exact ha1.symm.trans ((eq 1).trans (by rw [hd1,map_one]))

private theorem shortPaths (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E P] (ho : IsOpen U) (hu : (1 : P) ∈ U) :
    ∀ᶠ g in 𝓝 (1 : P), ∃ d : unitInterval → P,
      Continuous d ∧ d 0 = 1 ∧ d 1 = g ∧ ∀ t, d t ∈ U := by
  let e := chartAt E (1 : P)
  have he : (1 : P) ∈ e.source := mem_chart_source E _
  have nh : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e 1) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((backAt e he) (ho.mem_nhds hu))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp nh
  filter_upwards [e.open_source.mem_nhds he,
    (e.continuousAt he) (Metric.ball_mem_nhds (e 1) hr)] with g hg hrg
  let line := fun t : unitInterval => (1 - (t : ℝ)) • e 1 + (t : ℝ) • e g
  have ct : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have cl : Continuous line :=
    ((continuous_const.sub ct).smul continuous_const).add (ct.smul continuous_const)
  have hl (t : unitInterval) : line t ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hr'
    exact (convex_ball (e 1) r) (Metric.mem_ball_self hr) hrg
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  refine ⟨fun t => e.symm (line t),?_,?_,?_,fun t => (hl t).2⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact (e.symm.continuousAt (hl t).1).comp cl.continuousAt
  · change e.symm ((1 - (0 : ℝ)) • e 1 + (0 : ℝ) • e g) = 1
    rw [sub_zero,one_smul,zero_smul,add_zero,e.left_inv he]
  · change e.symm ((1 - (1 : ℝ)) • e 1 + (1 : ℝ) • e g) = g
    rw [sub_self,zero_smul,one_smul,zero_add,e.left_inv hg]

private theorem appendSmall (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) {x g : P} {y : H}
    (h : Reach b x y) (d : unitInterval → P) (hd : Continuous d)
    (hd0 : d 0 = 1) (hd1 : d 1 = g) (hdU : ∀ t, d t ∈ U) :
    Reach b (x*g) (y*b g) := by
  obtain ⟨c,hc,hc0,hc1,a,ha0,ha1,ha⟩ := h
  let q := fun t => c t * d t
  have cq : Continuous q := hc.mul hd
  have close (t : unitInterval) : (c t)⁻¹ * q t ∈ U := by
    simpa only [q,inv_mul_cancel_left] using hdU t
  refine ⟨q,cq,by simp only [q,hc0,hd0,one_mul],by simp only [q,hc1,hd1],
    fun t => a t * b ((c t)⁻¹ * q t),?_,?_,transport ho hu hm hc cq close ha⟩
  · simp only [q,inv_mul_cancel_left,ha0,hd0,hb,one_mul]
  · simp only [q,inv_mul_cancel_left,ha1,hd1]

private theorem smallMoves (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E P] (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) :
    ∀ᶠ g in 𝓝 (1 : P), Move b g (b g) := by
  have paths := shortPaths E ho hu
  have ti : Tendsto (fun g : P => g⁻¹) (𝓝 (1 : P)) (𝓝 (1 : P)) :=
    tendValue (continuous_id.inv.continuousAt) inv_one
  filter_upwards [paths,ti.eventually paths] with g hg hi
  obtain ⟨d,hd,hd0,hd1,hdu⟩ := hg
  obtain ⟨c,hc,hc0,hc1,hcu⟩ := hi
  have gs : g ∈ U := by rw [← hd1]; exact hdu 1
  have gi : g⁻¹ ∈ U := by rw [← hc1]; exact hcu 1
  have cancel : b g * b g⁻¹ = 1 := by
    rw [← hm _ _ gs gi (by rw [mul_inv_cancel]; exact hu),mul_inv_cancel,hb]
  intro x y
  constructor
  · intro h
    exact appendSmall ho hu hb hm h d hd hd0 hd1 hdu
  · intro h
    have z := appendSmall ho hu hb hm h c hc hc0 hc1 hcu
    simpa only [mul_assoc,mul_inv_cancel,cancel,mul_one] using z

private theorem moveAlong (hn : ∀ᶠ g in 𝓝 (1 : P), Move b g (b g))
    {x : P} {y : H} (h : Reach b x y) : Move b x y := by
  obtain ⟨c,hc,hc0,hc1,a,ha0,ha1,ha⟩ := h
  intro z w
  have all : ∀ t, Reach b (z*c t) (w*a t) ↔ Reach b z w := by
    refine spread (fun t => Reach b (z*c t) (w*a t) ↔ Reach b z w) 0
      (by simp only [hc0,ha0,mul_one,iff_self]) ?_
    intro t
    filter_upwards [(increment hc t).eventually hn,ha t] with s hs he
    have eq : Reach b (z*c t) (w*a t) ↔ Reach b (z*c s) (w*a s) := by
      rw [he]
      simpa only [mul_assoc,mul_inv_cancel_left] using hs (z*c t) (w*a t)
    exact ⟨fun h' => eq.trans h',fun h' => eq.symm.trans h'⟩
  simpa only [hc1,ha1] using (all 1).symm

end Paths

/-- Continue the local product and descend its graph. The kernel condition
is only imposed on the identity component, which contains every lifted path. -/
theorem continueToQuotient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace E P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [ConnectedSpace Q] [Group H] (L : Subgroup P) [ConnectedSpace L]
    (hπ : OntoFundamentalGroup L) (π : P →* Q) (op : IsOpenMap π)
    (f : L →* H) (ker : ∀ x : P, x ∈ connectedComponent (1 : P) → π x = 1 →
      ∃ l : L, L.subtype l = x ∧ f l = 1)
    {U : Set P} {b : P → H} (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (hb : b 1 = 1) (hm : ∀ x y, x ∈ U → y ∈ U → x*y ∈ U → b (x*y) = b x * b y)
    (hf : ∀ᶠ x in 𝓝 (1 : L), b (L.subtype x) = f x) :
    ∃ g : Q →* H, (fun x => g (π x)) =ᶠ[𝓝 (1 : P)] b ∧
      ∀ l : L, g (π (L.subtype l)) = f l := by
  have hn := smallMoves E ho hu hb hm
  have one : Reach b 1 1 := by
    refine ⟨fun _ => 1,continuous_const,rfl,rfl,fun _ => 1,rfl,rfl,?_⟩
    intro t
    exact Eventually.of_forall fun _ => by simp only [inv_one,one_mul,hb]
  have mul {x z : P} {y w : H} (h : Reach b x y) (k : Reach b z w) :
      Reach b (x*z) (y*w) := (moveAlong hn k x y).mp h
  have inv {x : P} {y : H} (h : Reach b x y) : Reach b x⁻¹ y⁻¹ := by
    apply (moveAlong hn h x⁻¹ y⁻¹).mpr
    rw [inv_mul_cancel,inv_mul_cancel]
    exact one
  have real : ∀ l : L, Reach b (L.subtype l) (f l) := by
    refine spread (fun l : L => Reach b (L.subtype l) (f l)) 1 ?_ ?_
    · rw [map_one,map_one]
      exact one
    · intro l
      have tj : Tendsto (L.subtype : L → P) (𝓝 1) (𝓝 1) :=
        (show Continuous (L.subtype : L → P) from continuous_subtype_val).tendsto 1
      have tl : Tendsto (fun m : L => l⁻¹ * m) (𝓝 l) (𝓝 (1 : L)) :=
        increment continuous_id l
      filter_upwards [tl.eventually (tj.eventually hn),tl.eventually hf] with m hm' he
      have e := hm' (L.subtype l) (f l)
      rw [he,← map_mul L.subtype,← map_mul f,mul_inv_cancel_left] at e
      exact e.symm
  let R := fun q : Q => fun y : H => ∃ x : P, π x = q ∧ Reach b x y
  have r1 : R 1 1 := ⟨1,map_one π,one⟩
  have rm {q r : Q} {y w : H} (h : R q y) (k : R r w) : R (q*r) (y*w) := by
    obtain ⟨x,hx,hy⟩ := h
    obtain ⟨z,hz,hw⟩ := k
    exact ⟨x*z,by rw [map_mul,hx,hz],mul hy hw⟩
  have ri {q : Q} {y : H} (h : R q y) : R q⁻¹ y⁻¹ := by
    obtain ⟨x,hx,hy⟩ := h
    exact ⟨x⁻¹,by rw [map_inv,hx],inv hy⟩
  have rk {y : H} (h : R 1 y) : y = 1 := by
    obtain ⟨x,hx,hr⟩ := h
    have cx : x ∈ connectedComponent (1 : P) := by
      obtain ⟨c,hc,hc0,hc1,_⟩ := hr
      rw [← hc1]
      exact stays hc hc0 1
    obtain ⟨l,hl,hl1⟩ := ker x cx hx
    have rl : Reach b x 1 := by
      rw [← hl,← hl1]
      exact real l
    have loop : Reach b 1 y := by
      simpa only [mul_inv_cancel,inv_one,mul_one] using mul hr (inv rl)
    exact killLoop ho hu hb hm L hπ f hf loop
  have single {q : Q} {y z : H} (h : R q y) (k : R q z) : y = z := by
    have t : R 1 (y*z⁻¹) := by simpa only [mul_inv_cancel] using rm h (ri k)
    calc
      y = y*z⁻¹*z := by rw [mul_assoc,inv_mul_cancel,mul_one]
      _ = z := by rw [rk t,one_mul]
  have small : ∀ᶠ x in 𝓝 (1 : P), R (π x) (b x) := by
    filter_upwards [hn] with x hx
    refine ⟨x,rfl,?_⟩
    simpa only [one_mul] using (hx 1 1).mp one
  have onQ : ∀ᶠ q in 𝓝 (1 : Q), ∃ y, R q y :=
    openNear π op (fun q => ∃ y, R q y) (small.mono fun x hx => ⟨b x,hx⟩)
  have all : ∀ q, ∃ y, R q y := by
    refine generatedByNeighborhood (fun q => ∃ y, R q y) ⟨1,r1⟩ onQ ?_ ?_
    · rintro x z ⟨y,hy⟩ ⟨w,hw⟩
      exact ⟨y*w,rm hy hw⟩
    · rintro x ⟨y,hy⟩
      exact ⟨y⁻¹,ri hy⟩
  let g := fun q => (all q).choose
  have hg (q : Q) : R q (g q) := (all q).choose_spec
  let G : Q →* H :=
    { toFun := g
      map_one' := single (hg 1) r1
      map_mul' := fun x z => single (hg (x*z)) (rm (hg x) (hg z)) }
  refine ⟨G,?_,?_⟩
  · filter_upwards [small] with x hx
    exact single (hg (π x)) hx
  · intro l
    exact single (hg (π (L.subtype l))) ⟨L.subtype l,rfl,real l⟩

end ComplexFiberBundle.Algebra.LieGroups.CentralExtension

end
