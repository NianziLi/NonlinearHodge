import ComplexFiberBundle.Topology.Surfaces.SurfaceSingleDisk

noncomputable section
open Set Metric
open scoped unitInterval Classical
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "𝕋" => sphere (0:ℂ) 1

private def axis (t : I) : ℝ := 2*t.val - 1

private lemma axis_injective : Function.Injective axis := by
  intro s t h
  apply Subtype.ext
  unfold axis at h
  linarith

private lemma axis_onto {r : ℝ} (h : |r| ≤ 1) : ∃ t, axis t = r := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  refine ⟨⟨(r+1)/2,by constructor <;> linarith⟩,?_⟩
  change 2 * ((r+1)/2) - 1 = r
  ring

private lemma join_sides (a b : I → RoundDisk) (ha : Continuous a) (hb : Continuous b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ca : ∀ t, (a t).val ∈ 𝕋) (cb : ∀ t, (b t).val ∈ 𝕋) (he : a 1 = b 0)
    (hm : ∀ s t, a s = b t → s = 1 ∧ t = 0) :
    ∃ c : I → RoundDisk, Continuous c ∧ Function.Injective c ∧ (∀ t, (c t).val ∈ 𝕋) ∧
      (∀ s, ∃ t, c t = a s ∧ axis t = s.val - 1) ∧
      (∀ s, ∃ t, c t = b s ∧ axis t = s.val) := by
  let p : Path (a 0) (a 1) := ⟨⟨a,ha⟩,rfl,rfl⟩
  let q : Path (a 1) (b 1) := ⟨⟨b,hb⟩,he.symm,rfl⟩
  let c := p.trans q
  have hc (t : I) : (∃ s, c t = a s ∧ axis t = s.val - 1) ∨
      (∃ s, c t = b s ∧ axis t = s.val) := by
    unfold c
    rw [Path.trans_apply]
    split
    · exact .inl ⟨_,rfl,rfl⟩
    · exact .inr ⟨_,rfl,rfl⟩
  have u (s t : I) (h : c t = a s) : axis t = s.val - 1 := by
    rcases hc t with ⟨v,hv,heq⟩|⟨v,hv,heq⟩
    · rwa [ia (hv.symm.trans h)] at heq
    obtain ⟨rfl,rfl⟩ := hm s v (h.symm.trans hv)
    simpa using heq
  have v (s t : I) (h : c t = b s) : axis t = s.val := by
    rcases hc t with ⟨w,hw,heq⟩|⟨w,hw,heq⟩
    · obtain ⟨rfl,rfl⟩ := hm w s (hw.symm.trans h)
      simpa using heq
    · rwa [ib (hw.symm.trans h)] at heq
  refine ⟨c,c.continuous,?_,?_,?_,?_⟩
  · intro s t h
    apply axis_injective
    rcases hc s with ⟨w,hw,heq⟩|⟨w,hw,heq⟩
    · exact heq.trans (u w t (h.symm.trans hw)).symm
    · exact heq.trans (v w t (h.symm.trans hw)).symm
  · intro t
    rcases hc t with ⟨w,hw,_⟩|⟨w,hw,_⟩
    · rw [hw]; exact ca w
    · rw [hw]; exact cb w
  · intro s
    have h : a s ∈ range c := by
      rw [show range c = range p ∪ range q from Path.trans_range p q]
      exact Or.inl ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := h
    exact ⟨t,ht,u s t ht⟩
  · intro s
    have h : b s ∈ range c := by
      rw [show range c = range p ∪ range q from Path.trans_range p q]
      exact Or.inr ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := h
    exact ⟨t,ht,v s t ht⟩

private def diameter (t : I) : ℂ := ↑(axis t)
private def upperArc (t : I) : ℂ :=
  diameter t + ↑(Real.sqrt (1 - (axis t)^2)) * Complex.I

private lemma axis_bound (t : I) : |axis t| ≤ 1 := by
  unfold axis
  exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

private lemma upper_re (t : I) : (upperArc t).re = axis t := by
  simp [upperArc,diameter]

private lemma upper_im (t : I) : (upperArc t).im = Real.sqrt (1-(axis t)^2) := by
  simp [upperArc,diameter]

private lemma upper_circle (t : I) : upperArc t ∈ 𝕋 := by
  have hz : 0 ≤ 1 - (axis t)^2 := by
    nlinarith [axis_bound t,sq_abs (axis t),abs_nonneg (axis t)]
  rw [mem_sphere_zero_iff_norm]
  have h : ‖upperArc t‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,upper_re,upper_im,← sq,← sq,Real.sq_sqrt hz]
    ring
  nlinarith [norm_nonneg (upperArc t)]

private lemma cap_meet (s t : I) : diameter s = upperArc t ↔
    s = t ∧ s.val ∈ ({0,1} : Set ℝ) := by
  constructor
  · intro h
    refine ⟨axis_injective ((congrArg Complex.re h).trans (upper_re t)),?_⟩
    have H := upper_circle t
    rw [← h,mem_sphere_zero_iff_norm,diameter,Complex.norm_real,Real.norm_eq_abs] at H
    change s.val = 0 ∨ s.val = 1
    rcases le_total 0 (axis s) with h₀|h₀
    · rw [abs_of_nonneg h₀] at H
      right; unfold axis at H; linarith
    · rw [abs_of_nonpos h₀] at H
      left; unfold axis at H; linarith
  · rintro ⟨rfl,h⟩
    change s.val = 0 ∨ s.val = 1 at h
    rcases h with h|h <;> norm_num [upperArc,axis,h]

private lemma cap_param (z : ℂ) : z ∈ frontier (halfDisk 1) ↔
    z ∈ range diameter ∪ range upperArc := by
  rw [(halfDisk_props 1 (by norm_num)).2.2.2]
  constructor
  · rintro ⟨⟨hz,hi⟩,he⟩
    have hi' : 0 ≤ z.im := by simpa using (show 0 ≤ 1*z.im from hi)
    obtain ⟨t,ht⟩ := axis_onto (z.abs_re_le_norm.trans (mem_closedBall_zero_iff.mp hz))
    rcases he with h|h
    · have H : z.re^2 + z.im^2 = 1 := by
        rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,mem_sphere_zero_iff_norm.mp h,one_pow]
      refine Or.inr ⟨t,Complex.ext ((upper_re _).trans ht) ?_⟩
      rw [upper_im,ht,show 1-z.re^2 = z.im^2 by linarith,Real.sqrt_sq hi']
    · exact Or.inl ⟨t,Complex.ext ht h.symm⟩
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · refine ⟨⟨?_,by change 0 ≤ 1*(0:ℝ); simp⟩,Or.inr rfl⟩
      rw [mem_closedBall_zero_iff,diameter,Complex.norm_real,Real.norm_eq_abs]
      exact axis_bound t
    · refine ⟨⟨sphere_subset_closedBall (upper_circle t),?_⟩,Or.inl (upper_circle t)⟩
      change 0 ≤ 1*(upperArc t).im
      rw [one_mul,upper_im]
      exact Real.sqrt_nonneg _

/-- The two compact arcs on each boundary have precisely the same parameter
identifications.  Descend the map of their disjoint parametrizing intervals. -/
private lemma cap_equivalence (c : I → RoundDisk) (hc : Continuous c)
    (ic : Function.Injective c) (cc : ∀ t, (c t).val ∈ 𝕋) :
    ∃ h : ↥(𝕋) ≃ₜ ↥(frontier (halfDisk 1)), ∀ t, (h ⟨(c t).val,cc t⟩).val = diameter t := by
  let u := fun t => (c t).val
  have hu : Continuous u := hc.subtype_val
  have iu : Function.Injective u := Subtype.val_injective.comp ic
  obtain ⟨d,hd,id',cd,d₀,d₁,hcov,hmeet⟩ := circle_complement_arc u hu iu cc
  have hm (s t) : u s = d t ↔ diameter s = upperArc t := by
    rw [cap_meet]
    refine ⟨hmeet s t,?_⟩
    rintro ⟨rfl,h⟩
    change s.val = 0 ∨ s.val = 1 at h
    rcases h with h|h
    · rw [show s = 0 from Subtype.ext h]; exact d₀.symm
    · rw [show s = 1 from Subtype.ext h]; exact d₁.symm
  have ic₁ : Function.Injective diameter :=
    fun _ _ h => axis_injective (congrArg Complex.re h)
  have ic₂ : Function.Injective upperArc :=
    fun s t h => axis_injective ((upper_re s).symm.trans ((congrArg Complex.re h).trans (upper_re t)))
  let f : I ⊕ I → ↥(𝕋) := fun p => ⟨Sum.elim u d p,by
    cases p with
    | inl s => exact cc s
    | inr t => exact cd t⟩
  let g : I ⊕ I → ↥(frontier (halfDisk 1)) := fun p => ⟨Sum.elim diameter upperArc p,by
    rw [cap_param]
    cases p with
    | inl s => exact Or.inl ⟨s,rfl⟩
    | inr t => exact Or.inr ⟨t,rfl⟩⟩
  have cf : Continuous f := (hu.sumElim hd).subtype_mk _
  have c₁ : Continuous diameter := by unfold diameter axis; fun_prop
  have c₂ : Continuous upperArc := by unfold upperArc axis; fun_prop
  have cg : Continuous g := (c₁.sumElim c₂).subtype_mk _
  have sf : Function.Surjective f := by
    rintro ⟨z,hz⟩
    rw [hcov] at hz
    rcases hz with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ⟨Sum.inl t,rfl⟩
    · exact ⟨Sum.inr t,rfl⟩
  have sg : Function.Surjective g := by
    rintro ⟨z,hz⟩
    rcases (cap_param z).mp hz with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ⟨Sum.inl t,rfl⟩
    · exact ⟨Sum.inr t,rfl⟩
  have he (x y) : f x = f y ↔ g x = g y := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    cases x with
    | inl s =>
      cases y with
      | inl t => exact iu.eq_iff.trans ic₁.eq_iff.symm
      | inr t => exact hm s t
    | inr s =>
      cases y with
      | inl t => exact eq_comm.trans ((hm t s).trans eq_comm)
      | inr t => exact id'.eq_iff.trans ic₂.eq_iff.symm
  choose k hk using fun z => sf z
  have efe : (g ∘ k) ∘ f = g := funext fun z => (he _ _).mp (hk (f z))
  have hf : Continuous (g ∘ k) :=
    (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr (by rw [efe]; exact cg)
  have hb : Function.Bijective (g ∘ k) := by
    constructor
    · intro x y h
      exact (hk x).symm.trans (((he _ _).mpr h).trans (hk y))
    · intro z
      obtain ⟨w,rfl⟩ := sg z
      exact ⟨f w,congrFun efe w⟩
  let e := Equiv.ofBijective (g ∘ k) hb
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf,
    fun t => congrArg Subtype.val (congrFun efe (Sum.inl t))⟩

/-- A boundary parametrization of the adjacent pair, now with the common
endpoint at zero and the two outside endpoints at minus and plus one. -/
private lemma straighten_sides (a b : I → RoundDisk) (ha : Continuous a) (hb : Continuous b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ca : ∀ t, (a t).val ∈ 𝕋) (cb : ∀ t, (b t).val ∈ 𝕋) (he : a 1 = b 0)
    (hm : ∀ s t, a s = b t → s = 1 ∧ t = 0) :
    ∃ f : RoundDisk → ℂ, Continuous f ∧ Function.Injective f ∧ range f = halfDisk 1 ∧
      (∀ s, f (a s) = ↑(s.val - 1)) ∧ (∀ t, f (b t) = ↑t.val) ∧
      ∀ x, f x ∈ frontier (halfDisk 1) ↔ x.val ∈ 𝕋 := by
  obtain ⟨c,hc,ic,cc,ha',hb'⟩ := join_sides a b ha hb ia ib ca cb he hm
  obtain ⟨h,hh⟩ := cap_equivalence c hc ic cc
  obtain ⟨hco,hk,hi,_⟩ := halfDisk_props 1 (by norm_num)
  obtain ⟨f,hf,hif,hr,hfx⟩ := extend_convex_boundary hco hk hi h
  have hfc (t) : f (c t) = (axis t : ℂ) := (hfx _ (cc t)).trans (hh t)
  refine ⟨f,hf,hif,hr,?_,?_,?_⟩
  · intro s
    obtain ⟨t,ht,ht'⟩ := ha' s
    rw [← ht,hfc,ht']
  · intro s
    obtain ⟨t,ht,ht'⟩ := hb' s
    rw [← ht,hfc,ht']
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := h.surjective ⟨f x,hx⟩
      let y' : RoundDisk := ⟨y.val,sphere_subset_closedBall y.property⟩
      have hxy : y' = x := hif ((hfx y' y.property).trans (congrArg Subtype.val hy))
      exact hxy ▸ (show y'.val ∈ 𝕋 from y.property)
    · intro hx
      rw [hfx x hx]
      exact (h _).property

/-- The square map restricted to the upper half-disk covers the closed disk. -/
private lemma upper_root (z : RoundDisk) : ∃ w ∈ halfDisk 1, w ^ 2 = z.val := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z.val zero_lt_two
  have h : ‖w‖ ^ 2 ≤ 1 := by
    rw [← norm_pow,hw]
    exact mem_closedBall_zero_iff.mp z.property
  have hw' : ‖w‖ ≤ 1 := by nlinarith
  rcases le_total 0 w.im with hi|hi
  · exact ⟨w,⟨mem_closedBall_zero_iff.mpr hw',by change 0 ≤ 1 * w.im; simpa using hi⟩,hw⟩
  · refine ⟨-w,⟨?_,?_⟩,by rwa [neg_sq]⟩
    · rw [mem_closedBall_zero_iff,norm_neg]
      exact hw'
    · change 0 ≤ 1 * (-w).im
      simpa using hi

/-- Folding two consecutive, oppositely identified sides into the disk.
The folding has precisely the prescribed fibers and the two outside
endpoints (which become a single point) remain on the outer circle. -/
theorem collapse_pair (a b : I → RoundDisk) (ha : Continuous a) (hb : Continuous b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ca : ∀ t, (a t).val ∈ 𝕋) (cb : ∀ t, (b t).val ∈ 𝕋) (he : a 1 = b 0)
    (hm : ∀ s t, a s = b t → s = 1 ∧ t = 0) :
    ∃ q : RoundDisk → RoundDisk, Continuous q ∧ Function.Surjective q ∧
      (∀ x y, q x = q y ↔ x = y ∨ (∃ s, x = a s ∧ y = b (σ s)) ∨
        (∃ s, y = a s ∧ x = b (σ s))) ∧
      (∀ x, (q x).val ∈ 𝕋 ↔ x.val ∈ 𝕋 ∧ (∀ t, a t = x → t = 0) ∧
        (∀ t, b t = x → t = 1)) := by
  obtain ⟨f,hf,hif,hr,fa,fb,hfront⟩ := straighten_sides a b ha hb ia ib ca cb he hm
  have hfmem (x) : f x ∈ halfDisk 1 := hr ▸ mem_range_self x
  have hnorm (x) : ‖f x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfmem x).1
  have him (x) : 0 ≤ (f x).im := by simpa using (show 0 ≤ 1 * (f x).im from (hfmem x).2)
  have hleft (x) (hx : (f x).im = 0) (hl : (f x).re ≤ 0) : ∃ s, x = a s := by
    have h := (abs_le.mp ((f x).abs_re_le_norm.trans (hnorm x))).1
    let s : I := ⟨(f x).re+1,by constructor <;> linarith⟩
    refine ⟨s,hif ?_⟩
    rw [fa]
    exact Complex.ext (by change (f x).re = (f x).re + 1 - 1; ring) hx
  have hright (x) (hx : (f x).im = 0) (hl : 0 ≤ (f x).re) : ∃ t, x = b t := by
    let t : I := ⟨(f x).re,hl,(f x).re_le_norm.trans (hnorm x)⟩
    exact ⟨t,hif (by rw [fb]; exact Complex.ext rfl hx)⟩
  have hpair (s) : f (a s) = -f (b (σ s)) := by
    rw [fa,fb,unitInterval.coe_symm_eq]
    push_cast
    ring
  have hneg (x y) (h : f x = -f y) (hl : (f x).re ≤ 0) : ∃ s, x = a s ∧ y = b (σ s) := by
    have hx : (f x).im = 0 := by
      have hi := congrArg Complex.im h
      rw [Complex.neg_im] at hi
      linarith [him x,him y]
    obtain ⟨s,rfl⟩ := hleft x hx hl
    exact ⟨s,rfl,hif (neg_injective (h.symm.trans (hpair s)))⟩
  let q : RoundDisk → RoundDisk := fun x => ⟨f x ^ 2,by
    rw [mem_closedBall_zero_iff,norm_pow]
    nlinarith [norm_nonneg (f x),hnorm x]⟩
  refine ⟨q,(hf.pow 2).subtype_mk _,?_,?_,?_⟩
  · intro z
    obtain ⟨w,hw,heq⟩ := upper_root z
    rw [← hr] at hw
    obtain ⟨x,rfl⟩ := hw
    exact ⟨x,Subtype.ext heq⟩
  · intro x y
    rw [Subtype.ext_iff]
    change f x ^ 2 = f y ^ 2 ↔ _
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h|h)
      · exact Or.inl (hif h)
      right
      rcases le_total (f x).re 0 with hl|hl
      · exact Or.inl (hneg x y h hl)
      · rw [h,Complex.neg_re] at hl
        exact Or.inr (hneg y x (by rw [h,neg_neg]) (by linarith))
    · rintro (rfl|⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (hpair s)
      · exact Or.inr (by rw [hpair,neg_neg])
  · intro x
    change f x ^ 2 ∈ 𝕋 ↔ _
    have hs : f x ^ 2 ∈ 𝕋 ↔ f x ∈ 𝕋 := by
      rw [mem_sphere_zero_iff_norm,norm_pow,mem_sphere_zero_iff_norm]
      exact ⟨fun h => by nlinarith [norm_nonneg (f x)],fun h => by rw [h,one_pow]⟩
    rw [hs,← hfront,(halfDisk_props 1 (by norm_num)).2.2.2]
    constructor
    · intro h
      refine ⟨⟨hfmem x,Or.inl h⟩,?_,?_⟩
      · rintro t rfl
        rw [fa,mem_sphere_zero_iff_norm,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr t.property.2)] at h
        exact Subtype.ext (show t.val = 0 by linarith)
      · rintro t rfl
        rw [fb,mem_sphere_zero_iff_norm,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg t.property.1] at h
        exact Subtype.ext h
    · rintro ⟨⟨_,h|h⟩,ha₀,hb₁⟩
      · exact h
      rcases le_total (f x).re 0 with hl|hl
      · obtain ⟨s,rfl⟩ := hleft x h hl
        rw [fa,ha₀ s rfl,mem_sphere_zero_iff_norm]
        norm_num
      · obtain ⟨s,rfl⟩ := hright x h hl
        rw [fb,hb₁ s rfl,mem_sphere_zero_iff_norm]
        norm_num

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
