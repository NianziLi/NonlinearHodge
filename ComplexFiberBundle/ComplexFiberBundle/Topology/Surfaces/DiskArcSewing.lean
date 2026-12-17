import ComplexFiberBundle.Topology.Surfaces.CircleComplementArc
import ComplexFiberBundle.Topology.Surfaces.DiskRadialExtension

noncomputable section
open Metric Set

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- The closed half of the unit disk selected by the sign of ε. -/
def halfDisk (ε : ℝ) : Set ℂ :=
  closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ ε * z.im}

/-- Each closed half-disk has boundary consisting of its circular arc
and the common real diameter. -/
theorem halfDisk_props (ε : ℝ) (he : ε ^ 2 = 1) :
    Convex ℝ (halfDisk ε) ∧ IsCompact (halfDisk ε) ∧
      (interior (halfDisk ε)).Nonempty ∧
      ∀ z : ℂ, z ∈ frontier (halfDisk ε) ↔
        z ∈ halfDisk ε ∧ (z ∈ sphere (0 : ℂ) 1 ∨ z.im = 0) := by
  let L : ℂ →L[ℝ] ℝ := ε • Complex.imCLM
  have hs : Function.Surjective L := by
    intro t
    refine ⟨⟨0,ε*t⟩,?_⟩
    change ε * (ε * t) = t
    rw [← mul_assoc,← sq,he,one_mul]
  have ha : |ε| = 1 := by
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> norm_num
  have hn : ε ≠ 0 := by
    intro h
    simp [h] at he
  have hD : halfDisk ε = closedBall (0 : ℂ) 1 ∩ L ⁻¹' Ici 0 := rfl
  have hc : IsClosed (L ⁻¹' Ici 0) := isClosed_Ici.preimage L.continuous
  have hi : interior (halfDisk ε) = ball (0 : ℂ) 1 ∩ L ⁻¹' Ioi 0 := by
    rw [hD,interior_inter,interior_closedBall _ one_ne_zero,
      ← (L.isOpenMap hs).preimage_interior_eq_interior_preimage L.continuous,interior_Ici]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hD]
    exact (convex_closedBall (0 : ℂ) 1).inter ((convex_Ici _).linear_preimage L.toLinearMap)
  · rw [hD]
    exact (isCompact_closedBall (0 : ℂ) 1).inter_right hc
  · rw [hi]
    refine ⟨(ε / 2) • Complex.I,?_,?_⟩
    · rw [mem_ball_zero_iff,norm_smul,Complex.norm_I,Real.norm_eq_abs,abs_div,ha]
      norm_num
    · change 0 < ε * ((ε / 2) • Complex.I).im
      rw [Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one,← mul_div_assoc,← sq,he]
      norm_num
  · intro z
    have hclosed : IsClosed (halfDisk ε) := hD.symm ▸ isClosed_closedBall.inter hc
    rw [frontier,hclosed.closure_eq,hi,mem_sdiff,mem_inter_iff,mem_ball,mem_sphere]
    apply and_congr_right
    intro hz
    have hz₁ : dist z 0 ≤ 1 := mem_closedBall.mp hz.1
    have hz₂ : 0 ≤ ε * z.im := hz.2
    change ¬(dist z 0 < 1 ∧ 0 < ε * z.im) ↔ dist z 0 = 1 ∨ z.im = 0
    rw [not_and_or,not_lt,not_lt,show 1 ≤ dist z 0 ↔ dist z 0 = 1 from
      ⟨fun h => le_antisymm hz₁ h,fun h => h.ge⟩]
    exact or_congr Iff.rfl ⟨fun h => (mul_eq_zero.mp (le_antisymm h hz₂)).resolve_left hn,
      fun h => by rw [h,mul_zero]⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end

noncomputable section
open Set Metric Filter
open scoped Topology unitInterval

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
private abbrev Disk₀ := ↥(closedBall (0:ℂ) 1)
local notation "𝕋" => sphere (0:ℂ) 1
private abbrev Segment := ↥(Icc (0:ℝ) 1)

/-- Two compact parametrizations with the same equivalence relation
induce a homeomorphism taking one parametrization to the other. -/
private theorem match_quotients {Z X Y : Type} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : Z → X) (g : Z → Y) (cf : Continuous f) (cg : Continuous g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ h : X ≃ₜ Y, ∀ z, h (f z) = g z := by
  choose u hu using fun x => sf x
  choose v hv using fun y => sg y
  have h₁ : (g ∘ u) ∘ f = g := funext fun z => (he _ _).mp (hu (f z))
  have h₂ : (f ∘ v) ∘ g = f := funext fun z => (he _ _).mpr (hv (g z))
  have hgu : Continuous (g ∘ u) :=
    (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr (by rw [h₁]; exact cg)
  have hfv : Continuous (f ∘ v) :=
    (cg.isClosedMap.isQuotientMap cg sg).continuous_iff.mpr (by rw [h₂]; exact cf)
  let h : X ≃ₜ Y :=
    { toFun := g ∘ u
      invFun := f ∘ v
      left_inv := fun x => (congrFun h₂ (u x)).trans (hu x)
      right_inv := fun y => (congrFun h₁ (v y)).trans (hv y)
      continuous_toFun := hgu
      continuous_invFun := hfv }
  exact ⟨h,fun z => congrFun h₁ z⟩

private def joint (t : Segment) : Prop := t.val ∈ ({0,1} : Set ℝ)

private theorem joint_iff (t : Segment) : joint t ↔ t = 0 ∨ t = 1 := by
  change t.val = 0 ∨ t.val = 1 ↔ t = 0 ∨ t = 1
  rw [Subtype.ext_iff,Subtype.ext_iff]
  rfl

private theorem sum_lands {W : Set ℂ} {a b : Segment → ℂ}
    (he : W = range a ∪ range b) (t : Segment ⊕ Segment) :
    Sum.elim a b t ∈ W := by
  rw [he]
  cases t with
  | inl t => exact Or.inl ⟨t,rfl⟩
  | inr t => exact Or.inr ⟨t,rfl⟩

private theorem sum_onto {W : Set ℂ} {a b : Segment → ℂ}
    (he : W = range a ∪ range b) :
    Function.Surjective (fun t => (⟨Sum.elim a b t,sum_lands he t⟩ : W)) := by
  rintro ⟨z,hz⟩
  rw [he] at hz
  rcases hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact ⟨Sum.inl t,rfl⟩
  · exact ⟨Sum.inr t,rfl⟩

private theorem match_boundaries {A B : Set ℂ} {a b c d : Segment → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ic : Function.Injective c) (id' : Function.Injective d)
    (ca : ∀ t, a t ∈ A)
    (hA : A = range a ∪ range b) (hB : B = range c ∪ range d)
    (h₁ : ∀ s t, a s = b t ↔ s = t ∧ joint s)
    (h₂ : ∀ s t, c s = d t ↔ s = t ∧ joint s) :
    ∃ h : A ≃ₜ B, ∀ t, (h ⟨a t,ca t⟩).val = c t := by
  let f (z : Segment ⊕ Segment) : A := ⟨Sum.elim a b z,sum_lands hA z⟩
  let g (z : Segment ⊕ Segment) : B := ⟨Sum.elim c d z,sum_lands hB z⟩
  have he (x y) : f x = f y ↔ g x = g y := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    cases x with
    | inl s =>
      cases y with
      | inl t => exact ia.eq_iff.trans ic.eq_iff.symm
      | inr t => exact (h₁ s t).trans (h₂ s t).symm
    | inr s =>
      cases y with
      | inl t => exact eq_comm.trans (((h₁ t s).trans (h₂ t s).symm).trans eq_comm)
      | inr t => exact ib.eq_iff.trans id'.eq_iff.symm
  obtain ⟨h,hh⟩ := match_quotients f g ((ha.sumElim hb).subtype_mk _)
    ((hc.sumElim hd).subtype_mk _) (sum_onto hA) (sum_onto hB) he
  exact ⟨h,fun t => congrArg Subtype.val (hh (Sum.inl t))⟩

private def abscissa (t : Segment) : ℝ := 2 * t.val - 1
private def seam (t : Segment) : ℂ := ↑(abscissa t)
private def cap (ε : ℝ) (t : Segment) : ℂ :=
  seam t + ↑(ε * Real.sqrt (1 - (abscissa t)^2)) * Complex.I

private theorem abscissa_injective : Function.Injective abscissa := by
  intro s t h
  apply Subtype.ext
  unfold abscissa at h
  linarith

private theorem abscissa_le (t : Segment) : |abscissa t| ≤ 1 := by
  unfold abscissa
  exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

private theorem abscissa_exists (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    ∃ t, abscissa t = z.re := by
  have h := abs_le.mp (z.abs_re_le_norm.trans (mem_closedBall_zero_iff.mp hz))
  refine ⟨⟨(z.re+1)/2,by constructor <;> linarith⟩,?_⟩
  change 2 * ((z.re+1)/2) - 1 = z.re
  ring

private theorem seam_mem (t : Segment) : seam t ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff,seam,Complex.norm_real,Real.norm_eq_abs]
  exact abscissa_le t

private theorem seam_end (t : Segment) : seam t ∈ 𝕋 ↔ joint t := by
  rw [mem_sphere_zero_iff_norm,seam,Complex.norm_real,Real.norm_eq_abs,joint_iff]
  constructor
  · intro h
    rcases le_total 0 (abscissa t) with h₀|h₀
    · rw [abs_of_nonneg h₀] at h
      right
      apply Subtype.ext
      change t.val = 1
      unfold abscissa at h
      linarith
    · rw [abs_of_nonpos h₀] at h
      left
      apply Subtype.ext
      change t.val = 0
      unfold abscissa at h
      linarith
  · rintro (rfl|rfl)
    · change |2 * (0:ℝ) - 1| = 1
      norm_num
    · change |2 * (1:ℝ) - 1| = 1
      norm_num

private theorem seam_eq {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) (him : z.im = 0) :
    ∃ t, seam t = z := by
  obtain ⟨t,ht⟩ := abscissa_exists z hz
  exact ⟨t,Complex.ext ht him.symm⟩

private theorem cap_re (ε : ℝ) (t : Segment) : (cap ε t).re = abscissa t := by
  simp [cap,seam]
private theorem cap_im (ε : ℝ) (t : Segment) :
    (cap ε t).im = ε * Real.sqrt (1-(abscissa t)^2) := by
  simp [cap,seam]

private theorem cap_circle (ε : ℝ) (he : ε^2 = 1) (t : Segment) :
    cap ε t ∈ 𝕋 ∧ 0 ≤ ε * (cap ε t).im := by
  have hz : 0 ≤ 1 - (abscissa t)^2 := by
    have h := abscissa_le t
    nlinarith [sq_abs (abscissa t),abs_nonneg (abscissa t)]
  constructor
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖cap ε t‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply,cap_re,cap_im,← sq,← sq,
        mul_pow,he,Real.sq_sqrt hz]
      ring
    nlinarith [norm_nonneg (cap ε t)]
  · rw [cap_im,← mul_assoc,← sq,he,one_mul]
    exact Real.sqrt_nonneg _

private theorem cap_exists {ε : ℝ} (he : ε^2 = 1) {z : ℂ}
    (hz : z ∈ 𝕋) (him : 0 ≤ ε * z.im) : ∃ t, cap ε t = z := by
  obtain ⟨t,ht⟩ := abscissa_exists z (sphere_subset_closedBall hz)
  have h : z.re^2 + z.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,mem_sphere_zero_iff_norm.mp hz,one_pow]
  refine ⟨t,Complex.ext ((cap_re _ _).trans ht) ?_⟩
  rw [cap_im,ht,show 1-z.re^2 = (ε*z.im)^2 by rw [mul_pow,he]; linarith,
    Real.sqrt_sq him,← mul_assoc,← sq,he,one_mul]

private theorem seam_cap (ε : ℝ) (he : ε^2 = 1) (s t : Segment) :
    seam s = cap ε t ↔ s = t ∧ joint s := by
  constructor
  · intro h
    have hr : abscissa s = abscissa t := (congrArg Complex.re h).trans (cap_re _ _)
    exact ⟨abscissa_injective hr,(seam_end s).mp (h.symm ▸ (cap_circle ε he t).1)⟩
  · rintro ⟨rfl,h⟩
    rcases (joint_iff _).mp h with rfl|rfl
    · have e : abscissa 0 = -1 := by change 2 * (0:ℝ) - 1 = -1; norm_num
      simp [cap,e]
    · have e : abscissa 1 = 1 := by change 2 * (1:ℝ) - 1 = 1; norm_num
      simp [cap,e]

private theorem half_boundary (ε : ℝ) (he : ε^2 = 1) :
    frontier (halfDisk ε) = range seam ∪ range (cap ε) := by
  have h := (halfDisk_props ε he).2.2.2
  ext z
  rw [h]
  constructor
  · rintro ⟨⟨hz,hi⟩,hs|hs⟩
    · exact Or.inr (cap_exists he hs hi)
    · exact Or.inl (seam_eq hz hs)
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact ⟨⟨seam_mem t,by change 0 ≤ ε*(0:ℝ); simp⟩,Or.inr rfl⟩
    · obtain ⟨h₁,h₂⟩ := cap_circle ε he t
      exact ⟨⟨sphere_subset_closedBall h₁,h₂⟩,Or.inl h₁⟩

private theorem seam_inj : Function.Injective seam :=
  fun _ _ h => abscissa_injective (congrArg Complex.re h)

private theorem custom_boundary (ε : ℝ) (he : ε^2 = 1)
    (a : Segment → Disk₀) (ha : Continuous a) (ia : Function.Injective a)
    (ca : ∀ t, (a t).val ∈ 𝕋) :
    ∃ h : ↥(𝕋) ≃ₜ ↥(frontier (halfDisk ε)), ∀ t, (h ⟨(a t).val,ca t⟩).val = seam t := by
  let u := fun t => (a t).val
  have hu : Continuous u := ha.subtype_val
  have iu : Function.Injective u := Subtype.val_injective.comp ia
  obtain ⟨b,hb,ib,_,b₀,b₁,hcov,hmeet⟩ := circle_complement_arc u hu iu ca
  have hm (s t) : u s = b t ↔ s = t ∧ joint s := by
    refine ⟨hmeet s t,?_⟩
    rintro ⟨rfl,h⟩
    rcases (joint_iff _).mp h with rfl|rfl
    · exact b₀.symm
    · exact b₁.symm
  have hs : Continuous seam := by unfold seam abscissa; fun_prop
  have hc : Continuous (cap ε) := by unfold cap abscissa; fun_prop
  have ic : Function.Injective (cap ε) := fun s t h => abscissa_injective
    ((cap_re ε s).symm.trans ((congrArg Complex.re h).trans (cap_re ε t)))
  exact match_boundaries hu hb hs hc iu ib seam_inj ic ca hcov (half_boundary ε he) hm
    (seam_cap ε he)

/-- The contribution from one disk. The diameter is parameterized
by the prescribed arc, including its endpoints. -/
private theorem half_embedding (ε : ℝ) (he : ε^2 = 1)
    (a : Segment → Disk₀) (ha : Continuous a) (ia : Function.Injective a)
    (ca : ∀ t, (a t).val ∈ 𝕋) :
    ∃ F : Disk₀ → Disk₀, Continuous F ∧ Function.Injective F ∧
      (∀ z : Disk₀, z ∈ range F ↔ z.val ∈ halfDisk ε) ∧
      (∀ t, (F (a t)).val = seam t) ∧
      ∀ p : Disk₀, (F p).val ∈ 𝕋 ↔ p.val ∈ 𝕋 ∧
        ∀ t : Segment, t.val ∈ Ioo (0:ℝ) 1 → a t ≠ p := by
  obtain ⟨hc,hk,hi,hbd⟩ := halfDisk_props ε he
  obtain ⟨h,hh⟩ := custom_boundary ε he a ha ia ca
  obtain ⟨f,hf,hif,hr,hfx⟩ := extend_convex_boundary hc hk hi h
  have hfm (p) : f p ∈ halfDisk ε := hr ▸ mem_range_self p
  let F := fun p => (⟨f p,(hfm p).1⟩ : Disk₀)
  have hFt (t) : f (a t) = seam t := (hfx _ (ca t)).trans (hh t)
  have hfront (p : Disk₀) : f p ∈ frontier (halfDisk ε) ↔ p.val ∈ 𝕋 := by
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := h.surjective ⟨f p,hp⟩
      let q' : Disk₀ := ⟨q.val,sphere_subset_closedBall q.property⟩
      have eq : q' = p := hif ((hfx q' q.property).trans (congrArg Subtype.val hq))
      exact eq ▸ (show q'.val ∈ 𝕋 from q.property)
    · intro hp
      rw [hfx p hp]
      exact (h _).property
  refine ⟨F,hf.subtype_mk _,fun _ _ e => hif (congrArg Subtype.val e),?_,hFt,?_⟩
  · intro z
    constructor
    · rintro ⟨p,rfl⟩
      exact hfm p
    · intro hz
      rw [← hr] at hz
      obtain ⟨p,hp⟩ := hz
      exact ⟨p,Subtype.ext hp⟩
  · intro p
    change f p ∈ 𝕋 ↔ _
    constructor
    · intro hp
      refine ⟨(hfront p).mp ((hbd _).mpr ⟨hfm _,Or.inl hp⟩),?_⟩
      rintro t ht rfl
      have hj := (seam_end t).mp ((hFt t) ▸ hp)
      rcases (joint_iff _).mp hj with rfl | rfl
      · exact lt_irrefl _ ht.1
      · exact lt_irrefl _ ht.2
    · rintro ⟨hp,havoid⟩
      rcases ((hbd _).mp ((hfront p).mpr hp)).2 with h|h
      · exact h
      obtain ⟨t,ht⟩ := seam_eq (hfm p).1 h
      rw [← ht,seam_end]
      by_contra hnot
      have hn : t.val ≠ 0 ∧ t.val ≠ 1 := not_or.mp hnot
      exact havoid t ⟨lt_of_le_of_ne t.property.1 hn.1.symm,
        lt_of_le_of_ne t.property.2 hn.2⟩ (hif ((hFt _).trans ht))

/-- Sewing two closed disks along parametrized embedded boundary
arcs. The images are the two closed halves of one disk, the identified
points are precisely the prescribed pairs, and the outer boundary
retains exactly the complements of the two open arcs. -/
theorem sewDiskArcs
    (a b : ↥(Icc (0:ℝ) 1) → ↥(closedBall (0:ℂ) 1))
    (ha : Continuous a) (hb : Continuous b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ca : ∀ t, (a t).val ∈ 𝕋) (cb : ∀ t, (b t).val ∈ 𝕋) :
    ∃ f g : ↥(closedBall (0:ℂ) 1) → ↥(closedBall (0:ℂ) 1),
      Continuous f ∧ Continuous g ∧ Function.Injective f ∧ Function.Injective g ∧
      (∀ z, z ∈ range f ∨ z ∈ range g) ∧
      (∀ p q, f p = g q ↔ ∃ t, a t = p ∧ b t = q) ∧
      (∀ p, (f p).val ∈ 𝕋 ↔ p.val ∈ 𝕋 ∧
        ∀ t : ↥(Icc (0:ℝ) 1), t.val ∈ Ioo (0:ℝ) 1 → a t ≠ p) ∧
      (∀ p, (g p).val ∈ 𝕋 ↔ p.val ∈ 𝕋 ∧
        ∀ t : ↥(Icc (0:ℝ) 1), t.val ∈ Ioo (0:ℝ) 1 → b t ≠ p) := by
  obtain ⟨f,hf,fi,rf,fa,cf⟩ := half_embedding 1 (by norm_num) a ha ia ca
  obtain ⟨g,hg,gi,rg,gb,cg⟩ := half_embedding (-1) (by norm_num) b hb ib cb
  refine ⟨f,g,hf,hg,fi,gi,?_,?_,cf,cg⟩
  · intro z
    rw [rf,rg]
    rcases le_total 0 z.val.im with h|h
    · exact Or.inl ⟨z.property,by simpa using h⟩
    · exact Or.inr ⟨z.property,by simpa using h⟩
  · intro p q
    constructor
    · intro h
      have h₁ : (f p).val ∈ halfDisk 1 := (rf _).mp (mem_range_self p)
      have h₂ : (f p).val ∈ halfDisk (-1) := (rg _).mp ⟨q,h.symm⟩
      have hm : (f p).val.im = 0 := by
        have hu : 0 ≤ 1 * (f p).val.im := h₁.2
        have hl : 0 ≤ -1 * (f p).val.im := h₂.2
        linarith
      obtain ⟨t,ht⟩ := seam_eq (f p).property hm
      exact ⟨t,fi (Subtype.ext ((fa t).trans ht)),
        gi ((show g (b t) = f p from Subtype.ext ((gb t).trans ht)).trans h)⟩
    · rintro ⟨t,rfl,rfl⟩
      exact Subtype.ext ((fa t).trans (gb t).symm)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
