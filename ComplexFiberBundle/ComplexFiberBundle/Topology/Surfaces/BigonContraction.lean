import ComplexFiberBundle.Topology.Surfaces.WordMap

noncomputable section
open Set Metric
open scoped unitInterval Classical

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "𝕋" => sphere (0:ℂ) 1

namespace Bigon

private def chord (t : I) : ℝ := 2*t.val - 1

private lemma chord_inj : Function.Injective chord := by
  intro s t h
  apply Subtype.ext
  unfold chord at h
  linarith

private lemma heightSq (t : I) : 0 ≤ 1 - chord t ^ 2 := by
  have h : |chord t| ≤ 1 := by
    unfold chord
    exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  nlinarith [abs_nonneg (chord t),sq_abs (chord t)]

private def point (ε : ℝ) (t : I) : ℂ :=
  ↑(chord t) + ↑(ε * Real.sqrt (1 - chord t ^ 2)) * Complex.I

private lemma point_re (ε : ℝ) (t : I) : (point ε t).re = chord t := by simp [point]
private lemma point_im (ε : ℝ) (t : I) :
    (point ε t).im = ε * Real.sqrt (1 - chord t ^ 2) := by simp [point]

private lemma point_on (ε : ℝ) (h : ε ^ 2 = 1) (t : I) : point ε t ∈ 𝕋 := by
  have hh : ‖point ε t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,point_re,point_im,← sq,← sq,mul_pow,h,
      Real.sq_sqrt (heightSq t)]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (point ε t)]

private def upperRim (t : I) : RoundDisk :=
  ⟨point 1 t,sphere_subset_closedBall (point_on 1 (by norm_num) t)⟩

private def lowerRim (t : I) : RoundDisk :=
  ⟨point (-1) t,sphere_subset_closedBall (point_on (-1) (by norm_num) t)⟩

private lemma top_re (t : I) : (upperRim t).val.re = chord t := point_re _ _
private lemma bottom_re (t : I) : (lowerRim t).val.re = chord t := point_re _ _

private lemma upper_lower (s t : I) (e : upperRim s = lowerRim t) :
    s = t ∧ (s = 0 ∨ s = 1) := by
  have hh := congrArg (fun x : RoundDisk => x.val.re) e
  have he := chord_inj ((top_re s).symm.trans (hh.trans (bottom_re t)))
  subst t
  have hm : (point 1 s).im = (point (-1) s).im := congrArg (fun x : RoundDisk => x.val.im) e
  rw [point_im,point_im] at hm
  have hz : Real.sqrt (1 - chord s ^ 2) = 0 := by linarith
  have h := Real.sq_sqrt (heightSq s)
  rw [hz] at h
  refine ⟨rfl,?_⟩
  rcases sq_eq_one_iff.mp (show chord s ^ 2 = 1 by linarith) with h'|h'
  · exact Or.inr (Subtype.ext (show s.val = 1 by unfold chord at h'; linarith))
  · exact Or.inl (Subtype.ext (show s.val = 0 by unfold chord at h'; linarith))

private lemma upper_lower_cover (z : RoundDisk) (hz : z.val ∈ 𝕋) :
    ∃ t, z = upperRim t ∨ z = lowerRim t := by
  have hh := mem_sphere_zero_iff_norm.mp hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp (z.val.abs_re_le_norm.trans_eq hh)
  let t : I := ⟨(z.val.re+1)/2,by constructor <;> linarith⟩
  have ht : chord t = z.val.re := by change 2 * ((z.val.re+1)/2) - 1 = _; ring
  have h : z.val.re^2 + z.val.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hh,one_pow]
  have hm : Real.sqrt (1 - chord t ^ 2) = |z.val.im| := by
    rw [ht,show 1 - z.val.re ^ 2 = z.val.im ^ 2 by linarith,Real.sqrt_sq_eq_abs]
  refine ⟨t,?_⟩
  rcases le_total 0 z.val.im with hi|hi
  · left
    apply Subtype.ext
    change z.val = point 1 t
    exact Complex.ext (by rw [point_re,ht]) (by rw [point_im,hm,abs_of_nonneg hi,one_mul])
  · right
    apply Subtype.ext
    change z.val = point (-1) t
    exact Complex.ext (by rw [point_re,ht]) (by rw [point_im,hm,abs_of_nonpos hi]; ring)

private theorem two_arcs {α : Type*} {i j : α} (hne : i ≠ j) :
    ∃ b : α → I → RoundDisk, Frame [i,j] b ∧ (∀ t, b i t = upperRim t) ∧
      (∀ t, b j (σ t) = lowerRim t) := by
  let b (k : α) (t : I) := if k = i then upperRim t else lowerRim (σ t)
  have bi : b i = upperRim := by funext t; simp [b]
  have bj : b j = lowerRim ∘ σ := by funext t; simp [b,hne.symm]
  have hb (t) : b j (σ t) = lowerRim t := by rw [bj,Function.comp_apply,unitInterval.symm_symm]
  have hc (ε : ℝ) : Continuous (point ε) := by unfold point chord; fun_prop
  have ht : Function.Injective upperRim := by
    intro s t e
    apply chord_inj
    rw [← top_re s,← top_re t,e]
  have hl : Function.Injective lowerRim := by
    intro s t e
    apply chord_inj
    rw [← bottom_re s,← bottom_re t,e]
  refine ⟨b,?_,fun t => congrFun bi t,hb⟩
  constructor
  · intro k hk
    rcases (show k = i ∨ k = j by simpa using hk) with hk₁|hk₂ <;> subst k
    · rw [bi]
      exact (hc 1).subtype_mk _
    · rw [bj]
      exact (show Continuous lowerRim from (hc (-1)).subtype_mk _).comp unitInterval.continuous_symm
  · intro k hk
    rcases (show k = i ∨ k = j by simpa using hk) with hk₁|hk₂ <;> subst k
    · rw [bi]; exact ht
    · rw [bj]; exact hl.comp unitInterval.symm_involutive.injective
  · intro k hk t
    rcases (show k = i ∨ k = j by simpa using hk) with hk₁|hk₂ <;> subst k
    · rw [bi]; exact point_on 1 (by norm_num) t
    · rw [bj]; exact point_on (-1) (by norm_num) (σ t)
  · intro z hz
    obtain ⟨t,h|h⟩ := upper_lower_cover z hz
    · exact ⟨i,by simp,t,(congrFun bi _).trans h.symm⟩
    · exact ⟨j,by simp,σ t,(hb _).trans h.symm⟩
  · intro k hk l hl' s t hs e
    have hn : s ≠ 0 ∧ s ≠ 1 := ⟨fun h => (ne_of_gt hs.1) (congrArg Subtype.val h),
      fun h => (ne_of_lt hs.2) (congrArg Subtype.val h)⟩
    rcases (show k = i ∨ k = j by simpa using hk) with hk₁|hk₂ <;> subst k <;>
      rcases (show l = i ∨ l = j by simpa using hl') with hl₁|hl₂ <;> subst l
    · rfl
    · rw [bi,bj,Function.comp_apply] at e
      exact ((not_or.mpr hn) (upper_lower s _ e).2).elim
    · rw [bi,bj,Function.comp_apply] at e
      have he := upper_lower t _ e.symm
      have hu := he.2
      rw [he.1,unitInterval.symm_eq_zero,unitInterval.symm_eq_one] at hu
      exact ((not_or.mpr hn) hu.symm).elim
    · rfl
  · intro k hk l hl' e
    have neq : b i 0 ≠ b j 0 := by
      rw [bi,bj,Function.comp_apply,unitInterval.symm_zero]
      exact fun h => zero_ne_one (upper_lower _ _ h).1
    rcases (show k = i ∨ k = j by simpa using hk) with hk₁|hk₂ <;> subst k <;>
      rcases (show l = i ∨ l = j by simpa using hl') with hl₁|hl₂ <;> subst l
    · rfl
    · exact (neq e).elim
    · exact (neq e.symm).elim
    · rfl
  · refine ⟨b i 0,rfl,?_,?_⟩
    · rw [bi,bj,Function.comp_apply,unitInterval.symm_zero]
      apply Subtype.ext
      norm_num [upperRim,lowerRim,point,chord]
    · change b j 1 = b i 0
      rw [bi,bj,Function.comp_apply,unitInterval.symm_one]
      apply Subtype.ext
      norm_num [upperRim,lowerRim,point,chord]

private lemma latitude_iff (x y : RoundDisk) : (x = y ∨
    (∃ t, x = upperRim t ∧ y = lowerRim t) ∨ (∃ t, y = upperRim t ∧ x = lowerRim t)) ↔
    x = y ∨ x.val ∈ 𝕋 ∧ y.val ∈ 𝕋 ∧ x.val.re = y.val.re := by
  constructor
  · rintro (h|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨point_on 1 (by norm_num) t, point_on (-1) (by norm_num) t,
        (top_re t).trans (bottom_re t).symm⟩
    · exact Or.inr ⟨point_on (-1) (by norm_num) t, point_on 1 (by norm_num) t,
        (bottom_re t).trans (top_re t).symm⟩
  · rintro (h|⟨hx,hy,he⟩)
    · exact Or.inl h
    obtain ⟨s,hs⟩ := upper_lower_cover x hx
    obtain ⟨t,ht⟩ := upper_lower_cover y hy
    have ha : x.val.re = chord s := by rcases hs with rfl|rfl; exact top_re _; exact bottom_re _
    have hb : y.val.re = chord t := by rcases ht with rfl|rfl; exact top_re _; exact bottom_re _
    have h := chord_inj (ha.symm.trans (he.trans hb))
    subst t
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨s,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨s,rfl,rfl⟩)
    · exact Or.inl rfl

/-- A common compact surface for the two presentations of the sphere.
The first coordinate runs from -1 to 1 and the circle at height x has
radius 1 - x².  Only the quotient maps to this surface are needed. -/
private abbrev Model := {p : ℝ × ℂ // p.1 ^ 2 + ‖p.2‖ = 1}

private lemma disk_sq (z : RoundDisk) : ‖z.val‖ ^ 2 ≤ 1 := by
  nlinarith [norm_nonneg z.val,mem_closedBall_zero_iff.mp z.property]

private lemma norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

private def liftMeridian (z : RoundDisk) : ℂ :=
  ↑z.val.im + ↑(Real.sqrt (1 - ‖z.val‖ ^ 2)) * Complex.I

private lemma lift_re (z : RoundDisk) : (liftMeridian z).re = z.val.im := by
  simp [liftMeridian]

private lemma lift_im (z : RoundDisk) :
    (liftMeridian z).im = Real.sqrt (1 - ‖z.val‖ ^ 2) := by simp [liftMeridian]

private lemma lift_radius (z : RoundDisk) :
    z.val.re ^ 2 + ‖liftMeridian z‖ ^ 2 = 1 := by
  rw [norm_sq,lift_re,lift_im,Real.sq_sqrt (sub_nonneg.mpr (disk_sq z)),norm_sq]
  ring

private def foldMap (z : RoundDisk) : Model :=
  ⟨(z.val.re,liftMeridian z ^ 2),by
    change z.val.re ^ 2 + ‖liftMeridian z ^ 2‖ = 1
    rw [norm_pow,lift_radius]⟩

private lemma fold_cont : Continuous foldMap := by
  unfold foldMap liftMeridian
  fun_prop

private lemma root_upper (w : ℂ) : ∃ v : ℂ, v ^ 2 = w ∧ 0 ≤ v.im := by
  obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w zero_lt_two
  rcases le_total 0 v.im with h|h
  · exact ⟨v,rfl,h⟩
  · exact ⟨-v,neg_sq v,by simpa using h⟩

private lemma fold_surj : Function.Surjective foldMap := by
  rintro ⟨⟨x,w⟩,hw⟩
  change x ^ 2 + ‖w‖ = 1 at hw
  obtain ⟨v,hv,hi⟩ := root_upper w
  rw [← hv,norm_pow,norm_sq] at hw
  let u : ℂ := ⟨x,v.re⟩
  have h : ‖u‖ ^ 2 + v.im ^ 2 = 1 := by
    rw [norm_sq]
    change x ^ 2 + v.re ^ 2 + v.im ^ 2 = 1
    linarith
  let z : RoundDisk := ⟨u,mem_closedBall_zero_iff.mpr (by nlinarith [sq_nonneg v.im])⟩
  have he : liftMeridian z = v := by
    apply Complex.ext
    · rw [lift_re]
    · rw [lift_im]
      change Real.sqrt (1 - ‖u‖ ^ 2) = v.im
      rw [show 1 - ‖u‖ ^ 2 = v.im ^ 2 by linarith,Real.sqrt_sq hi]
  exact ⟨z,Subtype.ext (Prod.ext rfl ((congrArg (fun a : ℂ => a ^ 2) he).trans hv))⟩

private lemma lift_zero (z : RoundDisk) : (liftMeridian z).im = 0 ↔ z.val ∈ 𝕋 := by
  rw [lift_im,Real.sqrt_eq_zero (sub_nonneg.mpr (disk_sq z)),mem_sphere_zero_iff_norm]
  constructor
  · intro h; nlinarith [norm_nonneg z.val]
  · intro h; rw [h,one_pow,sub_self]

private lemma fold_iff (x y : RoundDisk) : foldMap x = foldMap y ↔
    x = y ∨ x.val ∈ 𝕋 ∧ y.val ∈ 𝕋 ∧ x.val.re = y.val.re := by
  rw [Subtype.ext_iff,Prod.ext_iff]
  change x.val.re = y.val.re ∧ liftMeridian x ^ 2 = liftMeridian y ^ 2 ↔ _
  constructor
  · rintro ⟨he,h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hv|hv
    · left
      apply Subtype.ext
      exact Complex.ext he ((lift_re _).symm.trans ((congrArg Complex.re hv).trans (lift_re _)))
    · have hp (z : RoundDisk) : 0 ≤ (liftMeridian z).im := by
        rw [lift_im]; exact Real.sqrt_nonneg _
      have hi := congrArg Complex.im hv
      rw [Complex.neg_im] at hi
      exact Or.inr ⟨(lift_zero x).mp (by linarith [hp x,hp y]),
        (lift_zero y).mp (by linarith [hp x,hp y]),he⟩
  · rintro (rfl|⟨hx,hy,he⟩)
    · exact ⟨rfl,rfl⟩
    have hr (z : RoundDisk) (hz : z.val ∈ 𝕋) : liftMeridian z = (z.val.im : ℂ) :=
      Complex.ext (lift_re z) ((lift_zero z).mpr hz)
    have hm : x.val.im ^ 2 = y.val.im ^ 2 := by
      have h₁ := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp hx)
      have h₂ := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp hy)
      rw [norm_sq,he] at h₁
      rw [norm_sq] at h₂
      linarith
    exact ⟨he,by rw [hr x hx,hr y hy,← Complex.ofReal_pow,← Complex.ofReal_pow,hm]⟩

/-- Send the center and boundary to the two poles, and each intermediate
concentric circle bijectively to a latitude. -/
private def polar (z : RoundDisk) : Model :=
  ⟨(2 * ‖z.val‖ - 1, (4 * (1 - ‖z.val‖)) • z.val),by
    change (2 * ‖z.val‖ - 1) ^ 2 + ‖(4 * (1 - ‖z.val‖)) • z.val‖ = 1
    have h : 0 ≤ 4 * (1 - ‖z.val‖) := by linarith [mem_closedBall_zero_iff.mp z.property]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    ring⟩

private lemma polar_cont : Continuous polar := by
  unfold polar
  fun_prop

private lemma polar_surj : Function.Surjective polar := by
  rintro ⟨⟨x,w⟩,hw⟩
  change x ^ 2 + ‖w‖ = 1 at hw
  have hx : x ≤ 1 := by nlinarith [norm_nonneg w]
  rcases hx.eq_or_lt with he|hl
  · subst x
    have hw' : w = 0 := norm_eq_zero.mp (by linarith)
    subst w
    let a : RoundDisk := ⟨1,mem_closedBall_zero_iff.mpr (by simp)⟩
    refine ⟨a,Subtype.ext ?_⟩
    norm_num [polar,a]
  · let k := 2 * (1 - x)
    have hk : 0 < k := by unfold k; linarith
    let z := k⁻¹ • w
    have hn : ‖z‖ = (x+1)/2 := by
      rw [show z = k⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),
        inv_mul_eq_div,div_eq_iff hk.ne']
      unfold k
      nlinarith
    let a : RoundDisk := ⟨z,mem_closedBall_zero_iff.mpr (by linarith)⟩
    refine ⟨a,Subtype.ext ?_⟩
    change (2 * ‖z‖ - 1,(4 * (1 - ‖z‖)) • z) = (x,w)
    rw [show 2 * ‖z‖ - 1 = x by linarith,show 4 * (1 - ‖z‖) = k by unfold k; linarith]
    exact Prod.ext rfl (smul_inv_smul₀ hk.ne' w)

private lemma polar_iff (x y : RoundDisk) : polar x = polar y ↔
    x = y ∨ x.val ∈ 𝕋 ∧ y.val ∈ 𝕋 := by
  rw [Subtype.ext_iff,Prod.ext_iff]
  change (2 * ‖x.val‖ - 1 = 2 * ‖y.val‖ - 1 ∧
    (4 * (1 - ‖x.val‖)) • x.val = (4 * (1 - ‖y.val‖)) • y.val) ↔ _
  rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨he,h⟩
    have hn : ‖x.val‖ = ‖y.val‖ := by linarith
    by_cases hx : ‖x.val‖ = 1
    · exact Or.inr ⟨hx,hn.symm.trans hx⟩
    have hk : 4 * (1 - ‖y.val‖) ≠ 0 := by intro h'; apply hx; linarith
    rw [hn] at h
    have hh := congrArg (fun z : ℂ => (4 * (1 - ‖y.val‖))⁻¹ • z) h
    exact Or.inl (Subtype.ext (by simpa only [inv_smul_smul₀ hk] using hh))
  · rintro (rfl|⟨hx,hy⟩)
    · exact ⟨rfl,rfl⟩
    · simp [hx,hy]


private theorem identify {α : Type*} {i j : α} {a : α → I → RoundDisk}
    (h : Frame [i,j] a) (hne : i ≠ j) :
    ∃ f : RoundDisk → Model, Continuous f ∧ Function.Surjective f ∧
      (∀ x y, f x = f y ↔ x = y ∨ (∃ t, x = a i t ∧ y = a j (σ t)) ∨
        (∃ t, y = a i t ∧ x = a j (σ t))) := by
  obtain ⟨b,hb,hi,hj⟩ := two_arcs hne
  obtain ⟨e,he⟩ := hb.disk_equiv h
  have e₁ (t) : a i t = e (upperRim t) := by rw [← hi t,he i (by simp)]
  have e₂ (t) : a j (σ t) = e (lowerRim t) := by rw [← hj t,he j (by simp)]
  refine ⟨foldMap ∘ e.symm,fold_cont.comp e.symm.continuous,fold_surj.comp e.symm.surjective,?_⟩
  intro x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [Function.comp_apply,e.symm_apply_apply,fold_iff,← latitude_iff,
    e₁,e₂,e.injective.eq_iff]

end Bigon

open Bigon in
/-- The paired bigon and a disk with the whole boundary collapsed have
the same quotient.  All arguments work for any parametrization of the
two sides.  No separation hypothesis on the original target is needed. -/
theorem Frame.bigon {α : Type*} {i j : α} {a : α → I → RoundDisk}
    (h : Frame [i,j] a) (hne : i ≠ j) {S : Type*} [TopologicalSpace S]
    (q : RoundDisk → S) (hc : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ x y, q x = q y ↔ x = y ∨ (∃ t, x = a i t ∧ y = a j (σ t)) ∨
      (∃ t, y = a i t ∧ x = a j (σ t))) :
    ∃ p : RoundDisk → S, Continuous p ∧ Function.Surjective p ∧
      (∀ x y, p x = p y ↔ x = y ∨ x.val ∈ 𝕋 ∧ y.val ∈ 𝕋) := by
  obtain ⟨f,cf,sf,ef⟩ := identify h hne
  have eq (x y) : q x = q y ↔ f x = f y := (hf x y).trans (ef x y).symm
  obtain ⟨u,hu,heq⟩ := descend_cont cf sf hc (fun x y => (eq x y).mpr)
  have hiu : Function.Injective u := by
    intro x y
    obtain ⟨s,rfl⟩ := sf x
    obtain ⟨t,rfl⟩ := sf y
    rw [heq,heq]
    exact (eq s t).mp
  have hsu : Function.Surjective u := by
    intro z
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨f x,heq x⟩
  exact ⟨u ∘ polar,hu.comp polar_cont,hsu.comp polar_surj,
    fun x y => hiu.eq_iff.trans (polar_iff x y)⟩

/-- The last pair of inverse letters in a surface word yields a disk
with constant attaching map.  The fiber calculation follows from the
universal property of the given word map. -/
theorem Models.bigon {S : Type*} [TopologicalSpace S] {α : Type*}
    {rev : α → α} {i : α} (h : Models S rev [i,rev i])
    (hi : rev (rev i) = i) (hn : i ≠ rev i) :
    ∃ p : RoundDisk → S, Continuous p ∧ Function.Surjective p ∧
      (∀ x y, p x = p y ↔ x = y ∨ x.val ∈ 𝕋 ∧ y.val ∈ 𝕋) := by
  obtain ⟨a,q,ha,hq⟩ := h
  obtain ⟨f,_,_,ef⟩ := Bigon.identify ha hn
  have hp (t : I) : f (a i t) = f (a (rev i) (σ t)) :=
    (ef _ _).mpr (.inr (.inl ⟨t,rfl,rfl⟩))
  have hf : Respects rev [i,rev i] a f := by
    intro k hk t
    rcases (show k = i ∨ k = rev i by simpa using hk) with hk₁|hk₂ <;> subst k
    · exact hp t
    · simpa only [hi,unitInterval.symm_symm] using (hp (σ t)).symm
  refine ha.bigon hn q hq.cont hq.onto ?_
  intro x y
  constructor
  · intro he
    have hk : Respects rev [i,rev i] a (fun z => f x = f z) :=
      fun k hk t => congrArg (fun v => f x = v) (hf k hk t)
    exact (ef _ _).mp ((hq.tests _ hk x y he).mp rfl)
  · rintro (rfl|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩)
    · rfl
    · exact hq.respects i (by simp) t
    · exact (hq.respects i (by simp) t).symm

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
