import ComplexFiberBundle.Geometry.GaugeTheory.FixedMonodromyHasInnerDerivative
import Mathlib.Tactic.Tauto

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
This file gives the finite dimensional inverse function argument for the
smooth lifting of a curve in a conjugation orbit. The kernel coordinates
are retained when applying the inverse function theorem.
-/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

theorem rectangleEventually {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}
    {P : A × B → Prop} (h : ∀ᶠ p in 𝓝 (a,b), P p) :
    ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 b, P (x,y) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hU] with x hx
  filter_upwards [hV] with y hy
  exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)

theorem constantOnConnected {A : Type*} {B : Type*} [TopologicalSpace A]
    {S : Set A} (hc : IsPreconnected S) (f : A → B)
    (hl : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = f x)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) : f b = f a := by
  classical
  let U := {x | f x = f a}
  have hin (x : A) (hx : x ∈ S) (he : f x = f a) : x ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hl x hx] with y hy
    exact hy.trans he
  have hout (x : A) (hx : x ∈ S) (he : f x ≠ f a) : x ∈ interior Uᶜ := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hl x hx] with y hy
    exact fun h => he (hy.symm.trans h)
  by_contra hne
  have hcov : S ⊆ interior U ∪ interior Uᶜ := by
    intro x hx
    by_cases he : f x = f a
    · exact Or.inl (hin x hx he)
    · exact Or.inr (hout x hx he)
  obtain ⟨w,hw⟩ := hc (interior U) (interior Uᶜ) isOpen_interior
    isOpen_interior hcov ⟨a,ha,hin a ha rfl⟩ ⟨b,hb,hout b hb hne⟩
  have hp : w ∈ interior U ∧ w ∈ interior Uᶜ := by
    simp only [mem_inter_iff] at hw
    tauto
  exact (interior_subset hp.2) (interior_subset hp.1)

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem chainAt {f : W → F} {g : E → F} {d : W → E} {x : W} {y : E}
    (hd : DifferentiableAt ℝ d x) (he : d x = y)
    (hg : DifferentiableAt ℝ g y) (h : f =ᶠ[𝓝 x] g ∘ d) :
    DifferentiableAt ℝ f x ∧ ∀ v,
      fderiv ℝ f x v = fderiv ℝ g y (fderiv ℝ d x v) := by
  have hg' : HasFDerivAt g (fderiv ℝ g y) (d x) := by
    rw [he]
    exact hg.hasFDerivAt
  have hh := (hg'.comp x hd.hasFDerivAt).congr_of_eventuallyEq h
  exact ⟨hh.differentiableAt,fun v =>
    congrArg (fun L : W →L[ℝ] F => L v) hh.fderiv⟩

theorem constantNear {f : W → F} {a : W}
    (h : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x ∧
      ∀ v, fderiv ℝ f x v = 0) : ∀ᶠ x in 𝓝 a, f x = f a := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have hd : ∀ x ∈ ball a r, DifferentiableAt ℝ f x := fun _ hx => (hs hx).1
  have hb : ∀ x ∈ ball a r, ‖fderiv ℝ f x‖ ≤ (0 : ℝ) := by
    intro x hx
    have hz : fderiv ℝ f x = 0 := ContinuousLinearMap.ext (hs hx).2
    rw [hz,norm_zero]
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  have ha : a ∈ ball a r := Metric.mem_ball_self hr
  have he : ‖f x - f a‖ ≤ (0 : ℝ) * ‖x-a‖ := by
    apply (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hd hb <;> assumption
  rw [zero_mul] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

theorem kernelReflection [FiniteDimensional ℝ E] (D : E →L[ℝ] F)
    (M : E →L[ℝ] E) (hi : Function.Injective M)
    (hk : ∀ v, D v = 0 → D (M v) = 0) (v : E) (hv : D (M v) = 0) :
    D v = 0 := by
  let K := D.toLinearMap.ker
  let L : K →ₗ[ℝ] K :=
    { toFun := fun w => ⟨M w.val,hk w.val w.property⟩
      map_add' := fun a b => Subtype.ext (map_add M a.val b.val)
      map_smul' := fun r a => Subtype.ext (map_smul M r a.val) }
  have hinj : Function.Injective L := by
    intro x y h
    exact Subtype.ext (hi (congrArg (fun z : K => z.val) h))
  have hsur : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨w,hw⟩ := hsur ⟨M v,hv⟩
  have hwe : w.val = v := hi (congrArg (fun z : K => z.val) hw)
  rw [← hwe]
  exact w.property

private theorem smoothInverse [FiniteDimensional ℝ W] (T : W → W) (a : W)
    (ht : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ T x)
    (hd : HasFDerivAt T (ContinuousLinearMap.id ℝ W) a) :
    ∃ R : W → W, R (T a) = a ∧
      (∀ᶠ y in 𝓝 (T a), T (R y) = y ∧ ContDiffAt ℝ ∞ R y) ∧
      ∀ᶠ x in 𝓝 a, Function.Injective (fderiv ℝ T x) := by
  letI : ProperSpace W := FiniteDimensional.proper ℝ W
  let e := ContinuousLinearEquiv.refl ℝ W
  have de : HasFDerivAt T (e : W →L[ℝ] W) a := hd
  have ht₁ : ContDiffAt ℝ 1 T a := ht.self_of_nhds.of_le (by simp)
  let R := ht₁.localInverse (f' := e) de one_ne_zero
  have hr : ContDiffAt ℝ 1 R (T a) := ht₁.to_localInverse (f' := e) de one_ne_zero
  have hs := ht₁.hasStrictFDerivAt de one_ne_zero
  have hl : ∀ᶠ x in 𝓝 a, R (T x) = x :=
    HasStrictFDerivAt.eventually_left_inverse (f' := e) hs
  have hh : ∀ᶠ y in 𝓝 (T a), T (R y) = y :=
    HasStrictFDerivAt.eventually_right_inverse (f' := e) hs
  have htr : Tendsto R (𝓝 (T a)) (𝓝 a) :=
    HasStrictFDerivAt.localInverse_tendsto (f' := e) hs
  have hr₁ : ∀ᶠ y in 𝓝 (T a), ContDiffAt ℝ 1 R y := hr.eventually (by simp)
  have hi : ∀ᶠ x in 𝓝 a, Function.Injective (fderiv ℝ T x) := by
    filter_upwards [ht,eventually_eventually_nhds.mpr hl,
      ht₁.continuousAt.eventually hr₁] with x htx hlx hrx
    have hid : HasFDerivAt (R ∘ T) (ContinuousLinearMap.id ℝ W) x := by
      apply (hasFDerivAt_id x).congr_of_eventuallyEq
      exact hlx
    have he := ((hrx.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (htx.differentiableAt (by simp)).hasFDerivAt).unique hid
    have hleft : Function.LeftInverse (fderiv ℝ R (T x)) (fderiv ℝ T x) :=
      fun v => congrArg (fun L : W →L[ℝ] W => L v) he
    exact hleft.injective
  refine ⟨R,hl.self_of_nhds,?_,hi⟩
  filter_upwards [hh,eventually_eventually_nhds.mpr hh,hr₁,
    htr.eventually ht,htr.eventually hi] with y hy hhy hry hty hiy
  refine ⟨hy,?_⟩
  let A := (fderiv ℝ T (R y)).toLinearMap
  have hai : Function.Injective A := hiy
  have hab : Function.Bijective A := ⟨hai,LinearMap.injective_iff_surjective.mp hai⟩
  let l := (LinearEquiv.ofBijective A hab).toContinuousLinearEquiv
  have dty : HasFDerivAt T (l : W →L[ℝ] W) (R y) :=
    (hty.differentiableAt (by simp)).hasFDerivAt
  have hloc := hty.to_localInverse (f' := l) dty (by simp)
  rw [hy] at hloc
  apply hloc.congr_of_eventuallyEq
  have hll := HasStrictFDerivAt.eventually_left_inverse (f' := l)
    (hty.hasStrictFDerivAt dty (by simp))
  filter_upwards [hry.continuousAt.eventually hll,hhy] with w hw he
  rw [he] at hw
  exact hw.symm

private theorem splitJacobian [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) : ∃ (p : E →L[ℝ] E) (r : F →L[ℝ] E),
    (∀ v, D (p v) = 0) ∧ ∀ v, p v + r (D v) = v := by
  let K := D.toLinearMap.ker
  have hsub : Function.Injective K.subtype := fun _ _ h => Subtype.ext h
  obtain ⟨P,hP⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hsub)
  have hp (k : K) : P k.val = k :=
    congrArg (fun A : K →ₗ[ℝ] K => A k) hP
  let S := P.prod D.toLinearMap
  have hS : Function.Injective S := by
    intro v w h
    have h₁ : P v = P w := congrArg Prod.fst h
    have h₂ : D v = D w := congrArg Prod.snd h
    have hk : v-w ∈ K := by
      change D (v-w) = 0
      rw [map_sub,h₂,sub_self]
    have he := hp ⟨v-w,hk⟩
    change P (v-w) = _ at he
    rw [map_sub,h₁,sub_self] at he
    exact sub_eq_zero.mp (congrArg (fun z : K => z.val) he.symm)
  obtain ⟨L,hL⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hS)
  have hl (v : E) : L (P v,D v) = v :=
    congrArg (fun A : E →ₗ[ℝ] E => A v) hL
  have hor (k : K) : L (k,0) = k.val := by
    have he : D k.val = 0 := k.property
    have h := hl k.val
    rw [hp,he] at h
    exact h
  let p := K.subtype.comp P
  let r := L.comp (LinearMap.inr ℝ K F)
  refine ⟨⟨p,p.continuous_of_finiteDimensional⟩,
    ⟨r,r.continuous_of_finiteDimensional⟩,fun v => (P v).property,?_⟩
  intro v
  change (P v).val + L (0,D v) = v
  calc
    _ = L (P v,0) + L (0,D v) := by rw [hor]
    _ = L (P v,D v) := by
      rw [← map_add]
      exact congrArg L (Prod.ext (add_zero _) (zero_add _))
    _ = v := hl v

/-- The differential of the projected orbit map has the original rank.
The injective map L records the derivative of the inverse function chart. -/
def SpansAt (D : E →L[ℝ] F) (π : F →L[ℝ] F) (f : E → F) (u : E) : Prop :=
  ∃ L : E →L[ℝ] E, Function.Injective L ∧
    ∀ v, D (L v) = π (fderiv ℝ f u v)

/-- Normalize the action in the first variable, keeping the second variable
as a parameter. This works even when the stabilizer has positive dimension. -/
theorem normalizeOrbit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (q : E × F → F) (u : E) (a : F)
    (hq : ∀ᶠ z in 𝓝 (u,a), ContDiffAt ℝ ∞ q z) :
    ∃ (π : F →L[ℝ] F) (n : F → E), n a = u ∧
      (∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ n y ∧ π (q (n y,y)) = π (q (u,a))) ∧
      ∀ᶠ y in 𝓝 a, SpansAt (fderiv ℝ (fun x => q (x,a)) u)
        π (fun x => q (x,y)) u := by
  let D := fderiv ℝ (fun x => q (x,a)) u
  obtain ⟨p,r,hp,hr⟩ := splitJacobian D
  let T (z : E × F) := (p z.1 + r (q z - q (u,z.2)),z.2)
  have hu : ContinuousAt (fun y : F => (u,y)) a :=
    continuousAt_const.prodMk continuousAt_id
  have hqy : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ q (u,y) := hu.eventually hq
  have hsnd : ContinuousAt (fun z : E × F => z.2) (u,a) := continuousAt_snd
  have hT : ∀ᶠ z in 𝓝 (u,a), ContDiffAt ℝ ∞ T z := by
    filter_upwards [hq,hsnd.eventually hqy] with z hz hy
    have hf : ContDiffAt ℝ ∞ (fun w : E × F => w.1) z :=
      (ContinuousLinearMap.fst ℝ E F).contDiff.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun w : E × F => w.2) z :=
      (ContinuousLinearMap.snd ℝ E F).contDiff.contDiffAt
    have hpair : ContDiffAt ℝ ∞ (fun w : E × F => (u,w.2)) z :=
      contDiffAt_const.prodMk hs
    have hq' : ContDiffAt ℝ ∞ (fun w : E × F => q (u,w.2)) z := hy.comp z hpair
    exact ((p.contDiff.contDiffAt.comp z hf).add
      (r.contDiff.contDiffAt.comp z (hz.sub hq'))).prodMk hs
  have hleft (y : F) (hy : ContDiffAt ℝ ∞ q (u,y))
      (hty : ContDiffAt ℝ ∞ T (u,y)) (v : E) :
      fderiv ℝ T (u,y) (v,0) =
        (p v + r (fderiv ℝ (fun x => q (x,y)) u v),0) := by
    let J := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)
    have dc : HasFDerivAt (fun _ : E => y) (0 : E →L[ℝ] F) u :=
      hasFDerivAt_const _ _
    have dj : HasFDerivAt (fun x : E => (x,y)) J u := (hasFDerivAt_id u).prodMk dc
    have dy : DifferentiableAt ℝ (fun x => q (x,y)) u :=
      (hy.differentiableAt (by simp)).comp u dj.differentiableAt
    let A := fderiv ℝ (fun x => q (x,y)) u
    have dz : HasFDerivAt (T ∘ (fun x : E => (x,y)))
        ((p + r.comp A).prod (0 : E →L[ℝ] F)) u :=
      (p.hasFDerivAt.add (r.hasFDerivAt.comp u
        (dy.hasFDerivAt.sub_const (q (u,y))))).prodMk dc
    have he := ((hty.differentiableAt (by simp)).hasFDerivAt.comp u dj).unique dz
    exact congrArg (fun L : E →L[ℝ] (E × F) => L v) he
  have hright (w : F) : fderiv ℝ T (u,a) (0,w) = (0,w) := by
    let J := (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
    have dc : HasFDerivAt (fun _ : F => u) (0 : F →L[ℝ] E) a :=
      hasFDerivAt_const _ _
    have dj : HasFDerivAt (fun y : F => (u,y)) J a := dc.prodMk (hasFDerivAt_id a)
    have dp : HasFDerivAt (fun _ : F => p u) (0 : F →L[ℝ] E) a :=
      hasFDerivAt_const _ _
    have dz : HasFDerivAt (T ∘ (fun y : F => (u,y))) J a := by
      apply (dp.prodMk (hasFDerivAt_id a)).congr_of_eventuallyEq
      exact Eventually.of_forall fun y => by
        change (p u + r (q (u,y) - q (u,y)),y) = (p u,y)
        rw [sub_self,map_zero,add_zero]
    have he := ((hT.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp a dj).unique dz
    exact congrArg (fun L : F →L[ℝ] (E × F) => L w) he
  have hI : HasFDerivAt T (ContinuousLinearMap.id ℝ (E × F)) (u,a) := by
    have hder := (hT.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have he : fderiv ℝ T (u,a) = ContinuousLinearMap.id ℝ (E × F) := by
      apply ContinuousLinearMap.ext
      rintro ⟨v,w⟩
      have e : (v,w) = (v,0) + (0,w) := (Prod.ext (add_zero v) (zero_add w)).symm
      change fderiv ℝ T (u,a) (v,w) = (v,w)
      calc
        _ = fderiv ℝ T (u,a) ((v,0)+(0,w)) := congrArg _ e
        _ = (v,w) := by
          rw [map_add,hleft a hq.self_of_nhds hT.self_of_nhds,hright]
          change (p v + r (D v),0) + (0,w) = (v,w)
          rw [hr]
          exact e.symm
    rw [he] at hder
    exact hder
  obtain ⟨R,hR,hnear,hi⟩ := smoothInverse T (u,a) hT hI
  let B (y : F) := (p u + r (q (u,a) - q (u,y)),y)
  let n (y : F) := (R (B y)).1
  have hb : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ B y := by
    filter_upwards [hqy] with y hy
    have hpair : ContDiffAt ℝ ∞ (fun w : F => (u,w)) y :=
      contDiffAt_const.prodMk contDiffAt_id
    have h₁ : ContDiffAt ℝ ∞ (fun w : F => q (u,w)) y := hy.comp y hpair
    have h₂ : ContDiffAt ℝ ∞ (fun w : F => q (u,a) - q (u,w)) y :=
      contDiffAt_const.sub h₁
    exact (contDiffAt_const.add (r.contDiff.contDiffAt.comp y h₂)).prodMk contDiffAt_id
  have hbr : ∀ᶠ y in 𝓝 a, T (R (B y)) = B y ∧ ContDiffAt ℝ ∞ R (B y) :=
    hb.self_of_nhds.continuousAt.eventually hnear
  refine ⟨D.comp r,n,congrArg Prod.fst hR,?_,?_⟩
  · filter_upwards [hb,hbr] with y hby hy
    have hn : ContDiffAt ℝ ∞ n y :=
      (ContinuousLinearMap.fst ℝ E F).contDiff.contDiffAt.comp y (hy.2.comp y hby)
    refine ⟨hn,?_⟩
    have h₂ : (R (B y)).2 = y := congrArg Prod.snd hy.1
    have h₁ : p (n y) + r (q (n y,(R (B y)).2) - q (u,(R (B y)).2)) =
        p u + r (q (u,a) - q (u,y)) := congrArg Prod.fst hy.1
    rw [h₂] at h₁
    have hh := congrArg D h₁
    simp only [map_add,map_sub,hp,zero_add] at hh
    change D (r (q (n y,y))) = D (r (q (u,a)))
    simpa only [sub_add_cancel] using
      congrArg (fun z : F => z + D (r (q (u,y)))) hh
  · filter_upwards [hqy,hu.eventually hT,hu.eventually hi] with y hy hty hiy
    let A := fderiv ℝ (fun x => q (x,y)) u
    refine ⟨p + r.comp A,?_,?_⟩
    · intro v w hv
      have he : (v,(0 : F)) = (w,0) := by
        apply hiy
        rw [hleft y hy hty,hleft y hy hty]
        exact Prod.ext hv rfl
      exact congrArg Prod.fst he
    · intro v
      change D (p v + r (A v)) = D (r (A v))
      rw [map_add,hp,zero_add]

end Calculus
end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
