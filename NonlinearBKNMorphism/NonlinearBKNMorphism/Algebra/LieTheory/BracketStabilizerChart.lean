import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleAdjointCovering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
Li–Sheng, Associated bundles, Definition 2.34, source line 1051.
We use pairs consisting of a change of basis and its inverse. In these
variables the orbit equations are polynomial. Their derivative annihilates
the infinitesimal left action at every pair, which gives the constant rank
argument by the inverse function theorem.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u

abbrev COp (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
abbrev EndPair (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] := COp E × COp E
abbrev Equations (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E × COp E × (E →L[ℂ] COp E)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

def PreservingPair (B : E →L[ℂ] COp E) (z : EndPair E) : Prop :=
  z.2 * z.1 = 1 ∧ z.1 * z.2 = 1 ∧ ∀ x y, z.1 (B x y) = B (z.1 x) (z.1 y)

private def orbitEquations (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (z : EndPair E) : Equations E :=
  let m := ContinuousLinearMap.compL ℂ E E E
  (P (z.1 - 1), z.2 * z.1, (m z.2).comp ((m.flip z.1).comp (B.comp z.1)))

private def infinitesimal (B : E →L[ℂ] COp E) (z : EndPair E) (x : E) : EndPair E :=
  (B x * z.1, -(z.2 * B x))

private theorem orbitSmooth (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E) :
    ContDiff ℂ ⊤ (orbitEquations B P) := by
  let m := ContinuousLinearMap.compL ℂ E E E
  have b : ContDiff ℂ ⊤ (fun _ : EndPair E => B) := contDiff_const
  exact (P.contDiff.comp (contDiff_fst.sub contDiff_const)).prodMk
    ((contDiff_snd.mul contDiff_fst).prodMk
      ((m.contDiff.comp contDiff_snd).clm_comp
        ((m.flip.contDiff.comp contDiff_fst).clm_comp (b.clm_comp contDiff_fst))))

private theorem orbitDerivative (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (z w : EndPair E) :
    (fderiv ℂ (orbitEquations B P) z w).1 = P w.1 ∧
    (∀ x, (fderiv ℂ (orbitEquations B P) z w).2.1 x =
      w.2 (z.1 x) + z.2 (w.1 x)) ∧
    ∀ x y, (fderiv ℂ (orbitEquations B P) z w).2.2 x y =
      w.2 (B (z.1 x) (z.1 y)) +
        z.2 (B (w.1 x) (z.1 y) + B (z.1 x) (w.1 y)) := by
  have d := ((orbitSmooth B P).differentiable (by simp) z).hasFDerivAt
  have t : HasFDerivAt (fun a : EndPair E => a.1)
      (ContinuousLinearMap.fst ℂ (COp E) (COp E)) z :=
    (ContinuousLinearMap.fst ℂ (COp E) (COp E)).hasFDerivAt
  have r : HasFDerivAt (fun a : EndPair E => a.2)
      (ContinuousLinearMap.snd ℂ (COp E) (COp E)) z :=
    (ContinuousLinearMap.snd ℂ (COp E) (COp E)).hasFDerivAt
  refine ⟨?_,?_,?_⟩
  · exact congrArg (fun L : EndPair E →L[ℂ] E => L w)
      (d.fst.unique (P.hasFDerivAt.comp z (t.sub_const (1 : COp E))))
  · intro x
    have l := d.snd.fst.clm_apply (hasFDerivAt_const x z)
    have u := r.clm_apply (t.clm_apply (hasFDerivAt_const x z))
    have e := congrArg (fun L : EndPair E →L[ℂ] E => L w) (l.unique u)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      map_zero, add_zero, zero_add] at e
    first
    | exact e
    | rw [add_comm]
      exact e
  · intro x y
    have l := (d.snd.snd.clm_apply (hasFDerivAt_const x z)).clm_apply
      (hasFDerivAt_const y z)
    have tx := t.clm_apply (hasFDerivAt_const x z)
    have ty := t.clm_apply (hasFDerivAt_const y z)
    have u := r.clm_apply ((B.hasFDerivAt.comp z tx).clm_apply ty)
    have e := congrArg (fun L : EndPair E →L[ℂ] E => L w) (l.unique u)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      Function.comp_apply, map_zero, add_zero, zero_add] at e
    first
    | exact e
    | rw [add_comm, add_comm (B (w.1 x) (z.1 y))]
      exact e

private theorem verticalDerivative (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (leib : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (z : EndPair E) (x : E) :
    fderiv ℂ (orbitEquations B P) z (infinitesimal B z x) =
      (P (B x * z.1), 0, 0) := by
  obtain ⟨a,b,c⟩ := orbitDerivative B P z (infinitesimal B z x)
  refine Prod.ext a (Prod.ext (ContinuousLinearMap.ext ?_) (ContinuousLinearMap.ext ?_))
  · intro y
    rw [b]
    change -(z.2 (B x (z.1 y))) + z.2 (B x (z.1 y)) = 0
    exact neg_add_cancel _
  · intro y
    apply ContinuousLinearMap.ext
    intro w
    rw [c]
    change -(z.2 (B x (B (z.1 y) (z.1 w)))) +
      z.2 (B (B x (z.1 y)) (z.1 w) + B (z.1 y) (B x (z.1 w))) = 0
    rw [leib, neg_add_cancel]

variable [FiniteDimensional ℂ E]

private theorem projection {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (T : V →L[ℂ] W) (hi : Function.Injective T) :
    ∃ P : W →L[ℂ] V, ∀ x, P (T x) = x := by
  have hk : LinearMap.ker T.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (f := T.toLinearMap) hk
  refine ⟨p.toContinuousLinearMap, fun x => ?_⟩
  first | exact DFunLike.congr_fun hp x | exact hp x

private theorem ontoEnd (T : COp E) (hi : Function.Injective T) :
    Function.Surjective T := by
  change Function.Surjective T.toLinearMap
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  rfl

private theorem ontoNear {X : Type*} [TopologicalSpace X] (H : X → COp E) (o : X)
    (hc : ContinuousAt H o) (h1 : H o = 1) :
    ∀ᶠ z in 𝓝 o, Function.Surjective (H z) := by
  have h : ContinuousAt (fun z => ‖H z - 1‖) o := (hc.sub continuousAt_const).norm
  have hn : ∀ᶠ z in 𝓝 o, ‖H z - 1‖ < 1 :=
    h.tendsto.eventually (Iio_mem_nhds (show ‖H o - 1‖ < 1 by
      rw [h1,sub_self,norm_zero]; exact zero_lt_one))
  filter_upwards [hn] with z hz
  apply ontoEnd
  intro x y hxy
  by_contra ne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have he := lt_of_le_of_lt ((H z - 1).le_opNorm (x - y))
    (mul_lt_mul_of_pos_right hz hp)
  change ‖H z (x - y) - (x - y)‖ < 1 * ‖x - y‖ at he
  rw [map_sub,hxy,sub_self,zero_sub,norm_neg,one_mul] at he
  exact lt_irrefl _ he

private theorem derivativeInjective (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (hp : ∀ x, P (B x) = x)
    (inner : ∀ D : COp E, (∀ x y, D (B x y) = B (D x) y + B x (D y)) →
      ∃ x, B x = D) :
    Function.Injective (fderiv ℂ (orbitEquations B P) (1,1)) := by
  have zero (w : EndPair E) (hw : fderiv ℂ (orbitEquations B P) (1,1) w = 0) :
      w = 0 := by
    obtain ⟨a,b,c⟩ := orbitDerivative B P (1,1) w
    rw [hw] at a b c
    have hP : P w.1 = 0 := a.symm
    have hR (x : E) : w.2 x = -w.1 x :=
      eq_neg_of_add_eq_zero_left (show w.2 x + w.1 x = 0 from (b x).symm)
    have der (x y : E) : w.1 (B x y) = B (w.1 x) y + B x (w.1 y) := by
      have e : w.2 (B x y) + (B (w.1 x) y + B x (w.1 y)) = 0 := (c x y).symm
      rw [hR,add_comm,← sub_eq_add_neg] at e
      exact (sub_eq_zero.mp e).symm
    obtain ⟨x,hx⟩ := inner w.1 der
    rw [← hx,hp] at hP
    have h : w.1 = 0 := by rw [← hx,hP,map_zero]
    refine Prod.ext h (ContinuousLinearMap.ext fun y => ?_)
    rw [hR,h,ContinuousLinearMap.zero_apply,neg_zero]
    rfl
  intro x y h
  exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,h,sub_self]))

private theorem preservingOfEquations (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (z : EndPair E) (x : E) (h : orbitEquations B P z = (x,1,B)) :
    PreservingPair B z := by
  have hl : z.2 * z.1 = 1 := congrArg (fun q : Equations E => q.2.1) h
  have l (v : E) : z.2 (z.1 v) = v := DFunLike.congr_fun hl v
  have hi : Function.Injective z.1 := Function.LeftInverse.injective l
  have r (v : E) : z.1 (z.2 v) = v := by
    obtain ⟨w,rfl⟩ := ontoEnd z.1 hi v
    rw [l]
  refine ⟨hl,ContinuousLinearMap.ext r,?_⟩
  intro y w
  have e : z.2 (B (z.1 y) (z.1 w)) = B y w :=
    congrArg (fun q : Equations E => q.2.2 y w) h
  rw [← e,r]

private theorem affineNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : E → F) (D : E →L[ℂ] F)
    (hu : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt u D x) :
    ∀ᶠ x in 𝓝 (0 : E), u x - D x = u 0 - D 0 := by
  let f : E → F := fun z => u z - D z
  change ∀ᶠ x in 𝓝 (0 : E), f x = f 0
  have h : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt f (0 : E →L[ℂ] F) x := by
    filter_upwards [hu] with x hx
    have hd : HasFDerivAt D D x := D.hasFDerivAt
    have d := hx.sub hd
    rw [sub_self] at d
    exact d
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have d (y : E) (hy : y ∈ Metric.ball (0 : E) r) :
      HasFDerivAt f (0 : E →L[ℝ] F) y := (hs hy).restrictScalars ℝ
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  exact (convex_ball (0 : E) r).is_const_of_fderivWithin_eq_zero
    (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy,(d y hy).fderiv])
    hx (Metric.mem_ball_self hr)

/-- A holomorphic parameterization of all bracket automorphisms near one,
with prescribed infinitesimal representation and affine inverse coordinates. -/
theorem stabilizerCoordinates (B : E →L[ℂ] COp E) (hi : Function.Injective B)
    (leib : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (inner : ∀ D : COp E, (∀ x y, D (B x y) = B (D x) y + B x (D y)) →
      ∃ x, B x = D) :
    ∃ (P : COp E →L[ℂ] E) (a : E → EndPair E),
      (∀ x, P (B x) = x) ∧ a 0 = (1,1) ∧ HasFDerivAt (fun x => (a x).1) B 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℂ ⊤ a x ∧ PreservingPair B (a x) ∧
        P ((a x).1 - 1) = x) ∧
      ∀ᶠ z in 𝓝 ((1 : COp E),(1 : COp E)), PreservingPair B z → a (P (z.1 - 1)) = z := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨P,hp⟩ := projection B hi
  let o : EndPair E := (1,1)
  let Q := orbitEquations B P
  obtain ⟨J,hJ⟩ := projection (fderiv ℂ Q o) (derivativeInjective B P hp inner)
  let F := J ∘ Q
  let R := ContinuousLinearEquiv.refl ℂ (EndPair E)
  have cq : ContDiff ℂ ⊤ Q := orbitSmooth B P
  have dq (z : EndPair E) : HasFDerivAt Q (fderiv ℂ Q z) z :=
    (cq.differentiable (by simp) z).hasFDerivAt
  have df : HasFDerivAt F (R : EndPair E →L[ℂ] EndPair E) o := by
    have e : J.comp (fderiv ℂ Q o) = (R : EndPair E →L[ℂ] EndPair E) :=
      ContinuousLinearMap.ext hJ
    rw [← e]
    exact J.hasFDerivAt.comp o (dq o)
  have cf : ContDiffAt ℂ ⊤ F o := J.contDiff.contDiffAt.comp o cq.contDiffAt
  let e := cf.toOpenPartialHomeomorph F df (by simp)
  have eo : o ∈ e.source := cf.mem_toOpenPartialHomeomorph_source df (by simp)
  have de : ContDiffAt ℂ ⊤ e.symm (F o) := cf.to_localInverse df (by simp)
  let ι : E →L[ℂ] Equations E :=
    ContinuousLinearMap.inl ℂ E (COp E × (E →L[ℂ] COp E))
  let V := J.comp ι
  let l := fun x : E => F o + V x
  let a := e.symm ∘ l
  have v (x : E) : V x = infinitesimal B o x := by
    have h := verticalDerivative B P leib o x
    have ho : B x * o.1 = B x := mul_one _
    rw [ho,hp] at h
    change J (x,0,0) = _
    rw [← h]
    exact hJ _
  have l0 : l 0 = F o := by simp only [l,map_zero,add_zero]
  have a0 : a 0 = o := by
    change e.symm (l 0) = o
    rw [l0]
    exact e.left_inv eo
  have cl : ContDiff ℂ ⊤ l := contDiff_const.add V.contDiff
  have dl (x : E) : HasFDerivAt l V x := by
    have h : HasFDerivAt V V x := V.hasFDerivAt
    have d := (hasFDerivAt_const (F o) x).add h
    simp only [zero_add] at d
    exact d
  have tl : Tendsto l (𝓝 0) (𝓝 (F o)) := by
    simpa only [l0] using cl.continuous.tendsto 0
  have good : ∀ᶠ x in 𝓝 (0 : E), l x ∈ e.target ∧ ContDiffAt ℂ ⊤ e.symm (l x) := by
    have ht : ∀ᶠ z in 𝓝 (F o), z ∈ e.target :=
      e.open_target.mem_nhds (e.map_source eo)
    exact tl.eventually (ht.and (de.eventually (by simp)))
  have ca : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℂ ⊤ a x :=
    good.mono fun x hx => hx.2.comp x cl.contDiffAt
  have ta : Tendsto a (𝓝 0) (𝓝 o) := by
    simpa only [a0] using ca.self_of_nhds.continuousAt.tendsto
  let m := ContinuousLinearMap.compL ℂ E E E
  let H := fun z : EndPair E => P.comp ((m.flip z.1).comp B)
  have ch : Continuous H :=
    continuous_const.clm_comp ((m.flip.continuous.comp continuous_fst).clm_comp continuous_const)
  have h1 : H o = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change P (B x * 1) = x
    rw [mul_one,hp]
  have surj := ontoNear H o ch.continuousAt h1
  have tangent : ∀ᶠ x in 𝓝 (0 : E),
      ∀ y, fderiv ℂ Q (a x) (fderiv ℂ a x y) = ι y := by
    filter_upwards [good,ta.eventually surj] with x hx hs
    let z := a x
    have hz : z ∈ e.source := e.map_target hx.1
    have ez : F z = l x := e.right_inv hx.1
    have d := (hx.2.differentiableAt (by simp)).hasFDerivAt
    have d' : HasFDerivAt e.symm (fderiv ℂ e.symm (l x)) (F z) := by rw [ez]; exact d
    have idD : HasFDerivAt id
        ((fderiv ℂ e.symm (l x)).comp (J.comp (fderiv ℂ Q z))) z := by
      refine (d'.comp z (J.hasFDerivAt.comp z (dq z))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact (e.left_inv hw).symm
    intro y
    obtain ⟨b,hb⟩ := hs y
    have vz : fderiv ℂ Q z (infinitesimal B z b) = ι y := by
      rw [← hb]
      exact verticalDerivative B P leib z b
    have iv := congrArg (fun T : EndPair E →L[ℂ] EndPair E => T (infinitesimal B z b))
      (idD.unique (hasFDerivAt_id (𝕜 := ℂ) z))
    change fderiv ℂ e.symm (l x) (J (fderiv ℂ Q z (infinitesimal B z b))) =
      infinitesimal B z b at iv
    rw [vz] at iv
    have da : HasFDerivAt a ((fderiv ℂ e.symm (l x)).comp V) x := d.comp x (dl x)
    rw [da.fderiv]
    change fderiv ℂ Q z (fderiv ℂ e.symm (l x) (J (ι y))) = ι y
    rw [iv,vz]
  have da : HasFDerivAt a V 0 := by
    have h : fderiv ℂ a 0 = V := by
      apply ContinuousLinearMap.ext
      intro y
      have h := congrArg J (tangent.self_of_nhds y)
      rw [a0,hJ] at h
      exact h
    rw [← h]
    exact (ca.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have flat : ∀ᶠ x in 𝓝 (0 : E), Q (a x) - ι x = Q (a 0) - ι 0 := by
    refine affineNear (F := Equations E) (fun y => Q (a y)) ι ?_
    filter_upwards [ca,tangent] with x hx ht
    have h : (fderiv ℂ Q (a x)).comp (fderiv ℂ a x) = ι := ContinuousLinearMap.ext ht
    rw [← h]
    exact (dq (a x)).comp x (hx.differentiableAt (by simp)).hasFDerivAt
  have qo : Q o = (0,1,B) := by
    refine Prod.ext ?_ (Prod.ext (one_mul (1 : COp E)) ?_)
    · change P (1 - 1) = 0
      rw [sub_self,map_zero]
    · exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  have translate (x : E) : Q o + ι x = (x,1,B) := by
    rw [qo]
    exact Prod.ext (zero_add x) (Prod.ext (add_zero _) (add_zero _))
  have eq : ∀ᶠ x in 𝓝 (0 : E), Q (a x) = (x,1,B) := by
    filter_upwards [flat] with x hx
    rw [a0,map_zero,sub_zero] at hx
    exact (sub_eq_iff_eq_add.mp hx).trans (translate x)
  refine ⟨P,a,hp,a0,?_,?_,?_⟩
  · have p : (ContinuousLinearMap.fst ℂ (COp E) (COp E)).comp V = B := by
      apply ContinuousLinearMap.ext
      intro x
      change (V x).1 = B x
      rw [v]
      exact mul_one _
    rw [← p]
    exact da.fst
  · filter_upwards [ca,eq] with x hx he
    exact ⟨hx,preservingOfEquations B P (a x) x he,congrArg Prod.fst he⟩
  · filter_upwards [e.open_source.mem_nhds eo] with z hz
    intro hg
    have qz : Q z = (P (z.1 - 1),1,B) := by
      refine Prod.ext rfl (Prod.ext hg.1 (ContinuousLinearMap.ext fun x => ?_))
      apply ContinuousLinearMap.ext
      intro y
      change z.2 (B (z.1 x) (z.1 y)) = B x y
      rw [← hg.2.2]
      exact DFunLike.congr_fun hg.1 (B x y)
    have fz : F z = l (P (z.1 - 1)) := by
      have h : Q z = Q o + ι (P (z.1 - 1)) := qz.trans (translate _).symm
      change J (Q z) = J (Q o) + J (ι (P (z.1 - 1)))
      rw [h,map_add]
    change e.symm (l (P (z.1 - 1))) = z
    rw [← fz]
    exact e.left_inv hz

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
