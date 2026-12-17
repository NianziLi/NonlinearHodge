import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {E H L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]


def line (p a : E) (t : ℝ) := p + t • a

@[simp] theorem line_zero (p a : E) : line p a 0 = p := by simp [line]

lemma along (p a : E) : HasDerivAt (line p a) a 0 := by
  unfold line
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add p

lemma dline {f : E → H} {p : E} (hf : DifferentiableAt ℝ f p) (a : E) :
    HasDerivAt (fun t => f (line p a t)) (fderiv ℝ f p a) 0 := by
  have h := hf.hasFDerivAt
  rw [← line_zero p a] at h
  have l := h.comp_hasDerivAt 0 (along p a)
  rw [line_zero] at l
  exact l

lemma d2 {f : E → H} {p : E} (hf : ContDiffAt ℝ ∞ f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero

lemma symD {f : E → H} {p : E} (hf : ContDiffAt ℝ ∞ f p) (a b : E) :
    fderiv ℝ (fderiv ℝ f) p a b = fderiv ℝ (fderiv ℝ f) p b a :=
  hf.isSymmSndFDerivAt (by simp) a b

def slope (f : H × E → L) (p : H × E) : E →L[ℝ] L :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ H E)

lemma slope_d {f : H × E → L} {p : H × E} (hf : ContDiffAt ℝ ∞ f p)
    {q : ℝ → H × E} {a : H × E} (hq : HasDerivAt q a 0) (he : q 0 = p) :
    HasDerivAt (fun t => slope f (q t)) ((fderiv ℝ (fderiv ℝ f) p a).comp (ContinuousLinearMap.inr ℝ H E)) 0 := by
  have hd := (d2 hf).hasFDerivAt
  rw [← he] at hd
  have e := (hd.comp_hasDerivAt 0 hq).clm_comp
    (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ H E))
  rw [he] at e
  simpa [slope] using e

def differential (F : ℝ × E → E) (x : E) (t : ℝ) := slope F (t,x)

lemma tangent {F : ℝ × E → E} {x : E} {W : E → E}
    (hf : ContDiffAt ℝ ∞ F (0,x)) (hw : DifferentiableAt ℝ W x)
    (hi : ∀ᶠ y in 𝓝 x, F (0,y) = y)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => F (t,y)) (W y) 0) :
    differential F x 0 = 1 ∧ HasDerivAt (differential F x) (fderiv ℝ W x) 0 := by
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have eq : differential F x 0 = 1 := by
    have e := d.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    exact e.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hi)
  have hdt : ∀ᶠ y in 𝓝 x, fderiv ℝ F (0,y) (1,0) = W y := by
    have hc : ContinuousAt (fun y : E => ((0 : ℝ),y)) x := by fun_prop
    have hfn := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hd,hc.preimage_mem_nhds hfn] with y hdy hfy
    change ContDiffAt ℝ 1 F (0,y) at hfy
    have k := (hfy.differentiableAt (by simp)).hasFDerivAt
    exact (k.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk
      (hasDerivAt_const 0 y))).unique hdy
  have dd := ((d2 hf).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x))
    |>.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((1 : ℝ), (0 : E)) x)
  have k := dd.unique (hw.hasFDerivAt.congr_of_eventuallyEq hdt)
  have e := slope_d hf ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 x)) rfl
  refine ⟨eq,?_⟩
  rw [← k]
  convert e using 1
  all_goals try rfl
  apply ContinuousLinearMap.ext
  intro h
  simpa [slope] using symD hf (0,h) (1,0)

lemma inverseD [CompleteSpace E] {T : ℝ → E →L[ℝ] E} {U : E →L[ℝ] E}
    (e : T 0 = 1) (d : HasDerivAt T U 0) :
    HasDerivAt (fun t => Ring.inverse (T t)) (-U) 0 := by
  have k := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
  simp only [inv_one, Units.val_one] at k
  have j : HasFDerivAt Ring.inverse
       (-(ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) 1 1)) (T 0) := e.symm ▸ k
  simpa [Function.comp_def] using j.comp_hasDerivAt 0 d

variable {B F Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- In adapted complex coordinates (b,z(b,x)), the vertical differential dz
intertwines J with i. Likewise the full differential intertwines the complex
structure on the horizontal constant v with i. A holomorphic relative one-form
is a holomorphic coefficient times the vertical differential. -/
def Adapted (J : B × E → E →L[ℝ] E) (Φ : B × E → E →L[ℝ] Z)
    (b : B) (x : E) (v : B) (W : E → E)
    (z : B × E → F) (a : B × F → F →L[ℂ] Z) : Prop :=
  ContDiffAt ℝ ∞ z (b,x) ∧ Function.Injective (slope z (b,x)) ∧
  DifferentiableAt ℂ a (b,z (b,x)) ∧
  (∀ᶠ y in 𝓝 x,
    fderiv ℝ z (b,y) (Complex.I • v,W y) =
      Complex.I • fderiv ℝ z (b,y) (v,0)) ∧
  (∀ᶠ p in 𝓝 (b,x), ∀ h,
    slope z p (J p h) = Complex.I • slope z p h ∧
    Φ p h = a (p.1,z p) (slope z p h))

variable {J : B × E → E →L[ℝ] E} {Φ : B × E → E →L[ℝ] Z}
    {b : B} {x : E} {v : B} {W : E → E}
    {z : B × E → F} {a : B × F → F →L[ℂ] Z}

def ds (z : B × E → F) (p d : B × E) (h : E) :=
  fderiv ℝ (fderiv ℝ z) p d (0,h)

lemma mixed (h : Adapted J Φ b x v W z a) (dw : DifferentiableAt ℝ W x) (u : E) :
    ds z (b,x) (Complex.I • v, W x) u + slope z (b,x) (fderiv ℝ W x u) =
      Complex.I • ds z (b,x) (v,0) u := by
  have d := d2 h.1
  have e := d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)
  have l := e.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) (Complex.I • v) x).prodMk
      dw.hasFDerivAt)
  have r := (e.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (v,(0 : E)) x)).const_smul Complex.I
  have eq := l.unique (r.congr_of_eventuallyEq h.2.2.2.1)
  have k := DFunLike.congr_fun eq u
  simp at k
  unfold ds slope
  rw [symD h.1 (Complex.I • v,W x) (0,u),symD h.1 (v,0) (0,u),add_comm]
  exact k

lemma verticalJ (h : Adapted J Φ b x v W z a) (dj : DifferentiableAt ℝ J (b,x))
    (d : B × E) (u : E) :
    slope z (b,x) (fderiv ℝ J (b,x) d u) =
      Complex.I • ds z (b,x) d u - ds z (b,x) d (J (b,x) u) := by
  have dslope := slope_d h.1 (along (b,x) d) (line_zero _ _)
  have l := dslope.clm_apply ((dline dj d).clm_apply (hasDerivAt_const 0 u))
  have r := (dslope.clm_apply (hasDerivAt_const 0 u)).const_smul Complex.I
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, slope z (line (b,x) d t) (J (line (b,x) d t) u) =
      Complex.I • slope z (line (b,x) d t) u := by
    have hc := (along (b,x) d).continuousAt
    rw [ContinuousAt, line_zero] at hc
    filter_upwards [hc.eventually h.2.2.2.2] with t ht u
    exact (ht u).1
  have e := l.unique (r.congr_of_eventuallyEq (ne.mono (fun _ ht => ht u)))
  simp at e
  rw [eq_sub_iff_add_eq,add_comm]
  exact e

lemma adaptedJ (h : Adapted J Φ b x v W z a) (dw : DifferentiableAt ℝ W x)
    (dj : DifferentiableAt ℝ J (b,x)) (u : E) :
    fderiv ℝ J (b,x) (Complex.I • v,W x) u =
      J (b,x) (fderiv ℝ J (b,x) (v,0) u) +
      fderiv ℝ W x (J (b,x) u) - J (b,x) (fderiv ℝ W x u) := by
  have hj : ∀ u, slope z (b,x) (J (b,x) u) = Complex.I • slope z (b,x) u :=
    fun w => (h.2.2.2.2.self_of_nhds w).1
  have hm (w : E) := eq_sub_of_add_eq (mixed h dw w)
  apply h.2.1
  rw [map_sub,map_add,hj,hj,verticalJ h dj,verticalJ h dj,hm,hm,smul_sub,smul_sub]
  abel

lemma verticalPhi (h : Adapted J Φ b x v W z a) (dp : DifferentiableAt ℝ Φ (b,x))
    (d : B × E) (u : E) :
    fderiv ℝ Φ (b,x) d u =
      fderiv ℂ a (b,z (b,x)) (d.1, fderiv ℝ z (b,x) d) (slope z (b,x) u) +
      a (b,z (b,x)) (ds z (b,x) d u) := by
  have dslope := slope_d h.1 (along (b,x) d) (line_zero _ _)
  have l := (dline dp d).clm_apply (hasDerivAt_const 0 u)
  have dc : HasDerivAt (fun t => ((line (b,x) d t).1,z (line (b,x) d t)))
      (d.1, fderiv ℝ z (b,x) d) 0 := by
    exact (((ContinuousLinearMap.fst ℝ B E).hasFDerivAt).comp_hasDerivAt 0
      (along (b,x) d)).prodMk (dline (h.1.differentiableAt (by simp)) d)
  have ad := h.2.2.1.hasFDerivAt.restrictScalars ℝ
  have ac : HasDerivAt (fun t => a ((line (b,x) d t).1,z (line (b,x) d t)))
      (fderiv ℂ a (b,z (b,x)) (d.1, fderiv ℝ z (b,x) d)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l := a)
      (l' := (fderiv ℂ a (b,z (b,x))).restrictScalars ℝ) 0 _ dc
    simpa using ad
  have ar := (ContinuousLinearMap.restrictScalarsL ℂ F Z ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ac
  have r := ar.clm_apply (dslope.clm_apply (hasDerivAt_const 0 u))
  have hc := (along (b,x) d).continuousAt
  rw [ContinuousAt, line_zero] at hc
  have e := l.unique (r.congr_of_eventuallyEq ((hc.eventually h.2.2.2.2).mono
    (fun t ht => (ht u).2)))
  simp at e
  exact e

lemma adaptedPhi (h : Adapted J Φ b x v W z a) (dw : DifferentiableAt ℝ W x)
    (dp : DifferentiableAt ℝ Φ (b,x)) (u : E) :
    fderiv ℝ Φ (b,x) (Complex.I • v,W x) u =
      Complex.I • fderiv ℝ Φ (b,x) (v,0) u - Φ (b,x) (fderiv ℝ W x u) := by
  have he : (Complex.I • v, fderiv ℝ z (b,x) (Complex.I • v, W x)) =
      Complex.I • (v, fderiv ℝ z (b,x) (v,0)) := by rw [h.2.2.2.1.self_of_nhds]; rfl
  have hm := eq_sub_of_add_eq (mixed h dw u)
  rw [verticalPhi h dp,verticalPhi h dp, (h.2.2.2.2.self_of_nhds _).2]
  dsimp only
  rw [he,map_smul,smul_apply,hm,map_sub,map_smul,smul_add,add_sub_assoc]

/-- Ordinary covariant and conjugation pullbacks by the time-t fiber map. -/
def pullPair (J : B × E → E →L[ℝ] E) (Φ : B × E → E →L[ℝ] Z)
    (b : B) (x : E) (f : ℝ × E → E) (u : E) (t : ℝ) : E × Z :=
  (Ring.inverse (differential f x t) (J (b,f (t,x)) (differential f x t u)),
   Φ (b,f (t,x)) (differential f x t u))

def defect (J : B × E → E →L[ℝ] E) (Φ : B × E → E →L[ℝ] Z)
    (b : B) (x : E) (v : B) (u : E) : E × Z :=
  (fderiv ℝ J (b,x) (Complex.I • v,0) u - J (b,x) (fderiv ℝ J (b,x) (v,0) u),
   fderiv ℝ Φ (b,x) (Complex.I • v,0) u - Complex.I • fderiv ℝ Φ (b,x) (v,0) u)

set_option maxHeartbeats 2400000

lemma pairVariation [CompleteSpace E] (h : Adapted J Φ b x v W z a)
    (dw : DifferentiableAt ℝ W x) (dj : DifferentiableAt ℝ J (b,x))
    (dp : DifferentiableAt ℝ Φ (b,x)) (f : ℝ × E → E) (hf : ContDiffAt ℝ ∞ f (0,x))
    (hi : ∀ᶠ y in 𝓝 x, f (0,y) = y)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f (t,y)) (W y) 0) (u : E) :
    HasDerivAt (pullPair J Φ b x f u) (-defect J Φ b x v u) 0 := by
  obtain ⟨e,d⟩ := tangent hf dw hi hd
  have dt := d.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have bq := (hasDerivAt_const (0 : ℝ) b).prodMk hd.self_of_nhds
  have kj := dj.hasFDerivAt
  have kp := dp.hasFDerivAt
  have eq := hi.self_of_nhds
  rw [← eq] at kj kp
  have aj := (inverseD e d).clm_apply ((kj.comp_hasDerivAt 0 bq).clm_apply dt)
  have ap := (kp.comp_hasDerivAt 0 bq).clm_apply dt
  simp only [Function.comp_apply,eq,e,Ring.inverse_one,one_apply_eq_self,
    map_zero,add_zero,neg_apply] at aj ap
  have hj := adaptedJ h dw dj u
  have hp := adaptedPhi h dw dp u
  have sum : (Complex.I • v, W x) = (Complex.I • v, (0 : E)) + (0,W x) := by simp
  rw [sum,map_add,add_apply] at hj hp
  have eqj : -fderiv ℝ W x (J (b,x) u) + (fderiv ℝ J (b,x) (0,W x) u +
      J (b,x) (fderiv ℝ W x u)) =
      -(fderiv ℝ J (b,x) (Complex.I • v,0) u - J (b,x) (fderiv ℝ J (b,x) (v,0) u)) := by
    rw [eq_sub_of_add_eq' hj]
    abel
  have eqp : fderiv ℝ Φ (b,x) (0,W x) u + Φ (b,x) (fderiv ℝ W x u) =
      -(fderiv ℝ Φ (b,x) (Complex.I • v,0) u - Complex.I • fderiv ℝ Φ (b,x) (v,0) u) := by
    rw [eq_sub_of_add_eq' hp]
    abel
  rw [eqj] at aj
  rw [eqp] at ap
  exact aj.prodMk ap

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
