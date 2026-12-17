import ComplexFiberBundle.Geometry.HolomorphicConnections.RadialTransportCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Abel

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
namespace ComplexFiberBundle.Geometry.HolomorphicConnections.IntrinsicPair

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {n m : ℕ}

/- Li–Sheng, Proposition 2.24. In the intrinsic model a negative lift
is represented by the conjugate of a positive one. The two input lifts
are independent. Construct a common real lift by projecting their vertical
difference, and use integrability only for the bracket calculation. -/

abbrev Mat (n m : ℕ) := Coord n →L[ℝ] TotalModel n m

def readLift (n m : ℕ) : LiftMatrix n m →L[ℝ] Mat n m :=
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Coord n × Coord n) (TotalModel n m) ℝ ℝ
  ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n × Coord n)
    (TotalModel n m)).flip (velocityPair n)).comp R

lemma read_eq (L : LiftMatrix n m) (b : Coord n) :
    doubledParts (positive L b) = (readLift n m L b,-readLift n m L (Complex.I • b)) := by
  change _ = (realBlock _ b, -realBlock _ (Complex.I • b))
  rw [realBlock_apply,realBlock_apply,positive_smul]
  simp only [doubledParts,Complex.star_def,Complex.conj_I,neg_smul,neg_add_rev,
    neg_neg,sub_eq_add_neg,smul_add,smul_neg]

lemma read_injective (n m : ℕ) : Function.Injective (readLift n m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro L h
  have vanish (b : Coord n) : L (b,0) = 0 ∧ L (0,star b) = 0 := by
    have e := read_eq L b
    rw [h] at e
    have ha : L (b,0) + L (0,star b) = 0 := congrArg Prod.fst e
    have hs : Complex.I • (L (0,star b) - L (b,0)) = 0 := by
      have he := congrArg Prod.snd e
      simpa only [doubledParts,positive,zero_apply,neg_zero] using he
    have eq := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left Complex.I_ne_zero)
    rw [eq,← two_smul ℝ] at ha
    have h₁ := (smul_eq_zero.mp ha).resolve_left (by norm_num)
    exact ⟨h₁,eq.trans h₁⟩
  apply ContinuousLinearMap.ext
  rintro ⟨b,c⟩
  have hc := (vanish (star c)).2
  rw [star_star] at hc
  rw [show (b,c) = (b,(0 : Coord n)) + (0,c) by simp,map_add,(vanish b).1,hc,add_zero]
  rfl

lemma real_dim (n m : ℕ) : Module.finrank ℝ (LiftMatrix n m) = Module.finrank ℝ (Mat n m) := by
  have h (a b : ℕ) : Module.finrank ℝ (TotalModel a b) =
      2 * Module.finrank ℂ (TotalModel a b) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  have j : Module.finrank ℝ (Coord n) = 2 * Module.finrank ℂ (Coord n) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  unfold LiftMatrix Mat
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,
    ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Coord n × Coord n)
      (F' := TotalModel n m)).finrank_eq,
    ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coord n)
      (F' := TotalModel n m)).finrank_eq,
    Module.finrank_linearMap,Module.finrank_linearMap,h,j,Module.finrank_prod,← two_mul]
  simp only [mul_assoc,mul_left_comm]

def readEquiv (n m : ℕ) : LiftMatrix n m ≃L[ℝ] Mat n m :=
  ContinuousLinearEquiv.ofBijective (readLift n m)
    (LinearMap.ker_eq_bot.mpr (read_injective n m))
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (readLift n m).toLinearMap) (real_dim n m)).mp (read_injective n m)))


variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}

omit [T2Space S] in
theorem base_I (s t x : S)
    (hs : x ∈ (chartAt (Coord n) s).source) (ht : x ∈ (chartAt (Coord n) t).source)
    (b : Coord n) :
    transitionD (chartAt (Coord n) s) (chartAt (Coord n) t) x (Complex.I • b) =
      Complex.I • transitionD (chartAt (Coord n) s) (chartAt (Coord n) t) x b := by
  have hi : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1
      (chartAt (Coord n) s).symm (chartAt (Coord n) s).target := contMDiffOn_chart_symm
  have ho : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1
      (chartAt (Coord n) t) (chartAt (Coord n) t).source := contMDiffOn_chart
  have h' : (chartAt (Coord n) s).symm (chartAt (Coord n) s x) ∈
      (chartAt (Coord n) t).source := by rw [(chartAt (Coord n) s).left_inv hs]; exact ht
  have h := (ho.contMDiffAt ((chartAt (Coord n) t).open_source.mem_nhds h')).comp _
    (hi.contMDiffAt ((chartAt (Coord n) s).open_target.mem_nhds
      ((chartAt (Coord n) s).map_source hs)))
  have hd := (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  unfold transitionD
  dsimp only [Function.comp_def] at hd
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ _ _) _ _

lemma recover (M : Mat n m) : readLift n m ((readEquiv n m).symm M) = M :=
  (readEquiv n m).apply_symm_apply M

def ofMaps (P : ComplexBundle n m Y f) (A : S × Y → TotalModel n m → Mat n m)
    (hs : ∀ i x, x ∈ (P.chart i).source → ContDiffAt ℝ ∞ (A i) (P.chart i x))
    (hp : ∀ i x, x ∈ (P.chart i).source → ∀ b, (A i (P.chart i x) b).1 = b)
    (hc : ∀ i j x, x ∈ (P.chart i).source → x ∈ (P.chart j).source → ∀ b,
      A j (P.chart j x)
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) b) =
      transitionD (P.chart i) (P.chart j) x (A i (P.chart i x) b)) :
    OneZeroConnection P where
  coeff i z := (readEquiv n m).symm (A i z)
  smooth i x hx := (readEquiv n m).symm.contDiff.contDiffAt.comp _ (hs i x hx)
  projects := by
    intro i x hi b
    dsimp only
    rw [read_eq,recover,projection_real P i x hi]
    exact Prod.ext (hp i x hi b) (congrArg Neg.neg (hp i x hi _))
  compatible := by
    intro i j x hi hj b
    dsimp only
    have hb := base_I i.1 j.1 (f x)
      (P.patch_in _ ((P.chart_source _ _).mp hi).1)
      (P.patch_in _ ((P.chart_source _ _).mp hj).1) b
    rw [read_eq,read_eq,recover,recover,← hb,hc i j x hi hj b,hc i j x hi hj]
    exact Prod.ext rfl (map_neg _ _).symm

def blend (A B : OneZeroConnection P) (i : S × Y) (z : TotalModel n m) :
    Mat n m :=
  (2:ℝ)⁻¹ • (A.toReal.lift i z + B.toReal.lift i z +
    (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)).comp
      ((P.J i z).comp (((ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).comp
        (B.toReal.lift i z - A.toReal.lift i z)).comp (j0 n))))

theorem blend_apply (A B : OneZeroConnection P) (i : S × Y) (z : TotalModel n m)
    (b : Coord n) :
    blend A B i z b = (2:ℝ)⁻¹ • (H A i b z + H B i b z +
      (0,P.J i z ((H B i (Complex.I • b) z).2 - (H A i (Complex.I • b) z).2))) := rfl

theorem real_smooth (A : OneZeroConnection P) (i : S × Y) (x : X)
    (hx : x ∈ (P.chart i).source) : ContDiffAt ℝ ∞ (A.toReal.lift i) (P.chart i x) :=
  (readLift n m).contDiff.contDiffAt.comp _ (A.smooth i x hx)

theorem rotate_overlap (A B : OneZeroConnection P) (i j : S × Y) (x : X)
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) (b : Coord n) :
    let D := transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x)
    let T := transitionD (P.chart i) (P.chart j) x
    let u (k : S × Y) (v : Coord n) := (H B k v (P.chart k x)).2 - (H A k v (P.chart k x)).2
    T (0,P.J i (P.chart i x) (u i b)) = (0,P.J j (P.chart j x) (u j (D b))) := by
  intro D T u
  have hu : ((0 : Coord n),u i b) = H B i b (P.chart i x) - H A i b (P.chart i x) := by
    apply Prod.ext
    · change (0 : Coord n) = _ - _
      rw [H_base B _ _ _ ((P.chart i).map_source hi),
        H_base A _ _ _ ((P.chart i).map_source hi),sub_self]
    · rfl
  have hb (C : OneZeroConnection P) :
      H C j (D b) (P.chart j x) = T (H C i b (P.chart i x)) :=
    C.toReal.compatible i j x hi hj b
  have hv : (T (0,u i b)).2 = u j (D b) := by
    rw [hu,map_sub,← hb,← hb]
    rfl
  exact (P.change_J i j x hi hj (u i b)).trans
    (congrArg (fun v => ((0 : Coord n),P.J j (P.chart j x) v)) hv)

def combined (A B : OneZeroConnection P) : OneZeroConnection P :=
  ofMaps P (blend A B)
    (by
      intro i x hi
      have ha := real_smooth A i x hi
      have hb := real_smooth B i x hi
      have h := P.smooth_J i _ ((P.chart i).map_source hi)
      have h₁ := (contDiffAt_const (c := ContinuousLinearMap.snd ℝ (Coord n) (Coord m))).clm_comp
        (hb.sub ha)
      have h₂ := h.clm_comp (h₁.clm_comp (contDiffAt_const (c := j0 n)))
      have h₃ := (contDiffAt_const (c := ContinuousLinearMap.inr ℝ (Coord n) (Coord m))).clm_comp h₂
      exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul ((ha.add hb).add h₃))
    (by
      intro i x hi b
      rw [blend_apply,Prod.smul_fst,Prod.fst_add,Prod.fst_add,
        H_base A i b _ ((P.chart i).map_source hi),H_base B i b _ ((P.chart i).map_source hi),
        add_zero,← two_smul ℝ,inv_smul_smul₀ (two_ne_zero' ℝ)])
    (by
      intro i j x hi hj b
      have hb := base_I i.1 j.1 (f x)
        (P.patch_in _ ((P.chart_source _ _).mp hi).1)
        (P.patch_in _ ((P.chart_source _ _).mp hj).1) b
      rw [blend_apply,blend_apply,map_smul,map_add,map_add,rotate_overlap A B i j x hi hj,
        ← hb]
      have e (C : OneZeroConnection P) :
          H C j (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) b)
            (P.chart j x) =
          transitionD (P.chart i) (P.chart j) x (H C i b (P.chart i x)) :=
        C.toReal.compatible i j x hi hj b
      rw [e,e])

lemma double_H (A B : OneZeroConnection P) (i : S × Y) (b : Coord n) (z : TotalModel n m) :
    H (combined A B) i b z + H (combined A B) i b z = H A i b z + H B i b z +
      (0,P.J i z ((H B i (Complex.I • b) z).2 - (H A i (Complex.I • b) z).2)) := by
  have he : H (combined A B) i b z = blend A B i z b :=
    DFunLike.congr_fun (recover (blend A B i z)) b
  rw [he,blend_apply,← two_smul ℝ,smul_inv_smul₀ (two_ne_zero' ℝ)]

lemma double_F (A B : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target) (v : Coord m) :
    fiberLin (combined A B) i b z v + fiberLin (combined A B) i b z v =
    fiberLin A i b z v + fiberLin B i b z v +
      (P.J i z (fiberLin B i (Complex.I • b) z v - fiberLin A i (Complex.I • b) z v) +
        fderiv ℝ (P.J i) z (0,v) ((H B i (Complex.I • b) z).2 -
          (H A i (Complex.I • b) z).2)) := by
  have hh (C : OneZeroConnection P) (c : Coord n) :=
    ((H_smooth C i c z hz).differentiableAt (by simp)).hasFDerivAt
  have hj := ((P.smooth_J i z hz).differentiableAt (by simp)).hasFDerivAt
  have hu := (hh B (Complex.I • b)).snd.sub (hh A (Complex.I • b)).snd
  have hr := ((hh A b).snd.add (hh B b).snd).add (hj.clm_apply hu)
  have hc := (hh (combined A B) b).snd.add (hh (combined A B) b).snd
  have eq := hc.unique (hr.congr_of_eventuallyEq
    (Eventually.of_forall (fun y => congrArg Prod.snd (double_H A B i b y))))
  have e := DFunLike.congr_fun eq (0,v)
  change (fderiv ℝ (H (combined A B) i b) z (0,v)).2 +
      (fderiv ℝ (H (combined A B) i b) z (0,v)).2 =
    (fderiv ℝ (H A i b) z (0,v)).2 + (fderiv ℝ (H B i b) z (0,v)).2 +
    (P.J i z ((fderiv ℝ (H B i (Complex.I • b)) z (0,v)).2 -
      (fderiv ℝ (H A i (Complex.I • b)) z (0,v)).2) +
        fderiv ℝ (P.J i) z (0,v) ((H B i (Complex.I • b) z).2 -
          (H A i (Complex.I • b) z).2)) at e
  simpa only [vertical_dH _ _ _ hz] using e

lemma double_rate (A B : OneZeroConnection P) (i : S × Y) (b : Coord n)
    (z : TotalModel n m) (v : Coord m) :
    rate (combined A B) i b z v + rate (combined A B) i b z v =
    rate A i b z v + rate B i b z v + fderiv ℝ (P.J i) z
      (0,P.J i z ((H B i (Complex.I • b) z).2 - (H A i (Complex.I • b) z).2)) v := by
  unfold rate
  have e := congrArg (fderiv ℝ (P.J i) z) (double_H A B i b z)
  simp only [map_add] at e
  exact DFunLike.congr_fun e v

lemma double_defect (A B : OneZeroConnection P) (i : S × Y) (b : Coord n)
    {z : TotalModel n m} (hz : z ∈ (P.chart i).target) (v : Coord m) :
    defect (combined A B) i b z v + defect (combined A B) i b z v =
    defect A i b z v + defect B i b z v +
      P.J i z (defect B i (Complex.I • b) z v - defect A i (Complex.I • b) z v) := by
  let c := Complex.I • b
  let u := (H B i c z).2 - (H A i c z).2
  have hu : ((0 : Coord n),u) = H B i c z - H A i c z := by
    apply Prod.ext
    · change (0 : Coord n) = (H B i c z).1 - (H A i c z).1
      rw [H_base B _ _ _ hz,H_base A _ _ _ hz,sub_self]
    · rfl
  have hn := P.integrable i z hz u v
  unfold verticalNijenhuis at hn
  dsimp only at hn
  rw [hu,map_sub (fderiv ℝ (P.J i) z),sub_apply] at hn
  change fderiv ℝ (P.J i) z (0,P.J i z u) v - fderiv ℝ (P.J i) z (0,P.J i z v) u +
    P.J i z (fderiv ℝ (P.J i) z (0,v) u -
      (rate B i c z v - rate A i c z v)) = 0 at hn
  have hh := sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left hn)
  dsimp only [u,c] at hh
  unfold defect
  rw [sub_add_sub_comm,add_add_add_comm,← map_add (P.J i z),
    double_rate,double_F A B i b hz,double_F A B i b hz,hh]
  simp only [map_add,map_sub,P.square_J i z hz]
  abel

/-- A relatively holomorphic positive lift and an independent mixed negative
lift (presented by its conjugate) suffice for a single real connection with
both lifting properties. No compactness is required. -/
theorem combineIndependentLifts (A B : OneZeroConnection P)
    (ha : Lifting A (-j0 n)) (hb : Lifting B (j0 n)) :
    Lifting (combined A B) (-j0 n) ∧ Lifting (combined A B) (j0 n) := by
  apply (section_criterion _).mpr
  intro i z hz b v
  let W : TotalModel n m → Coord m := fun _ => v
  have hW : ContDiffAt ℝ ∞ W z := contDiffAt_const
  have e (C : OneZeroConnection P) (c : Coord n) :
      defect C i c z v = vertBracket C i c z (rotate P i W) -
        P.J i z (vertBracket C i c z W) :=
    (bracket_defect C i c hz (hW.differentiableAt (by simp))).symm
  have eA : defect A i b z v = P.J i z (defect A i (Complex.I • b) z v) := by
    have h := (relative_iff A).mp ha i z hz b W hW
    rw [e,e,sub_eq_iff_eq_add.mp h,map_add,map_sub,P.square_J i z hz]
    abel
  have eB : defect B i b z v = -P.J i z (defect B i (Complex.I • b) z v) := by
    have h := (mixed_iff B).mp hb i z hz b W hW
    rw [e,e,eq_sub_of_add_eq h,map_sub,map_sub,P.square_J i z hz]
    abel
  apply smul_right_injective (Coord m) (two_ne_zero' ℝ)
  dsimp only
  rw [smul_zero,two_smul,double_defect A B i b hz,eA,eB,map_sub]
  abel

end ComplexFiberBundle.Geometry.HolomorphicConnections.IntrinsicPair
end
