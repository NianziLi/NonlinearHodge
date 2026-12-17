import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Lemma 5.26 near line 2205.
This file proves the coordinate-change estimate needed for the smooth
compact-intersection test. We work with jets at moving points. The chain
rule expresses each directional derivative using fixed smooth weights
and higher derivatives in the original coordinates.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.Mabuchi.ScalarJets

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ

abbrev Index (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

def vec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : Index E) : E :=
  Module.finBasis ℝ E j

def coord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : Index E) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord j).toContinuousLinearMap

theorem expandLinear [FiniteDimensional ℝ E] (A : E →L[ℝ] ℝ) (u : E) :
    A u = ∑ j, coord E j u * A (vec E j) := by
  have he : ∑ j, coord E j u • vec E j = u :=
    (Module.finBasis ℝ E).sum_repr u
  calc
    A u = A (∑ j, coord E j u • vec E j) := congrArg A he.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

theorem smoothJet {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) x := by
  exact hf.iteratedFDeriv_right (m := ∞) (i := n) (by simp)

private lemma nearby {x : E} {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 x, ∀ᶠ y in 𝓝 t, P y := by
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds hx] with t ht
  exact mem_of_superset (ho.mem_nhds ht) hs

theorem jetSub {f g : E → ℝ} {x : E}
    (hf : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ f t)
    (hg : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t) (n : ℕ) :
    iteratedFDeriv ℝ n (fun t => f t - g t) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  induction n generalizing x with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro v
    change iteratedFDeriv ℝ 0 (fun t => f t - g t) x v =
      iteratedFDeriv ℝ 0 f x v - iteratedFDeriv ℝ 0 g x v
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun t => f t - g t) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n g y) := by
      filter_upwards [nearby hf, nearby hg] with y hy hy'
      exact ih (x := y) hy hy'
    have hd : fderiv ℝ (iteratedFDeriv ℝ n (fun t => f t - g t)) x =
        fderiv ℝ (iteratedFDeriv ℝ n f) x -
          fderiv ℝ (iteratedFDeriv ℝ n g) x := by
      refine he.fderiv_eq.trans ?_
      exact (((smoothJet hf.self_of_nhds n).differentiableAt (by simp)).hasFDerivAt.sub
        ((smoothJet hg.self_of_nhds n).differentiableAt (by simp)).hasFDerivAt).fderiv
    apply ContinuousMultilinearMap.ext
    intro v
    change iteratedFDeriv ℝ (n + 1) (fun t => f t - g t) x v =
      iteratedFDeriv ℝ (n + 1) f x v - iteratedFDeriv ℝ (n + 1) g x v
    simp only [iteratedFDeriv_succ_apply_left, hd] <;> rfl

private def evalL {n : ℕ} (v : Fin n → E) : Jet E n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun A => A v
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Jet E n →ₗ[ℝ] ℝ)
    (∏ j, ‖v j‖) (by
      intro A
      change ‖A v‖ ≤ (∏ j, ‖v j‖) * ‖A‖
      rw [mul_comm]
      exact A.le_opNorm v)

private lemma evalFDeriv {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    {n : ℕ} (v : Fin n → E) (w : E) :
    fderiv ℝ (fun t => iteratedFDeriv ℝ n f t v) x w =
      fderiv ℝ (iteratedFDeriv ℝ n f) x w v := by
  have hd : fderiv ℝ (fun t => iteratedFDeriv ℝ n f t v) x =
      (evalL v).comp (fderiv ℝ (iteratedFDeriv ℝ n f) x) :=
    ((evalL v).hasFDerivAt.comp x
      ((smoothJet hf n).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hd] <;> rfl

theorem entrySmooth [FiniteDimensional ℝ E] {g : E → E} {t : E}
    (hg : ContDiffAt ℝ ∞ g t) (w : E) (r : Index E) :
    ContDiffAt ℝ ∞ (fun y => coord E r (fderiv ℝ g y w)) t := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) t := hg.fderiv_right (by simp)
  exact (coord E r).contDiff.contDiffAt.comp t (hd.clm_apply contDiffAt_const)

/-- Scalar families generated locally by pullbacks of vanishing jets.
The neighborhood in the congruence rule works for every sequence index. -/
inductive JetDecay (x : E) (z : ℕ → E) : (ℕ → E → ℝ) → Prop where
  | atom (g : E → E) (f : ℕ → E → ℝ)
      (hg : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t)
      (hf : ∀ᶠ t in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (f i) (g t))
      (hl : ∀ k : ℕ, Tendsto (fun i => iteratedFDeriv ℝ k (f i) (g (z i)))
        atTop (𝓝 0)) (n : ℕ) (v : Fin n → E) :
      JetDecay x z (fun i t => iteratedFDeriv ℝ n (f i) (g t) v)
  | zero : JetDecay x z (fun _ _ => 0)
  | add {f h : ℕ → E → ℝ} (hf : JetDecay x z f) (hh : JetDecay x z h) :
      JetDecay x z (fun i t => f i t + h i t)
  | weight {f : ℕ → E → ℝ} (a : E → ℝ)
      (ha : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ a t) (hf : JetDecay x z f) :
      JetDecay x z (fun i t => a t * f i t)
  | congr {f h : ℕ → E → ℝ} (hf : JetDecay x z f)
      (he : ∀ᶠ t in 𝓝 x, ∀ i, f i t = h i t) : JetDecay x z h

variable {x : E} {z : ℕ → E} {f : ℕ → E → ℝ}

theorem JetDecay.pull (g : E → E) (F : ℕ → E → ℝ)
    (hg : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t)
    (hf : ∀ᶠ t in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (F i) (g t))
    (hl : ∀ k : ℕ, Tendsto (fun i => iteratedFDeriv ℝ k (F i) (g (z i)))
      atTop (𝓝 0)) : JetDecay x z (fun i t => F i (g t)) := by
  simpa only [iteratedFDeriv_zero_apply] using
    (JetDecay.atom (x := x) (z := z) g F hg hf hl 0 (0 : Fin 0 → E))

theorem JetDecay.sum {ι : Type*} (F : ι → ℕ → E → ℝ)
    (hF : ∀ r, JetDecay x z (F r)) (s : Finset ι) :
    JetDecay x z (fun i t => ∑ r ∈ s, F r i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact JetDecay.zero
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact (hF r).add ih

private theorem JetDecay.smooth (h : JetDecay x z f) :
    ∀ᶠ t in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (f i) t := by
  induction h with
  | atom g F hg hf hl n v =>
    filter_upwards [hg, hf] with t ht hF
    intro i
    exact (evalL v).contDiff.contDiffAt.comp t ((smoothJet (hF i) n).comp t ht)
  | zero => exact Eventually.of_forall fun _ _ => contDiffAt_const
  | add hf hh ihf ihh =>
    filter_upwards [ihf, ihh] with t h₁ h₂
    exact fun i => (h₁ i).add (h₂ i)
  | weight a ha hf ih =>
    filter_upwards [ha, ih] with t h₁ h₂
    exact fun i => h₁.mul (h₂ i)
  | congr hf he ih =>
    filter_upwards [ih, nearby he] with t ht he'
    intro i
    apply (ht i).congr_of_eventuallyEq
    exact he'.mono fun _ h => (h i).symm

private theorem JetDecay.vanish (h : JetDecay x z f) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => f i (z i)) atTop (𝓝 0) := by
  induction h with
  | atom g F hg hf hl n v =>
    have ht := ((evalL v).continuous.tendsto 0).comp (hl n)
    rw [map_zero] at ht
    exact ht
  | zero => exact tendsto_const_nhds
  | add hf hh ihf ihh =>
    have ht := ihf.add ihh
    rw [add_zero] at ht
    exact ht
  | weight a ha hf ih =>
    have ht := (ha.self_of_nhds.continuousAt.tendsto.comp hz).mul ih
    rw [mul_zero] at ht
    exact ht
  | congr hf he ih =>
    exact ih.congr' ((hz.eventually he).mono fun i hi => hi i)

variable [FiniteDimensional ℝ E]

/-- The chain rule closes the family under an arbitrary fixed directional
partial derivative. Expanding the differential of the transition map in
a finite basis keeps the new directions independent of the point. -/
private theorem JetDecay.directional (h : JetDecay x z f) (w : E) :
    JetDecay x z (fun i t => fderiv ℝ (f i) t w) := by
  induction h with
  | atom g F hg hf hl n v =>
    let A (r : Index E) (t : E) := coord E r (fderiv ℝ g t w)
    let B (r : Index E) (i : ℕ) (t : E) :=
      iteratedFDeriv ℝ (n + 1) (F i) (g t) (Fin.cons (vec E r) v)
    have hB (r : Index E) : JetDecay x z (fun i t => A r t * B r i t) :=
      JetDecay.weight (A r) (hg.mono fun _ ht => entrySmooth ht w r)
        (JetDecay.atom g F hg hf hl (n + 1) (Fin.cons (vec E r) v))
    refine (JetDecay.sum (fun r i t => A r t * B r i t) hB Finset.univ).congr ?_
    filter_upwards [hg, hf] with t ht hF
    intro i
    let L := fun y : E => iteratedFDeriv ℝ n (F i) y v
    have hL : ContDiffAt ℝ ∞ L (g t) :=
      (evalL v).contDiff.contDiffAt.comp (g t) (smoothJet (hF i) n)
    have hd : fderiv ℝ (fun y => L (g y)) t =
        (fderiv ℝ L (g t)).comp (fderiv ℝ g t) :=
      ((hL.differentiableAt (by simp)).hasFDerivAt.comp t
        (ht.differentiableAt (by simp)).hasFDerivAt).fderiv
    change (∑ r, A r t * B r i t) = fderiv ℝ (fun y => L (g y)) t w
    rw [hd, ContinuousLinearMap.comp_apply,
      expandLinear (fderiv ℝ L (g t)) (fderiv ℝ g t w)]
    apply Finset.sum_congr rfl
    intro r _
    apply congrArg (fun q : ℝ => A r t * q)
    change iteratedFDeriv ℝ (n + 1) (F i) (g t) (Fin.cons (vec E r) v) =
      fderiv ℝ L (g t) (vec E r)
    rw [iteratedFDeriv_succ_apply_left]
    simpa only [Fin.cons_zero, Fin.tail_cons] using
      (evalFDeriv (hF i) v (vec E r)).symm
  | zero =>
    refine (JetDecay.zero (x := x) (z := z)).congr ?_
    exact Eventually.of_forall fun _ _ => by simp
  | @add F G hf hg ihf ihg =>
    refine (ihf.add ihg).congr ?_
    filter_upwards [hf.smooth, hg.smooth] with t hF hG
    intro i
    have hd : fderiv ℝ (fun y => F i y + G i y) t =
        fderiv ℝ (F i) t + fderiv ℝ (G i) t :=
      (((hF i).differentiableAt (by simp)).hasFDerivAt.add
        ((hG i).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact (congrArg (fun D : E →L[ℝ] ℝ => D w) hd).symm
  | @weight F a ha hf ih =>
    have hda : ∀ᶠ t in 𝓝 x,
        ContDiffAt ℝ ∞ (fun y => fderiv ℝ a y w) t := by
      filter_upwards [ha] with t ht
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ a) t := ht.fderiv_right (by simp)
      exact hd.clm_apply contDiffAt_const
    refine ((JetDecay.weight a ha ih).add (JetDecay.weight _ hda hf)).congr ?_
    filter_upwards [ha, hf.smooth] with t ht hF
    intro i
    have hd : fderiv ℝ (fun y => a y * F i y) t =
        a t • fderiv ℝ (F i) t + F i t • fderiv ℝ a t :=
      (HasFDerivAt.mul (ht.differentiableAt (by simp)).hasFDerivAt
        ((hF i).differentiableAt (by simp)).hasFDerivAt).fderiv
    change a t * fderiv ℝ (F i) t w + fderiv ℝ a t w * F i t =
      fderiv ℝ (fun y => a y * F i y) t w
    rw [hd]
    exact congrArg (fun r : ℝ => a t * fderiv ℝ (F i) t w + r)
      (mul_comm (fderiv ℝ a t w) (F i t))
  | @congr F G hf he ih =>
    refine ih.congr ?_
    filter_upwards [nearby he] with t ht
    intro i
    have he' : F i =ᶠ[𝓝 t] G i := ht.mono fun _ hy => hy i
    exact congrArg (fun D : E →L[ℝ] ℝ => D w) he'.fderiv_eq

private theorem JetDecay.evaluated (h : JetDecay x z f) (n : ℕ) (v : Fin n → E) :
    JetDecay x z (fun i t => iteratedFDeriv ℝ n (f i) t v) := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_apply] using h
  | succ n ih =>
    refine ((ih (Fin.tail v)).directional (v 0)).congr ?_
    filter_upwards [h.smooth] with t ht
    intro i
    rw [iteratedFDeriv_succ_apply_left]
    exact evalFDeriv (ht i) (Fin.tail v) (v 0)

private lemma determined {n : ℕ} (T : Jet E n)
    (h : ∀ q : Fin n → Index E, T (fun j => vec E (q j)) = 0) : T = 0 := by
  classical
  have aux (s : Finset (Fin n)) : ∀ v : Fin n → E,
      (∀ j, j ∉ s → ∃ r, v j = vec E r) → T v = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      have hh (j : Fin n) := hv j (by simp)
      choose q hq using hh
      exact (congrArg (fun u : Fin n → E => T u) (funext hq)).trans (h q)
    | @insert j s hj ih =>
      intro v hv
      let A : E →ₗ[ℝ] ℝ := T.toMultilinearMap.toLinearMap v j
      have hzero (r : Index E) : A (vec E r) = 0 := by
        change T (Function.update v j (vec E r)) = 0
        apply ih
        intro k hk
        by_cases he : k = j
        · subst k
          exact ⟨r, by simp⟩
        · rw [Function.update_of_ne he]
          exact hv k (by simp [he, hk])
      calc
        T v = A (v j) := by
          change T v = T (Function.update v j (v j))
          rw [Function.update_eq_self]
        _ = ∑ r, coord E r (v j) * A (vec E r) :=
          expandLinear A.toContinuousLinearMap (v j)
        _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hzero, mul_zero]
  apply ContinuousMultilinearMap.ext
  intro v
  exact aux Finset.univ v fun j hj => (hj (Finset.mem_univ j)).elim

/-- Convergence of every scalar directional test implies convergence in the
operator norm of the full jet, by finite-dimensional reconstruction. -/
theorem JetDecay.tendsto_jet (h : JetDecay x z f) (hz : Tendsto z atTop (𝓝 x))
    (n : ℕ) : Tendsto (fun i => iteratedFDeriv ℝ n (f i) (z i)) atTop (𝓝 0) := by
  classical
  let L : Jet E n →ₗ[ℝ] ((Fin n → Index E) → ℝ) :=
    { toFun := fun T q => T (fun j => vec E (q j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    intro T U he
    apply sub_eq_zero.mp
    apply determined
    intro q
    exact sub_eq_zero.mpr (congrFun he q)
  let e := LinearEquiv.ofInjective L hi
  have hs : Tendsto (fun i => e (iteratedFDeriv ℝ n (f i) (z i)))
      atTop (𝓝 (e 0)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro q
    exact (h.evaluated n (fun j => vec E (q j))).vanish hz
  have hc : Continuous (fun v => e.symm v) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hc.tendsto (e 0)).comp hs

end ComplexFiberBundle.Geometry.Mabuchi.ScalarJets

end
