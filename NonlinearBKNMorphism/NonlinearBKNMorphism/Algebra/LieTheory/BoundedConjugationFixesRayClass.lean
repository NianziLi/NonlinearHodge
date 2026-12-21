import NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section

open Filter
open scoped Topology BigOperators

namespace NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass

open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

/- Li–Sheng, arXiv:2602.13838v3, §5, G-harmonic metrics and Higgs
bundles, line 1986. This is the bounded-conjugation step in the
bounded-displacement argument for Theorem 5.16.

We use the exponential coordinates of CartanAdjointWeightFlow. The proof
works for every compact K, in particular the compact real form stabilizing
the fiber metric. Reductivity is expressed by complete reducibility of the
adjoint module. The central projection constructed below annihilates the
span of all brackets, implementing the central-derived splitting argument. -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private lemma disjointZero {P Q : Submodule ℂ E} (h : Disjoint P Q)
    {x : E} (hp : x ∈ P) (hq : x ∈ Q) : x = 0 := by
  have hx : x ∈ P ⊓ Q := ⟨hp, hq⟩
  have hb : x ∈ (⊥ : Submodule ℂ E) := h.le_bot hx
  rw [Submodule.mem_bot] at hb
  exact hb

private lemma makeProjection (P Q : Submodule ℂ E) (hd : Disjoint P Q)
    (hs : P ⊔ Q = ⊤) :
    ∃ f : E →ₗ[ℂ] E, (∀ x, f x ∈ P) ∧
      (∀ x ∈ P, f x = x) ∧ (∀ x ∈ Q, f x = 0) := by
  classical
  have dec (x : E) : ∃ y : E, y ∈ P ∧ x - y ∈ Q := by
    have hx : x ∈ P ⊔ Q := by simp [hs]
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨y, hy, ?_⟩
    rw [show y + z - y = z by abel]
    exact hz
  let p : E → E := fun x => (dec x).choose
  have hp (x : E) : p x ∈ P := (dec x).choose_spec.1
  have hq (x : E) : x - p x ∈ Q := (dec x).choose_spec.2
  have uniquePart (x y : E) (hy : y ∈ P) (hxy : x - y ∈ Q) : p x = y := by
    apply sub_eq_zero.mp
    refine disjointZero hd (P.sub_mem (hp x) hy) ?_
    rw [show p x - y = (x - y) - (x - p x) by abel]
    exact Q.sub_mem hxy (hq x)
  let f : E →ₗ[ℂ] E :=
    { toFun := p
      map_add' := by
        intro x y
        apply uniquePart
        · exact P.add_mem (hp x) (hp y)
        · rw [show x + y - (p x + p y) = (x - p x) + (y - p y) by abel]
          exact Q.add_mem (hq x) (hq y)
      map_smul' := by
        intro a x
        change p (a • x) = a • p x
        apply uniquePart
        · exact P.smul_mem a (hp x)
        · rw [← smul_sub]
          exact Q.smul_mem a (hq x) }
  refine ⟨f, hp, ?_, ?_⟩
  · intro x hx
    exact uniquePart x x hx (by rw [sub_self]; exact Q.zero_mem)
  · intro x hx
    exact uniquePart x 0 P.zero_mem (by rwa [sub_zero])

private lemma agreeOnWeights (V : ℝ → Submodule ℂ E)
    (ht : (⨆ r : ℝ, V r) = ⊤) (L M : E →ₗ[ℂ] E)
    (h : ∀ r : ℝ, ∀ x ∈ V r, L x = M x) (x : E) : L x = M x := by
  have he : (⨆ r : ℝ, V r) ≤ LinearMap.ker (L - M) := by
    refine iSup_le ?_
    intro r y hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact h r y hy
  have hx : x ∈ ⨆ r : ℝ, V r := by simp [ht]
  have hm := he hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hm
  exact hm

/- The independent finite family of eigenspaces gives actual linear
projections and a finite reconstruction formula. -/
private lemma weightProjections (V : ℝ → Submodule ℂ E)
    (ht : (⨆ r : ℝ, V r) = ⊤)
    (hd : ∀ r : ℝ, Disjoint (V r) (⨆ (s : ℝ) (_ : s ≠ r), V s))
    (hf : Set.Finite {r : ℝ | V r ≠ ⊥}) :
    ∃ P : ℝ → (E →ₗ[ℂ] E), (∀ r x, P r x ∈ V r) ∧
      (∀ r s : ℝ, s ≠ r → ∀ x ∈ V s, P r x = 0) ∧
      ∀ x : E, (∑ r ∈ hf.toFinset, P r x) = x := by
  classical
  let W (r : ℝ) : Submodule ℂ E := ⨆ (s : ℝ) (_ : s ≠ r), V s
  have other (r s : ℝ) (h : s ≠ r) : V s ≤ W r := by
    unfold W
    exact le_iSup_of_le s (le_iSup_of_le h le_rfl)
  have full (r : ℝ) : V r ⊔ W r = ⊤ := by
    apply top_unique
    rw [← ht]
    refine iSup_le ?_
    intro s
    by_cases h : s = r
    · subst s
      exact le_sup_left
    · exact (other r s h).trans le_sup_right
  have proj (r : ℝ) := makeProjection (V r) (W r) (hd r) (full r)
  let P : ℝ → (E →ₗ[ℂ] E) := fun r => (proj r).choose
  have pmem (r : ℝ) (x : E) : P r x ∈ V r := (proj r).choose_spec.1 x
  have off (r s : ℝ) (h : s ≠ r) (x : E) (hx : x ∈ V s) : P r x = 0 :=
    (proj r).choose_spec.2.2 x (other r s h hx)
  refine ⟨P, pmem, off, ?_⟩
  let F := hf.toFinset
  let total : E →ₗ[ℂ] E := ∑ s ∈ F, P s
  have ev (y : E) : total y = ∑ s ∈ F, P s y := by
    simp only [total, LinearMap.sum_apply]
  have step (r : ℝ) (y : E) (hy : y ∈ V r) :
      total y = (LinearMap.id : E →ₗ[ℂ] E) y := by
    rw [ev, LinearMap.id_apply]
    by_cases hr : r ∈ F
    · rw [Finset.sum_eq_single_of_mem r hr]
      · exact (proj r).choose_spec.2.1 y hy
      · intro s _ hs
        exact off s r (Ne.symm hs) y hy
    · have hb : V r = ⊥ := by
        by_contra hn
        exact hr (hf.mem_toFinset.mpr hn)
      rw [hb, Submodule.mem_bot] at hy
      simp [hy]
  intro x
  have h := agreeOnWeights V ht total LinearMap.id step x
  rw [ev, LinearMap.id_apply] at h
  exact h

private def higher (V : ℝ → Submodule ℂ E) (r : ℝ) : Submodule ℂ E :=
  ⨆ (s : ℝ) (_ : r < s), V s

private lemma intoHigher (V : ℝ → Submodule ℂ E) {r s : ℝ} (h : r < s) :
    V s ≤ higher V r := by
  unfold higher
  exact le_iSup_of_le s (le_iSup_of_le h le_rfl)

private lemma moveHigher (V : ℝ → Submodule ℂ E) (T : E →ₗ[ℂ] E)
    (h : ∀ r : ℝ, ∀ x ∈ V r, T x ∈ V r ⊔ higher V r)
    (r : ℝ) {x : E} (hx : x ∈ higher V r) : T x ∈ higher V r := by
  have inc : higher V r ≤ (higher V r).comap T := by
    unfold higher
    refine iSup_le fun s => iSup_le fun hs => ?_
    intro y hy
    change T y ∈ higher V r
    have hsub : higher V s ≤ higher V r := by
      unfold higher
      refine iSup_le fun t => iSup_le fun ht => ?_
      exact intoHigher V (lt_trans hs ht)
    exact (sup_le (intoHigher V hs) hsub) (h s y hy)
  exact inc hx

end Linear

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] (c : ExpChart G E)

/-- The complete reducibility definition of reductivity for the complex
Lie algebra, with its adjoint action computed in exponential coordinates. -/
def AdjointCompletelyReducible : Prop :=
  ∀ J : Submodule ℂ E, (∀ x y : E, y ∈ J → c.ad x y ∈ J) →
    ∃ Q : Submodule ℂ E, Disjoint J Q ∧ J ⊔ Q = ⊤ ∧
      ∀ x y : E, y ∈ Q → c.ad x y ∈ Q

/-- The sum of all strictly positive real weight spaces of ad A. -/
def positiveWeightSpace (A : E) : Submodule ℂ E :=
  ⨆ (r : ℝ) (_ : 0 < r), (c.ad A).eigenspace (r : ℂ)

private def weight (A : E) (r : ℝ) : Submodule ℂ E :=
  (c.ad A).eigenspace (r : ℂ)

private lemma memWeight (A : E) (r : ℝ) (v : E) :
    v ∈ weight c A r ↔ c.ad A v = (r : ℂ) • v := by
  unfold weight
  rw [Module.End.mem_eigenspace_iff]

private lemma castAct (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
  change algebraMap ℝ ℂ r • x = r • x
  rw [← mul_one (algebraMap ℝ ℂ r), ← Algebra.smul_def, smul_assoc, one_smul]

/- Differential identities needed in addition to the public weight theorem.
They follow from the two chart operations in ExpChart. -/
private lemma expNeg (x : E) : c.exp (-x) = (c.exp x)⁻¹ := by
  have h : c.exp (-x) * c.exp x = 1 := by
    simpa only [neg_add_cancel, zero_smul, c.exp_zero, neg_one_smul, one_smul]
      using (c.exp_add x (-1) 1).symm
  calc
    c.exp (-x) = c.exp (-x) * (c.exp x * (c.exp x)⁻¹) := by
      rw [mul_inv_cancel, mul_one]
    _ = (c.exp x)⁻¹ := by rw [← mul_assoc, h, one_mul]

private lemma oneChart : (1 : G) ∈ c.exp.target ∧ c.exp.symm (1 : G) = 0 := by
  constructor
  · simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  · simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem

private lemma conjugationInfo (g : G) :
    c.conjugation g 0 = 0 ∧ HasFDerivAt (c.conjugation g) (c.Ad g) 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), g * c.exp x * g⁻¹ ∈ c.exp.target := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ExpChart.conjugation, c.exp_zero, mul_one, mul_inv_cancel,
      (oneChart c).2]
  · let i := ContinuousLinearMap.inl ℂ E E
    have hd : DifferentiableAt ℂ (chartProduct c.exp g) (i 0) := by
      rw [map_zero]
      exact (c.mul_chart g).self_of_nhds.1
    have he : c.conjugation g = chartProduct c.exp g ∘ i := by
      funext x
      change c.exp.symm (g * c.exp x * g⁻¹) =
        c.exp.symm (g * c.exp x * g⁻¹ * c.exp 0)
      rw [c.exp_zero, mul_one]
    have h : DifferentiableAt ℂ (c.conjugation g) 0 := by
      rw [he]
      exact hd.comp (0 : E) i.differentiableAt
    exact h.hasFDerivAt
  · have h : ContinuousAt (fun x : E => g * c.exp x * g⁻¹) 0 :=
      (continuousAt_const.mul (c.exp.continuousAt c.zero_mem)).mul continuousAt_const
    exact h.tendsto.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero, mul_one, mul_inv_cancel] using (oneChart c).1))

private lemma actOne (x : E) : c.Ad 1 x = x := by
  have hd : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℂ E) 0 :=
    (ContinuousLinearMap.id ℂ E).hasFDerivAt
  have he : c.conjugation 1 =ᶠ[𝓝 (0 : E)] (fun y : E => y) := by
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with y hy
    change c.exp.symm ((1 : G) * c.exp y * (1 : G)⁻¹) = y
    rw [one_mul, inv_one, mul_one, c.exp.left_inv hy]
  exact congrArg (fun L : E →L[ℂ] E => L x) (hd.congr_of_eventuallyEq he).fderiv

private lemma actMul (g h : G) (x : E) : c.Ad (g * h) x = c.Ad g (c.Ad h x) := by
  have dg : HasFDerivAt (c.conjugation g) (c.Ad g) (c.conjugation h 0) := by
    rw [(conjugationInfo c h).1]
    exact (conjugationInfo c g).2.1
  have dd := dg.comp (0 : E) (conjugationInfo c h).2.1
  have he : c.conjugation (g * h) =ᶠ[𝓝 (0 : E)]
      c.conjugation g ∘ c.conjugation h := by
    filter_upwards [(conjugationInfo c h).2.2] with y hy
    change c.exp.symm (g * h * c.exp y * (g * h)⁻¹) =
      c.exp.symm (g * c.exp (c.exp.symm (h * c.exp y * h⁻¹)) * g⁻¹)
    rw [c.exp.right_inv hy]
    simp only [mul_inv_rev, mul_assoc]
  exact congrArg (fun L : E →L[ℂ] E => L x) (dd.congr_of_eventuallyEq he).fderiv

private def orbitLinear (y : E) : E →L[ℂ] E :=
  (ContinuousLinearMap.apply ℂ E y).comp
    (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0)

/- Differentiate the conjugating product first in its middle variable.
The resulting two partial derivatives depend differentiably on x by the
second differentiability condition in the multiplication chart. -/
private lemma orbitD (y : E) :
    HasFDerivAt (fun x : E => c.Ad (c.exp x) y) (orbitLinear c y) 0 := by
  let m : E × E → E := chartProduct c.exp 1
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  let k : E →L[ℂ] E × E :=
    (ContinuousLinearMap.id ℂ E).prod (-(ContinuousLinearMap.id ℂ E))
  have val (x z : E) : m (x, z) = c.exp.symm (c.exp x * c.exp z) := by
    simp [m, chartProduct]
  have hm := c.mul_chart 1
  have near (p : E →L[ℂ] E × E) :
      ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ m (p x) := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using p.continuous.tendsto (0 : E)
    exact ht.eventually (hm.mono fun _ h => h.1)
  have block (p q : E →L[ℂ] E × E) :
      DifferentiableAt ℂ (fun x : E => (fderiv ℂ m (p x)).comp q) 0 := by
    have hh : DifferentiableAt ℂ (fderiv ℂ m) (p 0) := by
      rw [map_zero]
      exact hm.self_of_nhds.2
    have hq : DifferentiableAt ℂ (fun _ : E => q) 0 := by
      apply differentiableAt_const
    exact (hh.comp (0 : E) p.differentiableAt).clm_comp hq
  have diff : DifferentiableAt ℂ (fun x : E => c.Ad (c.exp x)) 0 := by
    refine ((block k i).clm_comp (block i j)).congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem, near i, near k]
      with x hx hi hk
    have dleft : HasFDerivAt (fun u : E => (x, u)) j 0 := by
      have dc : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) 0 := by
        apply hasFDerivAt_const
      exact dc.prodMk (ContinuousLinearMap.id ℂ E).hasFDerivAt
    let R : E → E × E := fun u => (u, -x)
    have dright : HasFDerivAt R i x := by
      have dc : HasFDerivAt (fun _ : E => -x) (0 : E →L[ℂ] E) x := by
        apply hasFDerivAt_const
      exact (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk dc
    have din : HasFDerivAt (fun u : E => m (x, u))
        ((fderiv ℂ m (i x)).comp j) 0 := hi.hasFDerivAt.comp (0 : E) dleft
    have dout : HasFDerivAt (fun u : E => m (u, -x))
        ((fderiv ℂ m (k x)).comp i) (m (x, 0)) := by
      have hx0 : m (x, 0) = x := by
        rw [val, c.exp_zero, mul_one, c.exp.left_inv hx]
      rw [hx0]
      have d : HasFDerivAt m (fderiv ℂ m (k x)) (R x) := hk.hasFDerivAt
      exact d.comp x dright
    have hc : ContinuousAt (fun u : E => c.exp x * c.exp u) 0 :=
      continuousAt_const.mul (c.exp.continuousAt c.zero_mem)
    have ht : ∀ᶠ u in 𝓝 (0 : E), c.exp x * c.exp u ∈ c.exp.target :=
      hc.tendsto.eventually (c.exp.open_target.mem_nhds (by
        simpa only [c.exp_zero, mul_one] using c.exp.map_source hx))
    have eqn : c.conjugation (c.exp x) =ᶠ[𝓝 (0 : E)]
        (fun u : E => m (m (x, u), -x)) := by
      filter_upwards [ht] with u hu
      change c.exp.symm (c.exp x * c.exp u * (c.exp x)⁻¹) = m (m (x, u), -x)
      rw [val, val, c.exp.right_inv hu, expNeg c]
    exact ((dout.comp (0 : E) din).congr_of_eventuallyEq eqn).fderiv
  exact (ContinuousLinearMap.apply ℂ E y).hasFDerivAt.comp (0 : E)
    diff.hasFDerivAt

private lemma logTranslate (g : G) :
    (∀ᶠ h in 𝓝 g, h * g⁻¹ ∈ c.exp.target) ∧
    Tendsto (fun h : G => c.exp.symm (h * g⁻¹)) (𝓝 g) (𝓝 (0 : E)) := by
  have ht : Tendsto (fun h : G => h * g⁻¹) (𝓝 g) (𝓝 (1 : G)) := by
    have hc : Continuous (fun h : G => h * g⁻¹) := continuous_id.mul continuous_const
    simpa only [mul_inv_cancel] using hc.tendsto g
  have hl : Tendsto c.exp.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
    simpa only [(oneChart c).2] using (c.exp.symm.continuousAt (oneChart c).1).tendsto
  exact ⟨ht.eventually (c.exp.open_target.mem_nhds (oneChart c).1), hl.comp ht⟩

private lemma orbitContinuous (y : E) : Continuous (fun g : G => c.Ad g y) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hd : Tendsto (fun x : E => c.Ad (c.exp x) (c.Ad g y))
      (𝓝 0) (𝓝 (c.Ad g y)) := by
    simpa only [c.exp_zero, actOne c] using
      (orbitD c (c.Ad g y)).continuousAt.tendsto
  change Tendsto (fun h : G => c.Ad h y) (𝓝 g) (𝓝 (c.Ad g y))
  refine (hd.comp (logTranslate c g).2).congr' ?_
  filter_upwards [(logTranslate c g).1] with h hh
  change c.Ad (c.exp (c.exp.symm (h * g⁻¹))) (c.Ad g y) = c.Ad h y
  rw [c.exp.right_inv hh, ← actMul c, mul_assoc, inv_mul_cancel, mul_one]

private lemma lineD (x : E) : HasDerivAt (fun t : ℝ => t • x) x 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x

private lemma adjointD (x y : E) :
    HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • x)) y) (c.ad x y) 0 := by
  have h : HasFDerivAt (fun u : E => c.Ad (c.exp u) y)
      ((orbitLinear c y).restrictScalars ℝ) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact (orbitD c y).restrictScalars ℝ
  exact h.comp_hasDerivAt (0 : ℝ) (lineD x)

private lemma bracketAdd (x y z : E) :
    c.ad (x + y) z = c.ad x z + c.ad y z :=
  map_add (orbitLinear c z) x y

private lemma bracketSub (x y z : E) :
    c.ad (x - y) z = c.ad x z - c.ad y z :=
  map_sub (orbitLinear c z) x y

private lemma bracketSelf (x : E) : c.ad x x = 0 := by
  have fixed (t : ℝ) : c.Ad (c.exp (t • x)) x = x := by
    let g := c.exp (t • x)
    have dg : HasFDerivAt (c.conjugation g) ((c.Ad g).restrictScalars ℝ)
        ((0 : ℝ) • x) := by
      rw [zero_smul]
      exact (conjugationInfo c g).2.1.restrictScalars ℝ
    have d := dg.comp_hasDerivAt (0 : ℝ) (lineD x)
    have near : ∀ᶠ s in 𝓝 (0 : ℝ), s • x ∈ c.exp.source :=
      (lineD x).continuousAt.tendsto.eventually (c.exp.open_source.mem_nhds (by
        simpa only [zero_smul] using c.zero_mem))
    have he : (fun s : ℝ => s • x) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => c.conjugation g (s • x)) := by
      filter_upwards [near] with s hs
      change s • x = c.exp.symm
        (c.exp (t • x) * c.exp (s • x) * (c.exp (t • x))⁻¹)
      rw [← c.exp_add, add_comm t s, c.exp_add x s t, mul_assoc,
        mul_inv_cancel, mul_one, c.exp.left_inv hs]
    exact (d.congr_of_eventuallyEq he).unique (lineD x)
  have dc : HasDerivAt (fun _ : ℝ => x) (0 : E) 0 := by
    apply hasDerivAt_const
  have dz : HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • x)) x) (0 : E) 0 := by
    refine dc.congr_of_eventuallyEq ?_
    filter_upwards with t
    exact fixed t
  exact (adjointD c x x).unique dz

private lemma bracketEquivariant (g : G) (x y : E) :
    c.ad (c.Ad g x) (c.Ad g y) = c.Ad g (c.ad x y) := by
  have dh : HasFDerivAt (fun u : E => c.Ad (c.exp u) (c.Ad g y))
      (orbitLinear c (c.Ad g y)) (c.conjugation g 0) := by
    rw [(conjugationInfo c g).1]
    exact orbitD c (c.Ad g y)
  have dl := dh.comp (0 : E) (conjugationInfo c g).2.1
  have dr := (c.Ad g).hasFDerivAt.comp (0 : E) (orbitD c y)
  have he : (fun u : E => c.Ad g (c.Ad (c.exp u) y)) =ᶠ[𝓝 (0 : E)]
      (fun u : E => c.Ad (c.exp (c.conjugation g u)) (c.Ad g y)) := by
    filter_upwards [(conjugationInfo c g).2.2] with u hu
    rw [ExpChart.conjugation, c.exp.right_inv hu,
      ← actMul c (g * c.exp u * g⁻¹) g y,
      mul_assoc (g * c.exp u) g⁻¹ g, inv_mul_cancel, mul_one, actMul c]
  exact congrArg (fun L : E →L[ℂ] E => L x)
    ((dl.congr_of_eventuallyEq he).unique dr)

/- An invariant complement of the center contains every bracket. Thus the
projection onto the center vanishes on the entire derived algebra. -/
private lemma centralProjection (red : AdjointCompletelyReducible c) :
    ∃ P : E →ₗ[ℂ] E, (∀ x y : E, P (c.ad x y) = 0) ∧
      ∀ z : E, (∀ y : E, c.ad z y = 0) → P z = z := by
  let C : Submodule ℂ E := ⨅ x : E, LinearMap.ker (c.ad x)
  have mc (z : E) : z ∈ C ↔ ∀ x : E, c.ad x z = 0 := by
    simp only [C, Submodule.mem_iInf, LinearMap.mem_ker]
  have stable : ∀ x y : E, y ∈ C → c.ad x y ∈ C := by
    intro x y hy
    rw [(mc y).mp hy x]
    exact C.zero_mem
  obtain ⟨Q, hd, hs, hQ⟩ := red C stable
  obtain ⟨P, _, hfix, hzero⟩ := makeProjection C Q hd hs
  refine ⟨P, ?_, ?_⟩
  · intro x y
    apply hzero
    have hy : y ∈ C ⊔ Q := by simp [hs]
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, (mc z).mp hz x, zero_add]
    exact hQ x v hv
  · intro z hz
    apply hfix
    apply (mc z).mpr
    intro x
    have h := bracketSelf c (z + x)
    rw [bracketAdd c, map_add, map_add, bracketSelf c z, bracketSelf c x, hz x] at h
    simpa only [zero_add, add_zero] using h

/- The differential of the projected orbit is zero on every exponential
line. Local exponential coordinates and connectedness extend the resulting
identity from exponentials to every element of G. -/
private lemma projectionInvariant [FiniteDimensional ℂ E] [ConnectedSpace G]
    (P : E →ₗ[ℂ] E) (hp : ∀ x y : E, P (c.ad x y) = 0)
    (g : G) (y : E) : P (c.Ad g y) = P y := by
  classical
  let L : E →L[ℂ] E := ⟨P, P.continuous_of_finiteDimensional⟩
  have d0 (X Y : E) :
      HasDerivAt (fun t : ℝ => P (c.Ad (c.exp (t • X)) Y)) (0 : E) 0 := by
    rw [← hp X Y]
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (adjointD c X Y)
  have onExp (X Y : E) : P (c.Ad (c.exp X) Y) = P Y := by
    let f : ℝ → E := fun s => P (c.Ad (c.exp (s • X)) Y)
    have dz (t : ℝ) : HasDerivAt f (0 : E) t := by
      let v := c.Ad (c.exp (t • X)) Y
      let b : ℝ → E := fun s => P (c.Ad (c.exp (s • X)) v)
      let q : ℝ → ℝ := fun s => s - t
      have db : HasDerivAt b (0 : E) (q t) := by
        change HasDerivAt b (0 : E) (t - t)
        rw [sub_self]
        exact d0 X v
      have dq : HasDerivAt q 1 t := (hasDerivAt_id' t).sub_const t
      have dbq : HasDerivAt (b ∘ q) (0 : E) t := by
        simpa only [one_smul] using db.scomp t dq
      refine dbq.congr_of_eventuallyEq ?_
      filter_upwards with s
      change P (c.Ad (c.exp (s • X)) Y) =
        P (c.Ad (c.exp ((s - t) • X)) (c.Ad (c.exp (t • X)) Y))
      rw [← actMul c, ← c.exp_add, sub_add_cancel]
    have he : f 1 = f 0 :=
      is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt)
        (fun t => (dz t).deriv) 1 0
    simpa only [f, one_smul, zero_smul, c.exp_zero, actOne c] using he
  let S : Set G := {b | P (c.Ad b y) = P y}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    change P (c.Ad b y) = P y at hb
    change ∀ᶠ u in 𝓝 b, P (c.Ad u y) = P y
    filter_upwards [(logTranslate c b).1] with u hu
    have e := onExp (c.exp.symm (u * b⁻¹)) (c.Ad b y)
    rw [c.exp.right_inv hu, ← actMul c, mul_assoc, inv_mul_cancel, mul_one] at e
    exact e.trans hb
  have hc : IsClosed S := by
    have hcont : Continuous (fun b : G => P (c.Ad b y)) :=
      P.continuous_of_finiteDimensional.comp (orbitContinuous c y)
    exact isClosed_eq hcont (show Continuous (fun _ : G => P y) from continuous_const)
  have h1 : (1 : G) ∈ S := by
    change P (c.Ad 1 y) = P y
    rw [actOne c]
  change g ∈ S
  by_contra hg
  have cover : (Set.univ : Set G) ⊆ S ∪ Sᶜ := by
    intro b _
    exact Classical.em (b ∈ S)
  have conn : IsPreconnected (Set.univ : Set G) := isPreconnected_univ
  obtain ⟨u, hu⟩ := conn S Sᶜ ho hc.isOpen_compl cover
    ⟨1, Set.mem_univ _, h1⟩ ⟨g, Set.mem_univ _, hg⟩
  simp at hu

private lemma boundedExponential {a B : ℝ} {x : E} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 ≤ t → ‖Real.exp (t * a) • x‖ ≤ B) : x = 0 := by
  by_contra hn
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  let t := |B| / ‖x‖ / a
  have ht : 0 ≤ t := div_nonneg (div_nonneg (abs_nonneg B) hp.le) ha.le
  have hta : t * a = |B| / ‖x‖ := div_mul_cancel₀ _ ha.ne'
  have hb := h t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hta] at hb
  have hlt : |B| / ‖x‖ < Real.exp (|B| / ‖x‖) := by
    linarith only [Real.add_one_le_exp (|B| / ‖x‖)]
  exact (not_lt_of_ge hb) ((le_abs_self B).trans_lt ((div_lt_iff₀ hp).mp hlt))

/- For a vector of weight r, the s-projection of the conjugated orbit is
exp(t(r-s)) times the original block. Compactness eliminates every s < r. -/
private lemma triangular [FiniteDimensional ℂ E] (A : E)
    (V : ℝ → Submodule ℂ E) (ht : (⨆ r : ℝ, V r) = ⊤)
    (hd : ∀ r : ℝ, Disjoint (V r) (⨆ (s : ℝ) (_ : s ≠ r), V s))
    (hf : Set.Finite {r : ℝ | V r ≠ ⊥})
    (flow : ∀ t r : ℝ, ∀ x ∈ V r,
      c.Ad (c.exp (t • A)) x = Real.exp (t * r) • x)
    (g : G) (S : Set G) (hs : IsCompact S)
    (hb : ∀ t : ℝ, 0 ≤ t → c.exp ((-t) • A) * g * c.exp (t • A) ∈ S) :
    ∀ r : ℝ, ∀ x ∈ V r, c.Ad g x ∈ V r ⊔ higher V r := by
  classical
  obtain ⟨P, pmem, off, reconstruct⟩ := weightProjections V ht hd hf
  have diag (s t : ℝ) (x : E) :
      P s (c.Ad (c.exp (t • A)) x) = Real.exp (t * s) • P s x := by
    rw [← castAct (Real.exp (t * s)) (P s x)]
    refine agreeOnWeights V ht ((P s).comp (c.Ad (c.exp (t • A))).toLinearMap)
      ((Real.exp (t * s) : ℂ) • P s) ?_ x
    intro r y hy
    change P s (c.Ad (c.exp (t • A)) y) = (Real.exp (t * s) : ℂ) • P s y
    rw [flow t r y hy, ← castAct (Real.exp (t * r)) y, map_smul]
    by_cases h : r = s
    · rw [h]
    · simp only [off s r h y hy, smul_zero]
  intro r x hx
  have kill (s : ℝ) (hsr : s < r) : P s (c.Ad g x) = 0 := by
    have block (t : ℝ) :
        P s (c.Ad (c.exp ((-t) • A) * g * c.exp (t • A)) x) =
          Real.exp (t * (r - s)) • P s (c.Ad g x) := by
      rw [mul_assoc, actMul c, actMul c, diag s (-t), flow t r x hx,
        ← castAct (Real.exp (t * r)) x, map_smul, map_smul,
        castAct (Real.exp (t * r)) (P s (c.Ad g x)), smul_smul, ← Real.exp_add]
      rw [show (-t) * s + t * r = t * (r - s) by ring]
    have hc : Continuous (fun b : G => ‖P s (c.Ad b x)‖) :=
      ((P s).continuous_of_finiteDimensional.comp (orbitContinuous c x)).norm
    obtain ⟨B, hB⟩ := (hs.image hc).bddAbove
    apply boundedExponential (B := B) (sub_pos.mpr hsr)
    intro t htn
    rw [← block t]
    exact hB (Set.mem_image_of_mem (fun b : G => ‖P s (c.Ad b x)‖) (hb t htn))
  rw [← reconstruct (c.Ad g x)]
  refine Submodule.sum_mem _ ?_
  intro s _
  rcases lt_trichotomy s r with h | h | h
  · rw [kill s h]
    exact Submodule.zero_mem _
  · subst s
    exact (le_sup_left : V r ≤ V r ⊔ higher V r) (pmem r _)
  · exact (le_sup_right : higher V r ≤ V r ⊔ higher V r)
      (intoHigher V h (pmem s _))

/- Differentiating the equivariance identity on the exponential flow gives
the weight-addition consequence of the Jacobi identity. -/
private lemma bracketWeight (A : E)
    (flow : ∀ t r : ℝ, ∀ x ∈ weight c A r,
      c.Ad (c.exp (t • A)) x = Real.exp (t * r) • x)
    {s r : ℝ} {x y : E} (hx : x ∈ weight c A s) (hy : y ∈ weight c A r) :
    c.ad x y ∈ weight c A (s + r) := by
  have hleft (a : ℝ) (v : E) : c.ad (a • x) v = a • c.ad x v :=
    map_smul ((orbitLinear c v).restrictScalars ℝ) a x
  have hright (a : ℝ) : c.ad x (a • y) = a • c.ad x y := by
    rw [← castAct a y, map_smul, castAct]
  have act (t : ℝ) : c.Ad (c.exp (t • A)) (c.ad x y) =
      Real.exp (t * (s + r)) • c.ad x y := by
    rw [← bracketEquivariant c, flow t s x hx, flow t r y hy,
      hleft, hright, mul_add, Real.exp_add, mul_smul]
  have du : HasDerivAt (fun t : ℝ => t * (s + r)) (s + r) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (s + r)
  have de : HasDerivAt (fun t : ℝ => Real.exp (t * (s + r))) (s + r) 0 := by
    simpa only [Function.comp_def, zero_mul, Real.exp_zero, one_mul, mul_one] using
      (Real.hasDerivAt_exp ((0 : ℝ) * (s + r))).comp (0 : ℝ) du
  have dv : HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • A)) (c.ad x y))
      ((s + r) • c.ad x y) 0 := by
    refine (de.smul_const (c.ad x y)).congr_of_eventuallyEq ?_
    filter_upwards with t
    exact act t
  rw [memWeight, castAct]
  exact (adjointD c A (c.ad x y)).unique dv

private lemma shiftHigher (A : E) (r : ℝ) {x : E}
    (hx : x ∈ weight c A r ⊔ higher (weight c A) r) :
    c.ad A x - (r : ℂ) • x ∈ higher (weight c A) r := by
  let H := higher (weight c A) r
  let D : E →ₗ[ℂ] E := c.ad A - (r : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)
  have h : weight c A r ⊔ H ≤ H.comap D := by
    apply sup_le
    · intro y hy
      change c.ad A y - (r : ℂ) • y ∈ H
      rw [(memWeight c A r y).mp hy, sub_self]
      exact H.zero_mem
    · change (⨆ (s : ℝ) (_ : r < s), weight c A s) ≤ H.comap D
      refine iSup_le fun s => iSup_le fun hs => ?_
      intro y hy
      change c.ad A y - (r : ℂ) • y ∈ H
      rw [(memWeight c A s y).mp hy]
      have hy' : y ∈ H := intoHigher (weight c A) hs hy
      exact H.sub_mem (H.smul_mem _ hy') (H.smul_mem _ hy')
  exact h hx

/- Write Ad(g)A - A = z + u in weights zero and strictly positive.
The bracket with a weight-r vector belongs to the strict upper filtration
by applying Ad(g) to (ad A - r) Ad(g⁻¹)w. Its weight-r part is [z,w]. -/
private lemma residueCentral (A : E) (g : G)
    (ht : (⨆ r : ℝ, weight c A r) = ⊤)
    (hd : ∀ r : ℝ, Disjoint (weight c A r)
      (⨆ (s : ℝ) (_ : s ≠ r), weight c A s))
    (flow : ∀ t r : ℝ, ∀ x ∈ weight c A r,
      c.Ad (c.exp (t • A)) x = Real.exp (t * r) • x)
    (fwd : ∀ r : ℝ, ∀ x ∈ weight c A r,
      c.Ad g x ∈ weight c A r ⊔ higher (weight c A) r)
    (back : ∀ r : ℝ, ∀ x ∈ weight c A r,
      c.Ad (g⁻¹) x ∈ weight c A r ⊔ higher (weight c A) r)
    (z u : E) (hz : z ∈ weight c A 0) (hu : u ∈ higher (weight c A) 0)
    (he : z + u = c.Ad g A - A) : ∀ w : E, c.ad z w = 0 := by
  let V := weight c A
  have ker : (⨆ r : ℝ, V r) ≤ LinearMap.ker (c.ad z) := by
    refine iSup_le ?_
    intro r w hw
    rw [LinearMap.mem_ker]
    have both : c.ad (z + u) w ∈ higher V r := by
      have hin := shiftHigher c A r (back r w hw)
      have hout := moveHigher V (c.Ad g).toLinearMap fwd r hin
      change c.Ad g (c.ad A (c.Ad (g⁻¹) w) - (r : ℂ) • c.Ad (g⁻¹) w) ∈
        higher V r at hout
      rw [map_sub, map_smul, ← bracketEquivariant c g A (c.Ad (g⁻¹) w),
        ← actMul c g (g⁻¹) w, mul_inv_cancel, actOne c] at hout
      rw [he, bracketSub c, (memWeight c A r w).mp hw]
      exact hout
    have upperU : c.ad u w ∈ higher V r := by
      have hle : higher V 0 ≤ (higher V r).comap (orbitLinear c w).toLinearMap := by
        unfold higher
        refine iSup_le fun s => iSup_le fun hs => ?_
        intro v hv
        change c.ad v w ∈ higher V r
        have hlt : r < s + r := by linarith only [hs]
        exact intoHigher V hlt (bracketWeight c A flow (s := s) (r := r) hv hw)
      exact hle hu
    rw [bracketAdd c] at both
    have upperZ : c.ad z w ∈ higher V r := by
      simpa using (higher V r).sub_mem both upperU
    have sameZ : c.ad z w ∈ V r := by
      simpa only [zero_add] using bracketWeight c A flow (s := 0) (r := r) hz hw
    have other : higher V r ≤ ⨆ (s : ℝ) (_ : s ≠ r), V s := by
      unfold higher
      refine iSup_le fun s => iSup_le fun hs => ?_
      exact le_iSup_of_le s (le_iSup_of_le (ne_of_gt hs) le_rfl)
    exact disjointZero (hd r) sameZ (other upperZ)
  intro w
  have hw : w ∈ ⨆ r : ℝ, weight c A r := by simp [ht]
  exact LinearMap.mem_ker.mp (ker hw)

private lemma positiveInKernel (A : E) (P : E →ₗ[ℂ] E)
    (hp : ∀ x y : E, P (c.ad x y) = 0) :
    higher (weight c A) 0 ≤ LinearMap.ker P := by
  unfold higher
  refine iSup_le fun r => iSup_le fun hr => ?_
  intro x hx
  rw [LinearMap.mem_ker]
  have h := hp A x
  rw [(memWeight c A r x).mp hx, map_smul, castAct] at h
  exact (smul_eq_zero.mp h).resolve_left (ne_of_gt hr)

/-- Relative compactness of the conjugation ray implies equality of the
positive-weight space with its adjoint image and fixes A modulo that space.
The two conclusions are precisely T n_A = n_A and TA - A ∈ n_A. -/
theorem invarianceAndRayClass [T2Space G] [ConnectedSpace G]
    [FiniteDimensional ℂ E] (red : AdjointCompletelyReducible c)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (A : E) (hA : A ∈ (fun X : E => Complex.I • X) '' c.realLie K)
    (g : G) (bounded : IsCompact (closure
      ((fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Set.Ici (0 : ℝ)))) :
    (positiveWeightSpace c A).map (c.Ad g).toLinearMap = positiveWeightSpace c A ∧
      c.Ad g A - A ∈ positiveWeightSpace c A := by
  let V := weight c A
  let S : Set G := closure
    ((fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Set.Ici (0 : ℝ))
  have memS (t : ℝ) (ht : 0 ≤ t) :
      c.exp ((-t) • A) * g * c.exp (t • A) ∈ S := by
    apply subset_closure
    exact ⟨t, ht, rfl⟩
  let Si : Set G := (fun b : G => b⁻¹) '' S
  have compactInv : IsCompact Si := bounded.image continuous_inv
  have memInv (t : ℝ) (ht : 0 ≤ t) :
      c.exp ((-t) • A) * g⁻¹ * c.exp (t • A) ∈ Si := by
    refine ⟨_, memS t ht, ?_⟩
    simp only [neg_smul, expNeg c, mul_inv_rev, inv_inv, mul_assoc]
  obtain ⟨full, sep, fin, flow⟩ := realWeightDecomposition c K hK A hA
  have fwd := triangular c A V full sep fin flow g S bounded memS
  have back := triangular c A V full sep fin flow (g⁻¹) Si compactInv memInv
  change (higher V 0).map (c.Ad g).toLinearMap = higher V 0 ∧
    c.Ad g A - A ∈ higher V 0
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact moveHigher V (c.Ad g).toLinearMap fwd 0 hx
    · intro y hy
      refine ⟨c.Ad (g⁻¹) y, moveHigher V (c.Ad (g⁻¹)).toLinearMap back 0 hy, ?_⟩
      change c.Ad g (c.Ad (g⁻¹) y) = y
      rw [← actMul c, mul_inv_cancel, actOne c]
  · have a0 : A ∈ V 0 := by
      apply (memWeight c A 0 A).mpr
      rw [Complex.ofReal_zero, zero_smul]
      exact bracketSelf c A
    have hm : c.Ad g A - A ∈ V 0 ⊔ higher V 0 :=
      (V 0 ⊔ higher V 0).sub_mem (fwd 0 A a0)
        ((le_sup_left : V 0 ≤ V 0 ⊔ higher V 0) a0)
    obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hm
    have central := residueCentral c A g full sep flow fwd back z u hz hu he
    obtain ⟨P, hp, hfix⟩ := centralProjection c red
    have pu : P u = 0 := LinearMap.mem_ker.mp (positiveInKernel c A P hp hu)
    have ez := congrArg P he
    rw [map_add, hfix z central, pu, add_zero, map_sub,
      projectionInvariant c P hp g A, sub_self] at ez
    rw [← he, ez, zero_add]
    exact hu

end NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass

end
