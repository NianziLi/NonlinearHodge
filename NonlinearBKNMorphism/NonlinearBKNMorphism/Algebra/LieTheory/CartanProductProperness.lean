import NonlinearBKNMorphism.Algebra.LieTheory.CartanExponentialImmersion
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow.ExpChart

/- Chart calculations adapted from the local lemmas of CartanAdjointWeightFlow.
Here continuity and differentiability are needed in operator norm, uniformly
in the tested tangent vector, not just on a single orbit. -/
variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  (c : ExpChart G E)
private theorem proper_log_one : c.exp.symm (1 : G) = 0 := by
  simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem

private theorem proper_one_mem : (1 : G) ∈ c.exp.target := by
  simpa only [c.exp_zero] using c.exp.map_source c.zero_mem

private theorem proper_exp_neg (x : E) : c.exp (-x) = (c.exp x)⁻¹ := by
  have h : c.exp x * c.exp (-x) = 1 := by
    simpa only [add_neg_cancel, zero_smul, neg_smul, one_smul, c.exp_zero]
      using (c.exp_add x 1 (-1)).symm
  apply mul_left_cancel (a := c.exp x)
  rw [h, mul_inv_cancel]

private theorem proper_conjugation_diff (g : G) :
    DifferentiableAt ℂ (c.conjugation g) (0 : E) := by
  let i := ContinuousLinearMap.inl ℂ E E
  have h : DifferentiableAt ℂ (chartProduct c.exp g) (i 0) :=
    (c.mul_chart g).self_of_nhds.1
  have d := h.comp (0 : E) i.differentiableAt
  change DifferentiableAt ℂ
    (fun y : E => c.exp.symm (g * c.exp y * g⁻¹ * c.exp 0)) 0 at d
  change DifferentiableAt ℂ
    (fun y : E => c.exp.symm (g * c.exp y * g⁻¹)) 0
  simpa only [c.exp_zero, mul_one] using d

private theorem proper_Ad_one (v : E) : c.Ad 1 v = v := by
  have h : HasFDerivAt (c.conjugation 1) (ContinuousLinearMap.id ℂ E) 0 := by
    refine (ContinuousLinearMap.id ℂ E).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
    simp only [conjugation, one_mul, inv_one, mul_one, c.exp.left_inv hx,
      ContinuousLinearMap.id_apply]
  exact congrArg (fun L : E →L[ℂ] E => L v) h.fderiv

private theorem proper_ad_smul (z : ℂ) (X v : E) :
    c.ad (z • X) v = z • c.ad X v :=
  congrArg (fun L : E →L[ℂ] E => L v)
    (map_smul (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0) z X)

private theorem proper_ad_neg (X v : E) : c.ad (-X) v = -(c.ad X v) :=
  congrArg (fun L : E →L[ℂ] E => L v)
    (map_neg (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0) X)

variable [IsTopologicalGroup G]

private theorem proper_Ad_mul (g h : G) (v : E) :
    c.Ad (g * h) v = c.Ad g (c.Ad h v) := by
  have h0 : c.conjugation h 0 = 0 := by
    simp [conjugation, c.exp_zero, c.proper_log_one]
  have dg : HasFDerivAt (c.conjugation g) (c.Ad g) (c.conjugation h 0) := by
    rw [h0]
    exact (c.proper_conjugation_diff g).hasFDerivAt
  have dh : HasFDerivAt (c.conjugation h) (c.Ad h) 0 :=
    (c.proper_conjugation_diff h).hasFDerivAt
  have hc : ContinuousAt (fun x : E => h * c.exp x * h⁻¹) 0 :=
    (continuousAt_const.mul (c.exp.continuousAt c.zero_mem)).mul continuousAt_const
  have hm : ∀ᶠ x in 𝓝 (0 : E), h * c.exp x * h⁻¹ ∈ c.exp.target :=
    hc.tendsto.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero, mul_one, mul_inv_cancel] using c.proper_one_mem))
  have dd : HasFDerivAt (c.conjugation (g * h)) ((c.Ad g).comp (c.Ad h)) 0 := by
    refine (dg.comp (0 : E) dh).congr_of_eventuallyEq ?_
    filter_upwards [hm] with x hx
    simp only [Function.comp_apply, conjugation, c.exp.right_inv hx]
    simp only [mul_inv_rev, mul_assoc]
  exact congrArg (fun L : E →L[ℂ] E => L v) dd.fderiv

/-- Differentiate the two multiplications in exp(x) exp(y) exp(-x).
This gives differentiability of the adjoint representation in the chart. -/
private theorem proper_diffAd :
    DifferentiableAt ℂ (fun x : E => c.Ad (c.exp x)) 0 := by
  let m : E × E → E := fun p => c.exp.symm (c.exp p.1 * c.exp p.2)
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  let k : E →L[ℂ] E × E :=
    (ContinuousLinearMap.id ℂ E).prod (-(ContinuousLinearMap.id ℂ E))
  have eqm : chartProduct c.exp (1 : G) = m := by
    funext p
    simp [chartProduct, m]
  have hm := c.mul_chart 1
  rw [eqm] at hm
  have near (p : E →L[ℂ] E × E) :
      ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ m (p x) := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using p.continuous.tendsto (0 : E)
    exact ht.eventually (hm.mono fun _ h => h.1)
  have dd (p q : E →L[ℂ] E × E) :
      DifferentiableAt ℂ (fun x : E => (fderiv ℂ m (p x)).comp q) 0 := by
    have h : DifferentiableAt ℂ (fderiv ℂ m) (p 0) := by
      rw [map_zero]
      exact hm.self_of_nhds.2
    have hq : DifferentiableAt ℂ (fun _ : E => q) 0 := by
      apply differentiableAt_const
    exact (h.comp (0 : E) p.differentiableAt).clm_comp hq
  refine ((dd k i).clm_comp (dd i j)).congr_of_eventuallyEq ?_
  filter_upwards [c.exp.open_source.mem_nhds c.zero_mem, near i, near k]
    with x hx hi hk
  have d₁ : HasFDerivAt (fun y : E => (x, y)) j 0 := by
    have h : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) 0 := by
      apply hasFDerivAt_const
    exact h.prodMk (ContinuousLinearMap.id ℂ E).hasFDerivAt
  let rightSlice : E → E × E := fun y => (y, -x)
  have d₂ : HasFDerivAt rightSlice i x := by
    have h : HasFDerivAt (fun _ : E => -x) (0 : E →L[ℂ] E) x := by
      apply hasFDerivAt_const
    exact (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk h
  have h₁ : HasFDerivAt (fun y : E => m (x, y))
      ((fderiv ℂ m (i x)).comp j) 0 :=
    hi.hasFDerivAt.comp (0 : E) d₁
  have h₂ : HasFDerivAt (fun y : E => m (y, -x))
      ((fderiv ℂ m (k x)).comp i) (m (x, 0)) := by
    have hz : m (x, 0) = x := by
      simp [m, c.exp_zero, c.exp.left_inv hx]
    rw [hz]
    have hs : HasFDerivAt m (fderiv ℂ m (k x)) (rightSlice x) :=
      hk.hasFDerivAt
    exact hs.comp x d₂
  have hc : ContinuousAt (fun y : E => c.exp x * c.exp y) 0 :=
    continuousAt_const.mul (c.exp.continuousAt c.zero_mem)
  have ht : ∀ᶠ y in 𝓝 (0 : E), c.exp x * c.exp y ∈ c.exp.target :=
    hc.tendsto.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero, mul_one] using c.exp.map_source hx))
  have he : c.conjugation (c.exp x) =ᶠ[𝓝 (0 : E)]
      (fun y : E => m (m (x, y), -x)) := by
    filter_upwards [ht] with y hy
    simp only [conjugation, m, c.exp.right_inv hy, c.proper_exp_neg]
  exact ((h₂.comp (0 : E) h₁).congr_of_eventuallyEq he).fderiv

theorem adjContinuous : Continuous c.Ad := by
  rw [continuous_iff_continuousAt]
  intro g
  have ht : Tendsto (fun h : G => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have h : Continuous (fun a : G => g⁻¹ * a) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using h.tendsto g
  have hl : Tendsto c.exp.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
    simpa only [c.proper_log_one] using (c.exp.symm.continuousAt c.proper_one_mem).tendsto
  have hv : Tendsto (fun x : E => c.Ad (c.exp x)) (𝓝 0) (𝓝 (c.Ad 1)) := by
    simpa only [c.exp_zero] using c.proper_diffAd.continuousAt.tendsto
  have hm : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ c.exp.target :=
    ht.eventually (c.exp.open_target.mem_nhds c.proper_one_mem)
  have cmp : Continuous (fun T : E →L[ℂ] E => (c.Ad g).comp T) :=
    continuous_const.clm_comp continuous_id
  have eq : (c.Ad g).comp (c.Ad 1) = c.Ad g := by
    ext v
    exact congrArg (c.Ad g) (c.proper_Ad_one v)
  have r := ((cmp.tendsto (c.Ad 1)).comp (hv.comp (hl.comp ht)))
  unfold ContinuousAt
  rw [← eq]
  refine r.congr' ?_
  filter_upwards [hm] with h hh
  ext v
  change c.Ad g (c.Ad (c.exp (c.exp.symm (g⁻¹ * h))) v) = c.Ad h v
  rw [c.exp.right_inv hh, ← c.proper_Ad_mul, ← mul_assoc, mul_inv_cancel, one_mul]

def infinitesimal : E →L[ℂ] (E →L[ℂ] E) := fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0

theorem adjDeriv (X : E)
    (add : ∀ s t : ℂ, c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X)) (z : ℂ) :
    HasDerivAt (fun u : ℂ => c.Ad (c.exp (u • X)))
      ((c.Ad (c.exp (z • X))).comp (c.infinitesimal X)) z := by
  let A : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight X
  have h : HasDerivAt A X 0 := by
    simpa [A] using A.hasFDerivAt.hasDerivAt
  have d : HasFDerivAt (fun x : E => c.Ad (c.exp x)) c.infinitesimal (A 0) := by
    rw [map_zero]
    exact c.proper_diffAd.hasFDerivAt
  have u : HasDerivAt (fun t : ℂ => c.Ad (c.exp (t • X))) (c.infinitesimal X) 0 :=
    d.comp_hasDerivAt 0 h
  let B := c.Ad (c.exp (z • X))
  have hd : HasDerivAt (fun t : ℂ => c.Ad (c.exp (t • X))) (c.infinitesimal X) (z-z) := by
    rw [sub_self]
    exact u
  have h₁ := hd.scomp (h := fun w => w-z) z ((hasDerivAt_id' z).sub_const z)
  have h₂ := (hasDerivAt_const z B).clm_comp h₁
  simp only [Function.comp_def, zero_smul, one_smul, ContinuousLinearMap.zero_comp, zero_add,
    add_zero, smul_eq_mul] at h₂
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards with t
  ext v
  change c.Ad (c.exp (t • X)) v = c.Ad (c.exp (z • X)) (c.Ad (c.exp ((t-z) • X)) v)
  rw [← c.proper_Ad_mul, ← add, add_sub_cancel]

end NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow.ExpChart

namespace ComplexFiberBundle.Algebra.LieGroups.CartanProperness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
    (c : ExpChart G E)

theorem alongLine (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    {X : E} {d : ℂ →+ Additive G} (hd : Generates E G X d) (z : ℂ) :
    c.exp (z • X) = evalLine d z := by
  obtain ⟨u,hu,eq⟩ := cartanLineScale hd z
  exact (graph _ _).mp ⟨u,hu,by rw [eq,one_mul]⟩

theorem expLineAdd (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (X : E) (s t : ℂ) :
    c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X) := by
  obtain ⟨d,hd,_⟩ := (graph X (c.exp X)).mpr rfl
  rw [alongLine c graph hd,alongLine c graph hd,alongLine c graph hd]
  exact congrArg Additive.toMul (map_add d s t)

open scoped Pointwise

/-- The analytic estimate used to control all directions modulo the
center. A unit horizontal strip has bottom and top boundaries in the
compact sets L·B⁻¹ and L·B. The interior bound used to apply the strip
maximum principle need not be uniform in X. Cauchy's inequality then
gives a uniform bound on the infinitesimal adjoint action. -/
theorem bound (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (L : Subgroup G) (hL : IsCompact (L : Set G))
    (B : Set G) (hB : IsCompact B) :
    ∃ C : ℝ, ∀ X ∈ c.realLie L, c.exp (Complex.I • X) ∈ B → ‖c.infinitesimal X‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hL.mul (hB.inv.union hB)).exists_bound_of_continuousOn
    c.adjContinuous.continuousOn
  refine ⟨C,?_⟩
  intro X hx hxB
  let f := fun z : ℂ => c.Ad (c.exp (z • X))
  have df : Differentiable ℂ f := fun z => (c.adjDeriv X (expLineAdd c graph X) z).differentiableAt
  have slope : deriv f 0 = c.infinitesimal X := by
    have e := (c.adjDeriv X (expLineAdd c graph X) 0).deriv
    rw [zero_smul,c.exp_zero] at e
    unfold f
    rw [e]
    ext v
    exact c.proper_Ad_one _
  let F := fun y : ℝ => c.exp (((y : ℂ) * Complex.I) • X)
  have split (z : ℂ) : c.exp (z • X) = c.exp ((z.re : ℂ) • X) * F z.im := by
    unfold F
    rw [← expLineAdd c graph,Complex.re_add_im]
  have realPart (z : ℂ) : c.exp ((z.re : ℂ) • X) ∈ L := by
    have h := hx z.re
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) z.re] at h
    exact h
  have neg : F (-1) = (c.exp (Complex.I • X))⁻¹ := by
    simp [F,c.proper_exp_neg]
  have pos : F 1 = c.exp (Complex.I • X) := by simp [F]
  have bottom (z : ℂ) (hz : z.im = -1) : ‖f z‖ ≤ C := by
    apply hC
    rw [split,hz,neg]
    exact Set.mul_mem_mul (realPart z) (Or.inl (Set.inv_mem_inv.mpr hxB))
  have top (z : ℂ) (hz : z.im = 1) : ‖f z‖ ≤ C := by
    apply hC
    rw [split,hz,pos]
    exact Set.mul_mem_mul (realPart z) (Or.inr hxB)
  have cf : Continuous F := hol.continuous.comp
    ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  obtain ⟨M,hM⟩ := (hL.mul ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image cf)).exists_bound_of_continuousOn
    c.adjContinuous.continuousOn
  have sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ C := by
    intro z hz
    have h : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans
      (by simpa only [Metric.mem_sphere,dist_zero_right] using (Metric.mem_sphere.mp hz).le)
    apply PhragmenLindelof.horizontal_strip df.diffContOnCl _ bottom top
      (abs_le.mp h).1 (abs_le.mp h).2
    refine ⟨0,by positivity,0,Asymptotics.isBigO_iff.mpr ⟨M,?_⟩⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    simp only [zero_mul,Real.exp_zero,norm_one,mul_one]
    apply hM
    rw [split]
    have hh : -1 < w.im ∧ w.im < 1 := hw
    exact Set.mul_mem_mul (realPart w) ⟨w.im,⟨hh.1.le,hh.2.le⟩,rfl⟩
  simpa only [slope,div_one] using
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one df.diffContOnCl sphere

/- Connected propagation and velocity formulas, localized from the
private calculations in CartanCosetSeparation and CartanExponentialImmersion. -/
private lemma propagate {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (P : A → Prop) {a : A} (ha : P a)
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  let S := {x : A | P x}
  have yes (x : A) (h : P x) : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hs x).mono fun _ hy => hy.mpr h)
  have no (x : A) (h : ¬ P x) : x ∈ interior (Sᶜ) :=
    mem_interior_iff_mem_nhds.mpr ((hs x).mono fun _ hy => fun k => h (hy.mp k))
  have cover : (univ : Set A) ⊆ interior S ∪ interior (Sᶜ) := by
    intro x _
    by_cases h : P x
    · exact Or.inl (yes x h)
    · exact Or.inr (no x h)
  intro x
  by_contra hx
  have hc : IsPreconnected (univ : Set A) := isPreconnected_univ
  obtain ⟨y, _, hy, hy'⟩ := hc _ _ isOpen_interior isOpen_interior cover
    ⟨a, mem_univ _, yes a ha⟩ ⟨x, mem_univ _, no x hx⟩
  exact (interior_subset hy') (interior_subset hy)

private lemma allGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G]
    (P : G → Prop) (h : ∀ᶠ x in 𝓝 (1 : G), P x)
    (hm : ∀ x y, P x → P y → P (x * y)) : ∀ x, P x := by
  refine propagate P h.self_of_nhds ?_
  intro x
  have h₁ : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have ht : ContinuousAt (fun y : G => x⁻¹ * y) x :=
      continuousAt_const.mul continuousAt_id
    simpa [ContinuousAt] using ht
  have h₂ : Tendsto (fun y : G => y⁻¹ * x) (𝓝 x) (𝓝 1) := by
    have ht : ContinuousAt (fun y : G => y⁻¹ * x) x :=
      continuousAt_id.inv.mul continuousAt_const
    simpa [ContinuousAt] using ht
  filter_upwards [h₁.eventually h, h₂.eventually h] with y hy hy'
  constructor
  · intro k
    simpa only [mul_inv_cancel_left] using hm y (y⁻¹ * x) k hy'
  · intro k
    simpa only [mul_inv_cancel_left] using hm x (x⁻¹ * y) k hy

private lemma mulMaps {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (hm : HolMul E G) {a b : M → G}
    (ha : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) a)
    (hb : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) b) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) (fun z => a z * b z) := by
  have hp : MDifferentiable 𝓘(ℂ,V) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun z => (a z, b z)) := fun z => (ha z).prodMk (hb z)
  unfold HolMul at hm
  exact hm.comp hp

private lemma chain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {f : ℂ → M} {g : M → N} (x : ℂ)
    (hf : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g (f x)) :
    chartD ℂ F (g ∘ f) x 1 = chartD E F g (f x) (chartD ℂ E f x 1) := by
  unfold chartD
  rw [mfderiv_comp x hg hf]
  rfl


private lemma cartanZeroGenerates :
    Generates E G 0 (0 : ℂ →+ Additive G) := by
  constructor
  · change MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (fun _ : ℂ => (1 : G))
    apply mdifferentiable_const
  · change chartD ℂ E (fun _ : ℂ => (1 : G)) 0 1 = 0
    rw [chartD, mfderiv_const] <;> rfl

private lemma cartanLineZero (c : ℂ →+ Additive G) :
    evalLine c 0 = 1 := by
  change c 0 = 0
  exact map_zero c

/-- The differential of multiplication at the identity adds velocities.
Both coordinate restrictions of multiplication are the identity. -/
private lemma cartanLineMulVelocity (hG : IsComplexReductive E G)
    {U V : E} {c d : ℂ →+ Additive G}
    (hc : Generates E G U c) (hd : Generates E G V d) :
    chartD ℂ E (fun z => evalLine c z * evalLine d z) 0 1 = U + V := by
  let m : G × G → G := fun p => p.1 * p.2
  have dm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m := hG.1
  let D : (E × E) →L[ℂ] E :=
    mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m (1,1)
  have vel {X Y : E} {a b : ℂ →+ Additive G}
      (ha : Generates E G X a) (hb : Generates E G Y b) :
      chartD ℂ E (fun z => evalLine a z * evalLine b z) 0 1 = D (X,Y) := by
    change chartD ℂ E (m ∘ (fun z => (evalLine a z,evalLine b z))) 0 1 = _
    unfold chartD
    rw [mfderiv_comp (0 : ℂ) (dm (evalLine a 0,evalLine b 0))
      ((ha.1 0).prodMk (hb.1 0)), mfderiv_prodMk (ha.1 0) (hb.1 0)]
    change mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m
      (evalLine a 0,evalLine b 0)
      (chartD ℂ E (evalLine a) 0 1,chartD ℂ E (evalLine b) 0 1) = _
    rw [cartanLineZero,cartanLineZero,ha.2,hb.2] <;> rfl
  have hz : Generates E G 0 (0 : ℂ →+ Additive G) := cartanZeroGenerates
  have h₁ := vel hc hz
  have h₂ := vel hz hd
  have e₁ : (fun z => evalLine c z * evalLine (0 : ℂ →+ Additive G) z) =
      evalLine c := by
    funext z
    exact mul_one (evalLine c z)
  have e₂ : (fun z => evalLine (0 : ℂ →+ Additive G) z * evalLine d z) =
      evalLine d := by
    funext z
    exact one_mul (evalLine d z)
  rw [e₁,hc.2] at h₁
  rw [e₂,hd.2] at h₂
  have hp : (U,V) = (U,(0 : E)) + ((0 : E),V) :=
    Prod.ext (add_zero U).symm (zero_add V).symm
  rw [vel hc hd,hp,map_add,← h₁,← h₂]

private lemma centralOfLine {Z : E} {c : ℂ →+ Additive G}
    (hm : HolMul E G) (hc : Generates E G Z c)
    (h : ∀ g z, Commute g (evalLine c z)) : Z ∈ centralLie E G := by
  intro g
  let r : G → G := fun x => x * g
  let l : G → G := fun x => g * x
  have hr : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) r :=
    mulMaps hm mdifferentiable_id mdifferentiable_const
  have hl : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) l :=
    mulMaps hm mdifferentiable_const mdifferentiable_id
  have he : r ∘ evalLine c = l ∘ evalLine c :=
    funext fun z => (h g z).eq.symm
  calc
    chartD E E r 1 Z = chartD ℂ E (r ∘ evalLine c) 0 1 := by
      rw [chain 0 (hc.1 0) (hr _), cartanLineZero, hc.2]
    _ = chartD ℂ E (l ∘ evalLine c) 0 1 := by rw [he]
    _ = chartD E E l 1 Z := by
      rw [chain 0 (hc.1 0) (hl _), cartanLineZero, hc.2]

variable (hG : IsComplexReductive E G)
    (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (tangent : ∀ X, chartD E E c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)

include hG graph tangent hol in
theorem central_of_adj (g : G) (h : c.Ad g = c.Ad 1) :
    ∀ a : G, Commute a g := by
  let F := fun a : G => g * a * g⁻¹
  have dF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F :=
    mulMaps hG.1 (mulMaps hG.1 mdifferentiable_const mdifferentiable_id) mdifferentiable_const
  have dc : DifferentiableAt ℂ (c.conjugation g) 0 := c.proper_conjugation_diff _
  have cm : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (c.conjugation g) 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr dc
  have cz : c.conjugation g 0 = 0 := by simp [ExpChart.conjugation,c.exp_zero,c.proper_log_one]
  have germ : F ∘ c.exp =ᶠ[𝓝 (0 : E)] (c.exp ∘ c.conjugation g) := by
    have ct : ContinuousAt (F ∘ c.exp) (0 : E) := dF.continuous.continuousAt.comp
      (c.exp.continuousAt c.zero_mem)
    have t : F (c.exp 0) ∈ c.exp.target := by simp [F,c.exp_zero,c.proper_one_mem]
    filter_upwards [ct.eventually (c.exp.open_target.mem_nhds t)] with x hx
    exact (c.exp.right_inv hx).symm
  have d (X : E) : chartD E E F 1 X = X := by
    have eq : chartD E E (F ∘ c.exp) 0 X =
        chartD E E (c.exp ∘ c.conjugation g) 0 X := by
      unfold chartD
      rw [germ.mfderiv_eq]
      rfl
    have e₁ : chartD E E (F ∘ c.exp) 0 X =
        chartD E E F (c.exp 0) (chartD E E c.exp 0 X) := by
      unfold chartD
      rw [mfderiv_comp (0 : E) (dF _) (hol 0)]
      rfl
    have e₂ : chartD E E (c.exp ∘ c.conjugation g) 0 X =
        chartD E E c.exp (c.conjugation g 0) (c.Ad g X) := by
      unfold chartD
      rw [mfderiv_comp (0 : E) (hol _) cm, mfderiv_eq_fderiv]
      rfl
    rw [e₁,e₂,c.exp_zero,cz,tangent,tangent,h,c.proper_Ad_one] at eq
    exact eq
  have expFixed (X : E) : F (c.exp X) = c.exp X := by
    obtain ⟨u,hu,hu₁⟩ := (graph X (c.exp X)).mpr rfl
    let v : ℂ →+ Additive G :=
      { toFun := fun z => Additive.ofMul (F (evalLine u z))
        map_zero' := by
          change g * evalLine u 0 * g⁻¹ = (1 : G)
          rw [cartanLineZero,mul_one,mul_inv_cancel]
        map_add' := by
          intro s t
          change g * evalLine u (s+t) * g⁻¹ =
            (g * evalLine u s * g⁻¹) * (g * evalLine u t * g⁻¹)
          have eq : evalLine u (s+t) = evalLine u s * evalLine u t :=
            congrArg Additive.toMul (map_add u s t)
          rw [eq]; group }
    have hv : Generates E G X v := by
      refine ⟨dF.comp hu.1,?_⟩
      change chartD ℂ E (F ∘ evalLine u) 0 1 = X
      rw [chain 0 (hu.1 0) (dF _),cartanLineZero,hu.2,d]
    apply Eq.symm
    exact (graph _ _).mp ⟨v,hv,congrArg F hu₁⟩
  apply allGroup (fun a => Commute a g)
  · filter_upwards [c.exp.open_target.mem_nhds c.proper_one_mem] with a ha
    have eq := expFixed (c.exp.symm a)
    rw [c.exp.right_inv ha] at eq
    exact (show Commute g a from mul_inv_eq_iff_eq_mul.mp eq).symm
  · intro a b ha hb
    exact ha.mul_left hb

include hG graph tangent hol in
theorem central_ker {Z : E} (h : c.infinitesimal Z = 0) :
    Z ∈ centralLie E G ∧ ∀ z : ℂ, ∀ a : G, Commute a (c.exp (z • Z)) := by
  have hh (z : ℂ) : ∀ a : G, Commute a (c.exp (z • Z)) := by
    let f := fun t : ℂ => c.Ad (c.exp (t • Z))
    have der := c.adjDeriv Z (expLineAdd c graph Z)
    have df : Differentiable ℂ f := fun t => (der t).differentiableAt
    have dz (t : ℂ) : deriv f t = 0 := by
      exact (der t).deriv.trans (by rw [h,ContinuousLinearMap.comp_zero])
    apply central_of_adj c hG graph tangent hol
    simpa only [f,zero_smul,c.exp_zero] using is_const_of_deriv_eq_zero df dz z 0
  refine ⟨?_,hh⟩
  obtain ⟨u,hu,_⟩ := (graph Z (c.exp Z)).mpr rfl
  apply centralOfLine hG.1 hu
  intro a z
  rw [← alongLine c graph hu]
  exact hh z a

include hG graph tangent hol in
theorem separate {Z : E} (h : c.infinitesimal Z = 0) (Y : E) :
    c.exp (Complex.I • (Z + Y)) = c.exp (Complex.I • Z) * c.exp (Complex.I • Y) := by
  obtain ⟨u,hu,hu₁⟩ := (graph _ (c.exp (Complex.I • Z))).mpr rfl
  obtain ⟨v,hv,hv₁⟩ := (graph _ (c.exp (Complex.I • Y))).mpr rfl
  have cen (z : ℂ) (a : G) : Commute a (evalLine u z) := by
    rw [← alongLine c graph hu,smul_smul]
    exact (central_ker c hG graph tangent hol h).2 _ a
  let w : ℂ →+ Additive G :=
    { toFun := fun z => Additive.ofMul (evalLine u z * evalLine v z)
      map_zero' := by
        change evalLine u 0 * evalLine v 0 = 1
        rw [cartanLineZero,cartanLineZero,one_mul]
      map_add' := by
        intro s t
        change evalLine u (s+t) * evalLine v (s+t) =
          evalLine u s * evalLine v s * (evalLine u t * evalLine v t)
        have eq (l : ℂ →+ Additive G) : evalLine l (s+t) = evalLine l s * evalLine l t :=
          congrArg Additive.toMul (map_add l s t)
        rw [eq,eq,mul_assoc,mul_assoc,← mul_assoc (evalLine v s), (cen t (evalLine v s)).eq,mul_assoc] }
  have hw : Generates E G (Complex.I • (Z + Y)) w := by
    refine ⟨mulMaps hG.1 hu.1 hv.1,?_⟩
    rw [smul_add]
    exact cartanLineMulVelocity hG hu hv
  exact (graph _ _).mp ⟨w,hw,congrArg₂ (· * ·) hu₁ hv₁⟩

/-- Properness of the imaginary exponential on all of Lie(L), not
only the center. The horizontal strip bound controls a linear section
of ad, and the residual central direction is controlled by torus
coordinates. No global Cartan factorization is used. -/
theorem properImaginaryExponential
    (hG : IsComplexReductive E G) (L : Subgroup G) (hL : IsMaximalCompact L)
    (B : Set G) (hB : IsCompact B) :
    IsCompact {X : E | X ∈ subgroupLie E G L ∧
      ∃ y : G, ExpGraph E G (Complex.I • X) y ∧ y ∈ B} := by
  obtain ⟨c,graph,tangent,hol⟩ := cartanExpChart hG
  obtain ⟨C,hC⟩ := bound c graph hol L hL.1 B hB
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let D := compactLie c L hL.1
  have hD : (D : Set E) = subgroupLie E G L := cartanCompactLieCoe hG c graph L hL.1
  let A : D →ₗ[ℝ] (E →L[ℂ] E) :=
    (c.infinitesimal.restrictScalars ℝ).toLinearMap.comp D.subtype
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  letI : ProperSpace (LinearMap.range A) := FiniteDimensional.proper ℝ _
  let P := fun u : LinearMap.range A => (S u : E)
  let H := P '' Metric.closedBall 0 C
  have hH : IsCompact H := (isCompact_closedBall (0 : LinearMap.range A) C).image
    (continuous_subtype_val.comp S.continuous_of_finiteDimensional)
  let F := fun Y : E => c.exp (Complex.I • Y)
  have cf : Continuous F := hol.continuous.comp (continuous_const.smul continuous_id)
  have hQ := compactCentralSet hG L hL (B * (F '' H)⁻¹) (hB.mul (hH.image cf).inv)
  have eq : {X : E | X ∈ subgroupLie E G L ∧
      ∃ y : G, ExpGraph E G (Complex.I • X) y ∧ y ∈ B} = (D : Set E) ∩ F ⁻¹' B := by
    ext X
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,graph,hD]
    exact and_congr_right fun _ => ⟨fun ⟨_,e,h⟩ => by unfold F; rw [e]; exact h, fun h => ⟨_,rfl,h⟩⟩
  rw [eq]
  refine (hQ.add hH).of_isClosed_subset
    (D.isClosed_of_finiteDimensional.inter (hB.isClosed.preimage cf)) ?_
  rintro X ⟨hx,hb⟩
  let x : D := ⟨X,hx⟩
  let u := A.rangeRestrict x
  let Y := P u
  let Z := X - Y
  have hy : Y ∈ H := by
    refine ⟨u,Metric.mem_closedBall.mpr ?_,rfl⟩
    rw [dist_zero_right]
    exact hC X hx hb
  have hz : Z ∈ subgroupLie E G L := by
    rw [← hD]
    exact D.sub_mem hx (S u).property
  have ker : c.infinitesimal Z = 0 := by
    have right : A.rangeRestrict (S u) = u := LinearMap.congr_fun hS u
    have e : c.infinitesimal Y = c.infinitesimal X := congrArg Subtype.val right
    unfold Z
    rw [map_sub,e,sub_self]
  have add : Z + Y = X := sub_add_cancel _ _
  have dec : F X = F Z * F Y := by
    have e := separate c hG graph tangent hol ker Y
    rw [add] at e
    exact e
  have hF : F Z ∈ B * (F '' H)⁻¹ := by
    have e : F Z = F X * (F Y)⁻¹ := by rw [dec,mul_inv_cancel_right]
    rw [e]
    exact Set.mul_mem_mul hb (Set.inv_mem_inv.mpr ⟨Y,hy,rfl⟩)
  exact ⟨Z,⟨⟨hz,(central_ker c hG graph tangent hol ker).1⟩,
    F Z,(graph _ _).mpr rfl,hF⟩,Y,hy,add⟩

/-- The Cartan product is proper and has closed image. -/
theorem properCartanProduct (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    IsProperMap (cartanProductMap (E := E) L) := by
  obtain ⟨e,graph,_,hol⟩ := cartanExpChart hG
  have im (X : ↥(subgroupLie E G L)) : cartanImaginaryExp L X =
      e.exp (Complex.I • (X : E)) := ((graph _ _).mp (cartanImaginaryExpGraph L X)).symm
  have ci : Continuous (cartanImaginaryExp (E := E) L) := by
    rw [funext im]
    exact hol.continuous.comp (continuous_const.smul continuous_subtype_val)
  have cf : Continuous (cartanProductMap (E := E) L) :=
    (ci.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cf,?_⟩
  intro B hB
  let C := {X : E | X ∈ subgroupLie E G L ∧
    ∃ y : G, ExpGraph E G (Complex.I • X) y ∧ y ∈ B * (L : Set G)⁻¹}
  have hC : IsCompact C := properImaginaryExponential hG L hL _ (hB.mul hL.1.inv)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.1
  let f : ↥C × L → ↥(subgroupLie E G L) × L :=
    fun p => (⟨p.1.val,p.1.property.1⟩,p.2)
  have hf : Continuous f := ((continuous_subtype_val.comp continuous_fst).subtype_mk
    (fun p : ↥C × L => p.1.property.1)).prodMk continuous_snd
  refine (isCompact_range hf).of_isClosed_subset (hB.isClosed.preimage cf) ?_
  rintro ⟨X,a⟩ hx
  have hy : cartanImaginaryExp L X ∈ B * (L : Set G)⁻¹ := by
    have h : cartanImaginaryExp L X * (a : G) ∈ B := hx
    have h' := Set.mul_mem_mul h (Set.inv_mem_inv.mpr (show (a : G) ∈ (L : Set G) from a.property))
    rwa [mul_inv_cancel_right] at h'
  exact ⟨(⟨X.val,X.property,_,cartanImaginaryExpGraph L X,hy⟩,a),rfl⟩

theorem cartanProperness (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    (∀ B : Set G, IsCompact B → IsCompact {X : E | X ∈ subgroupLie E G L ∧
       ∃ y : G, ExpGraph E G (Complex.I • X) y ∧ y ∈ B}) ∧
    IsProperMap (cartanProductMap (E := E) L) ∧
    IsClosed (Set.range (cartanProductMap (E := E) L)) :=
  ⟨properImaginaryExponential hG L hL,properCartanProduct hG L hL,
    (properCartanProduct hG L hL).isClosed_range⟩

end ComplexFiberBundle.Algebra.LieGroups.CartanProperness
end
