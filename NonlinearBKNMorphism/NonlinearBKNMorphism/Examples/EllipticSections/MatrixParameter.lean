import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# Entire one-parameter subgroups of complex algebraic matrix groups

Normalize local logarithms of points tending to the identity. Positive
real multiples of a limiting unit vector arise as limits of integral powers.
The polynomial equations of the group then hold along the entire
complex one-parameter subgroup by the identity principle.
-/

noncomputable section
open scoped Topology
open Filter Set
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NormedSpace

private abbrev Op (n : ℕ) := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)
variable {n : ℕ}

private def matrix (g : LinearUnits n) : Op n := LinearMap.toContinuousLinearMap g.val

private theorem matrix_inj : Function.Injective (matrix (n := n)) := by
  intro g h he
  exact Units.ext (LinearMap.toContinuousLinearMap.injective he)

private def readOp (n : ℕ) : (Slot n → ℂ) →ₗ[ℂ] Op n where
  toFun v := ((LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin n)).symm
    (Matrix.of fun i j => v (true,i,j))).toContinuousLinearMap
  map_add' v w := by
    rw [← map_add,← map_add]
    rfl
  map_smul' c v := by
    simp only [RingHom.id_apply,← map_smul]
    rfl

private theorem read_matrix (g : LinearUnits n) :
    readOp n (entries g) = matrix g := by
  have he : (Matrix.of fun i j => entries g (true,i,j)) =
      LinearMap.toMatrixAlgEquiv' g.val := by
    ext i j
    simp [entries,LinearMap.toMatrixAlgEquiv',LinearMap.toMatrix'_apply]
    have hv : (fun k => if k = j then (1 : ℂ) else 0) = Pi.single j 1 := by
      ext k; simp [Pi.single_apply]
    rw [hv]
  simp [readOp,he,matrix]

private theorem matrix_connected (G : ReductiveGroup) (hc : IsConnected (range G.coord)) :
    IsConnected (matrix '' (G.subgroup : Set (LinearUnits G.n))) := by
  have he : matrix '' (G.subgroup : Set (LinearUnits G.n)) =
      readOp G.n '' range G.coord := by
    ext z
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,⟨⟨g,hg⟩,rfl⟩,read_matrix g⟩
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g.1,g.2,(read_matrix g.1).symm⟩
  rw [he]
  exact hc.image _ (readOp G.n).continuous_of_finiteDimensional.continuousOn

local instance opRat : NormedAlgebra ℚ (Op n) := .restrictScalars ℚ ℂ _

private def expUnit (a : Op n) : LinearUnits n where
  val := (exp a).toLinearMap
  inv := (exp (-a)).toLinearMap
  val_inv := congrArg (fun A : Op n => A.toLinearMap) (a₂ := (1 : Op n))
    ((exp_add_of_commute (Commute.neg_right (Commute.refl a))).symm.trans (by simp))
  inv_val := congrArg (fun A : Op n => A.toLinearMap) (a₂ := (1 : Op n))
    ((exp_add_of_commute (Commute.neg_left (Commute.refl a))).symm.trans (by simp))

private theorem matrix_expUnit (a : Op n) : matrix (expUnit a) = exp a := rfl

private theorem expUnit_nsmul (a : Op n) (m : ℕ) :
    expUnit (m • a) = (expUnit a) ^ m := by
  apply matrix_inj
  rw [matrix_expUnit,exp_nsmul]
  induction m with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,ih]
    rfl

private theorem expUnit_hol (a : Op n) (i : Slot n) :
    Differentiable ℂ (fun z : ℂ => entries (expUnit (z • a)) i) := by
  let v : Fin n → ℂ := fun j => if j = i.2.2 then 1 else 0
  let φ := (ContinuousLinearMap.proj i.2.1).comp
    (ContinuousLinearMap.apply ℂ (Fin n → ℂ) v : Op n →L[ℂ] Fin n → ℂ)
  by_cases hi : i.1 = true
  · simp only [entries,ite_eq_left hi]
    exact φ.differentiable.comp (differentiable_exp_smul_const ℂ a)
  · simp only [entries,ite_eq_right hi]
    have he : Differentiable ℂ (fun z : ℂ => φ (exp (-(z • a)))) := by
      simpa only [Function.comp_def,neg_smul] using
        φ.differentiable.comp ((differentiable_exp_smul_const ℂ a).comp differentiable_neg)
    exact he

private theorem small_in (T : Set (LinearUnits n))
    (hacc : ∀ U : Set (Op n), IsOpen U → 1 ∈ U → ∃ a ∈ T, matrix a ∈ U ∧ matrix a ≠ 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : Op n, a ≠ 0 ∧ ‖a‖ < r ∧ expUnit a ∈ T := by
  let e := ContinuousLinearEquiv.refl ℂ (Op n)
  have h : HasStrictFDerivAt exp (e : Op n →L[ℂ] Op n) 0 :=
    hasStrictFDerivAt_exp_zero
  let f := h.localInverse exp e 0
  have h₀ : f 1 = 0 := by simpa using h.localInverse_apply_image
  have hf : ContinuousAt f 1 := by simpa using h.to_localInverse.continuousAt
  have hi : ∀ᶠ x in 𝓝 (1 : Op n), exp (f x) = x := by
    simpa using h.eventually_right_inverse
  have hball : ∀ᶠ x in 𝓝 (1 : Op n), ‖f x‖ < r := by
    exact hf.norm.eventually (gt_mem_nhds (by change ‖f 1‖ < r; rw [h₀,norm_zero]; exact hr))
  obtain ⟨U,hU,hopen,h1⟩ := mem_nhds_iff.mp (hi.and hball)
  obtain ⟨a,ha,haU,haV⟩ := hacc U hopen h1
  obtain ⟨hfa,hsmall⟩ := hU haU
  refine ⟨f (matrix a),?_,hsmall,?_⟩
  · intro hzero
    rw [hzero,exp_zero] at hfa
    exact haV hfa.symm
  · rwa [matrix_inj (show matrix (expUnit (f (matrix a))) = matrix a from hfa)]

private theorem small (G : ReductiveGroup) (hc : IsConnected (range G.coord))
    (hne : ∃ g : G.Points, g ≠ 1) {r : ℝ} (hr : 0 < r) :
    ∃ a : Op G.n, a ≠ 0 ∧ ‖a‖ < r ∧ expUnit a ∈ G.subgroup := by
  classical
  apply small_in (G.subgroup : Set (LinearUnits G.n)) _ hr
  intro U hopen h1
  obtain ⟨g,hg⟩ := hne
  have hg' : matrix g.val ≠ 1 := fun h => hg (Subtype.ext (matrix_inj (h : matrix g.val = matrix 1)))
  let V := ({1} : Set (Op G.n))ᶜ
  have hcov : matrix '' (G.subgroup : Set (LinearUnits G.n)) ⊆ U ∪ V :=
    fun x _ => if h : x = 1 then Or.inl (h.symm ▸ h1) else Or.inr h
  obtain ⟨_,⟨a,ha,rfl⟩,haU,haV⟩ := (matrix_connected G hc).2 U V hopen
    isClosed_singleton.isOpen_compl hcov
    ⟨_,⟨1,G.subgroup.one_mem,rfl⟩,h1⟩ ⟨_,⟨g.val,g.property,rfl⟩,hg'⟩
  exact ⟨a,ha,haU,haV⟩

private theorem limiting_direction (T : Set (LinearUnits n))
    (hp : ∀ g ∈ T, ∀ m : ℕ, g ^ m ∈ T)
    (hs : ∀ {r : ℝ}, 0 < r → ∃ a : Op n, a ≠ 0 ∧ ‖a‖ < r ∧ expUnit a ∈ T) :
    ∃ a : Op n, ‖a‖ = 1 ∧ ∀ s : ℝ, 0 < s →
      s • a ∈ closure {x : Op n | expUnit x ∈ T} := by
  have hsm (i : ℕ) : ∃ x : Op n, x ≠ 0 ∧ ‖x‖ < 1 / ((i : ℝ) + 1) ∧
      expUnit x ∈ T := hs (by positivity)
  choose x hx hsmall hG using hsm
  let y := fun i => ‖x i‖⁻¹ • x i
  have hy (i : ℕ) : y i ∈ Metric.sphere (0 : Op n) 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx i))]
  obtain ⟨a,ha,φ,hφ,hlim⟩ := (isCompact_sphere (0 : Op n) 1).tendsto_subseq hy
  have hn := squeeze_zero (fun i => norm_nonneg (x i)) (fun i => (hsmall i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a,by simpa using ha,fun s hs => ?_⟩
  let m (i : ℕ) := ⌊s / ‖x i‖⌋₊
  have hs' : Tendsto (fun i => (m i : ℝ) * ‖x i‖) atTop (𝓝 s) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hn
    have hpos := norm_pos_iff.mpr (hx i)
    have h₁ : (m i : ℝ) * ‖x i‖ ≤ s := (le_div_iff₀ hpos).mp
      (Nat.floor_le (by positivity))
    have h₂ : s < ((m i : ℝ) + 1) * ‖x i‖ := (div_lt_iff₀ hpos).mp
      (Nat.lt_floor_add_one _)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith
  have hst := (hs'.comp hφ.tendsto_atTop).smul hlim
  apply mem_closure_of_tendsto hst
  filter_upwards with i
  change expUnit (((m (φ i) : ℝ) * ‖x (φ i)‖) • (‖x (φ i)‖⁻¹ • x (φ i))) ∈ T
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hx _)),mul_one,
    Nat.cast_smul_eq_nsmul ℝ (m (φ i)) (x (φ i)), expUnit_nsmul]
  exact hp _ (hG _) _

private theorem expUnit_continuous (n : ℕ) :
    Continuous (fun a : Op n => entries (expUnit a)) := by
  apply continuous_pi
  intro i
  let v : Fin n → ℂ := fun j => if j = i.2.2 then 1 else 0
  let φ := (ContinuousLinearMap.proj i.2.1).comp
    (ContinuousLinearMap.apply ℂ (Fin n → ℂ) v : Op n →L[ℂ] Fin n → ℂ)
  by_cases hi : i.1 = true
  · simp only [entries,ite_eq_left hi]
    exact φ.continuous.comp exp_continuous
  · simp only [entries,ite_eq_right hi]
    exact φ.continuous.comp (exp_continuous.comp continuous_neg)

private theorem expUnit_mem (G : ReductiveGroup) (a : Op G.n)
    (ha : ∀ s : ℝ, 0 < s → s • a ∈ closure {x : Op G.n | expUnit x ∈ G.subgroup})
    (z : ℂ) : expUnit (z • a) ∈ G.subgroup := by
  change expUnit (z • a) ∈ (G.subgroup : Set (LinearUnits G.n))
  rw [← G.closed]
  intro P hP
  let f (w : ℂ) := MvPolynomial.eval (entries (expUnit (w • a))) P
  have han : AnalyticOnNhd ℂ f univ := by
    intro w _
    have h := AnalyticAt.aeval_mvPolynomial
      (f := fun u : ℂ => entries (expUnit (u • a))) (fun i => (expUnit_hol a i).analyticAt w) P
    simpa only [MvPolynomial.aeval_eq_eval] using h
  have hreal (s : ℝ) (hs : 0 < s) : f s = 0 := by
    let V := {x : Op G.n | MvPolynomial.eval (entries (expUnit x)) P = 0}
    have hv : IsClosed V := isClosed_eq ((MvPolynomial.continuous_eval P).comp
      (expUnit_continuous G.n)) continuous_const
    have he : (s : ℂ) • a = s • a := by
      ext u i
      simp [Complex.real_smul]
    unfold f
    rw [he]
    have hsub : {x : Op G.n | expUnit x ∈ G.subgroup} ⊆ V := fun x hx => hP _ hx
    exact closure_minimal hsub hv (ha s hs)
  have ht : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hf : ∃ᶠ w in 𝓝[≠] (0:ℂ), f w = 0 :=
    ht.frequently (eventually_mem_nhdsWithin.mono (fun s hs => hreal s hs)).frequently
  exact han.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (0:ℂ))
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ _) hf (mem_univ z)

private theorem expUnit_add (a : Op n) (z w : ℂ) :
    expUnit ((z+w) • a) = expUnit (z • a) * expUnit (w • a) := by
  apply matrix_inj
  have hcom : Commute (z • a) (w • a) := by
    change z • a * (w • a) = w • a * (z • a)
    ext v
    simp
    ring
  rw [add_smul z w a,matrix_expUnit,exp_add_of_commute hcom]
  rfl


private theorem parameter (G : ReductiveGroup) (a : Op G.n) (ha : ‖a‖ = 1)
    (hg : ∀ s : ℝ, 0 < s → s • a ∈ closure {x : Op G.n | expUnit x ∈ G.subgroup}) :
    ∃ f : ℂ → G.Points, f 0 = 1 ∧ (∀ z w, f (z+w) = f z * f w) ∧
      Differentiable ℂ (G.coord ∘ f) ∧ (∃ z, f z ≠ 1) ∧
      ∀ s : ℝ, (f s).val = expUnit (s • a) := by
  let f := fun z : ℂ => (⟨_,expUnit_mem G a hg z⟩ : G.Points)
  refine ⟨f,?_,fun z w => Subtype.ext (expUnit_add a z w),?_,?_,?_⟩
  · apply Subtype.ext
    apply matrix_inj
    change matrix (expUnit ((0:ℂ) • a)) = matrix 1
    rw [zero_smul ℂ a,matrix_expUnit,exp_zero]
    rfl
  · exact differentiable_pi.mpr (fun i => expUnit_hol a i)
  · by_contra! he
    have h : (fun z : ℂ => exp (z • a)) = (fun _ => (1 : Op G.n)) :=
      funext fun z => congrArg (fun g : G.Points => matrix g.val) (he z)
    have hd := hasDerivAt_exp_smul_const a (0:ℂ)
    rw [h] at hd
    have he' := hd.unique (hasDerivAt_const (0:ℂ) (1 : Op G.n))
    have hz : a = 0 := by simpa only [zero_smul ℂ a,exp_zero,one_mul] using he'
    simp [hz] at ha

  · intro s
    change expUnit ((s : ℂ) • a) = _
    congr 1

private theorem direction (G : ReductiveGroup) (hc : IsConnected (range G.coord))
    (hne : ∃ g : G.Points, g ≠ 1) :
    ∃ a : Op G.n, ‖a‖ = 1 ∧ ∀ s : ℝ, 0 < s →
      s • a ∈ closure {x : Op G.n | expUnit x ∈ G.subgroup} :=
  limiting_direction _ (fun _ h _ => G.subgroup.pow_mem h _) (small G hc hne)

/-- A nontrivial connected closed algebraic matrix group contains a
nonconstant entire one-parameter subgroup. A limit of directions of local
logarithms supplies a real ray. Polynomial continuation fills the line. -/
theorem exists_complex_parameter (G : ReductiveGroup) (hc : IsConnected (range G.coord))
    (hne : ∃ g : G.Points, g ≠ 1) :
    ∃ f : ℂ → G.Points, f 0 = 1 ∧ (∀ z w, f (z+w) = f z * f w) ∧
      Differentiable ℂ (G.coord ∘ f) ∧ ∃ z, f z ≠ 1 := by
  obtain ⟨a,ha,hg⟩ := direction G hc hne
  obtain ⟨f,h₀,hm,hf,hne,_⟩ := parameter G a ha hg
  exact ⟨f,h₀,hm,hf,hne⟩

private theorem k_tangent (G : ReductiveGroup) (hc : IsConnected (range G.coord))
    (hne : ∃ g : G.Points, g ≠ 1) (K : Set G.Points) (hk : G.CompactRealForm K) :
    ∃ v, G.Tangent K v ∧ v ≠ 0 := by
  obtain ⟨a,ha,hg⟩ := direction G hc hne
  obtain ⟨f,h₀,_,hf,_,hval⟩ := parameter G a ha hg
  let c : ℝ → G.Points := fun t => f t
  have hc' : Differentiable ℝ (fun t : ℝ => G.coord (c t)) :=
    (hf.restrictScalars ℝ).comp Complex.ofRealCLM.differentiable
  let v := deriv (fun t : ℝ => G.coord (c t)) 0
  have hv : HasDerivAt (fun t : ℝ => G.coord (c t)) v 0 := (hc' 0).hasDerivAt
  have ht : G.Tangent univ v := ⟨c,by simp [c,h₀],fun _ => mem_univ _,hv⟩
  obtain ⟨x,y,hx,hy,he⟩ := (hk.2.1 v).mp ht
  by_contra! h
  have hz : v = 0 := by rw [he,h x hx,h y hy,smul_zero,add_zero]
  let R := (readOp G.n).toContinuousLinearMap.restrictScalars ℝ
  have hd := R.hasFDerivAt.comp_hasDerivAt 0 hv
  have eq : R ∘ (fun t : ℝ => G.coord (c t)) = (fun t : ℝ => exp (t • a)) := by
    funext t
    change readOp G.n (entries (f t).val) = _
    rw [read_matrix,hval,matrix_expUnit]
  rw [eq,hz,map_zero] at hd
  have hu := (hasDerivAt_exp_smul_const a (0 : ℝ)).unique hd
  have hzero : a = 0 := by simpa only [zero_smul ℝ a,exp_zero,one_mul] using hu
  simp [hzero] at ha

private theorem k_direction (G : ReductiveGroup) (K : Set G.Points)
    (hT : ∃ v, G.Tangent K v ∧ v ≠ 0)
    (hp : ∀ g ∈ K, ∀ m : ℕ, g ^ m ∈ K) :
    ∃ a : Op G.n, ‖a‖ = 1 ∧ ∀ s : ℝ, 0 < s →
      s • a ∈ closure {x : Op G.n | expUnit x ∈ Subtype.val '' K} := by
  apply limiting_direction
  · rintro _ ⟨g,hg,rfl⟩ m
    exact ⟨g ^ m,hp g hg m,rfl⟩
  apply small_in
  obtain ⟨v,⟨c,h₀,hc,hv⟩,hne⟩ := hT
  intro U ho hu
  have ht : Tendsto (fun t => matrix (c t).val) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h := ((readOp G.n).continuous_of_finiteDimensional.continuousAt
      (x := G.coord (c 0))).tendsto.comp hv.continuousAt.tendsto
    simp only [Function.comp_def,coord,read_matrix,h₀] at h
    exact h
  by_contra! h
  have he : (fun t => G.coord (c t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => G.coord 1 := by
    filter_upwards [ht.eventually (ho.eventually_mem hu)] with t ht'
    exact congrArg G.coord (Subtype.ext (matrix_inj
      (show matrix (c t).val = matrix 1 from h _ ⟨c t,hc t,rfl⟩ ht')))
  exact hne (hv.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he))

/-- The parameter may be chosen with its positive real ray in the compact
form. Only power stability is used in addition to the compact form axioms. -/
theorem exists_real_parameter (G : ReductiveGroup) (hc : IsConnected (range G.coord))
    (hne : ∃ g : G.Points, g ≠ 1) (K : Set G.Points) (hk : G.CompactRealForm K)
    (hp : ∀ g ∈ K, ∀ m : ℕ, g ^ m ∈ K) :
    ∃ f : ℂ → G.Points, f 0 = 1 ∧ (∀ z w, f (z+w) = f z * f w) ∧
      Differentiable ℂ (G.coord ∘ f) ∧ (∃ z, f z ≠ 1) ∧ ∀ s : ℝ, 0 < s → f s ∈ K := by
  obtain ⟨a,ha,hg⟩ := k_direction G K (k_tangent G hc hne K hk) hp
  have hsub : {x : Op G.n | expUnit x ∈ Subtype.val '' K} ⊆
      {x : Op G.n | expUnit x ∈ G.subgroup} := by
    rintro x ⟨g,_,h⟩
    change expUnit x ∈ G.subgroup
    rw [← h]
    exact g.property
  obtain ⟨f,h₀,hm,hf,hne,hval⟩ := parameter G a ha (fun s hs => closure_mono hsub (hg s hs))
  refine ⟨f,h₀,hm,hf,hne,fun s hs => ?_⟩
  have hclosed := hk.1.isClosed.preimage (expUnit_continuous G.n)
  have hmap : {x : Op G.n | expUnit x ∈ Subtype.val '' K} ⊆
      (fun x => entries (expUnit x)) ⁻¹' (G.coord '' K) := by
    rintro x ⟨g,hg,h⟩
    exact ⟨g,hg,congrArg entries h⟩
  obtain ⟨g,hg,he⟩ := closure_minimal hmap hclosed (hg s hs)
  have he' : g = f s := Subtype.ext
    (((linearUnitCoordinates G.n).injective (show entries g.val = entries (expUnit (s • a))
      from he)).trans (hval s).symm)
  exact he' ▸ hg

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
