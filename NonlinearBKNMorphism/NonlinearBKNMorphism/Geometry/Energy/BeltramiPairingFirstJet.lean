import NonlinearBKNMorphism.Geometry.Energy.GlobalBeltramiPairing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/- Li–Sheng, arXiv 2602.13838v3, §6, Joint moduli spaces of stable
Higgs bundles, Lemma 6.24, line 2749 (CTW25, Proposition 7.4).
This is the fixed-curve differentiation step for the integral occurring
in the quadratic Higgs invariant, before multiplication by 1/4.

HiggsTangentQuadraticDifferential, lines 227ff, defines CurveAtlas by
an open coordinate cover with holomorphic changes of coordinates.
Its jac i k x is the complex derivative of e_k composed with the inverse
of e_i at e_i x. The submodule quadratic j consists of holomorphic
coefficients transforming by the square of this derivative, extended
by zero outside their chart targets.

GlobalBeltramiPairing, lines 23 and 222ff, uses smooth Beltrami
coefficients and the Dolbeault quotient RepChange. The coefficient of
exactRep V is (D V(1) + i D V(i))/2. The overlap calculation below
checks the product of the quadratic and Beltrami transformation laws.

The partition construction in GlobalBeltramiPairing, ending at line
604, normalizes a finite family of chart cutoffs by their positive
sum. Its chosen j has type AtlasPartition j X. The map functional is
the quotient lift of chartPair on this partition. Lines 981ff identify
chartIntegral with the sum of the local integrals, using the finite
active set and integral_indicator. The first conclusion below unfolds
this integral all the way to real coordinate area measure. The order
ψ ∧ (Φμ) gives dz ∧ dż = -2i dx ∧ dy.

Smoothness of the family is joint real smoothness on U times each
chart target. Values outside U are unrestricted. The two coefficients
of the affine first jet represent its class modulo ε². -/

namespace NzLean.VariationNonabelianHodgeStructure.BeltramiPairingFirstJet

open Filter Set
open scoped ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

universe u v w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma firstSlot (s : E) (z : ℂ) :
    HasFDerivAt (fun t : E => (t,z)) (ContinuousLinearMap.inl ℝ E ℂ) s := by
  have he : (fun t : E => (t,z)) =
      (fun t : E => ContinuousLinearMap.inl ℝ E ℂ t + (0,z)) := by
    funext t
    change (t,z) = (t + 0, 0 + z)
    rw [add_zero, zero_add]
  rw [he]
  exact (ContinuousLinearMap.inl ℝ E ℂ).hasFDerivAt.add_const (0,z)

private lemma secondSlot (s : E) (z : ℂ) :
    HasFDerivAt (fun y : ℂ => (s,y)) (ContinuousLinearMap.inr ℝ E ℂ) z := by
  have he : (fun y : ℂ => (s,y)) =
      (fun y : ℂ => ContinuousLinearMap.inr ℝ E ℂ y + (s,0)) := by
    funext y
    change (s,y) = (0 + s, y + 0)
    rw [zero_add, add_zero]
  rw [he]
  exact (ContinuousLinearMap.inr ℝ E ℂ).hasFDerivAt.add_const (s,0)

private lemma parameterDeriv {f : E × ℂ → ℂ} {s : E} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f (s,z)) :
    HasFDerivAt (fun t => f (t,z))
      ((fderiv ℝ f (s,z)).comp (ContinuousLinearMap.inl ℝ E ℂ)) s :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp s (firstSlot s z)

private lemma derivativeDifferentiable {f : E × ℂ → ℂ} {p : E × ℂ}
    (hf : ContDiffAt ℝ ∞ f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by simp)
  exact h.differentiableAt (by simp)

private lemma multiplyDerivative {f : E → ℂ} {D : E →L[ℝ] ℂ} {s : E}
    (c : ℂ) (h : HasFDerivAt f D s) :
    HasFDerivAt (fun t => c * f t)
      ((c • ContinuousLinearMap.id ℝ ℂ).comp D) s :=
  (c • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.comp s h

/- Differentiate the Cauchy–Riemann equation in a parameter direction.
Symmetry of the second real differential interchanges this direction
with the two real coordinate directions of the curve. -/
private lemma holomorphicVariation {f : E × ℂ → ℂ} {U : Set E} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V))
    (hhol : ∀ t ∈ U, ∀ y ∈ V, DifferentiableAt ℂ (fun w => f (t,w)) y)
    {s : E} {z : ℂ} (hs : s ∈ U) (hz : z ∈ V) (a : E) :
    DifferentiableAt ℂ (fun w => fderiv ℝ (fun t => f (t,w)) s a) z := by
  let A := fderiv ℝ f
  let B := fderiv ℝ A (s,z)
  let ev := (ContinuousLinearMap.id ℝ ((E × ℂ) →L[ℝ] ℂ)).flip
  have sm (t : E) (ht : t ∈ U) (w : ℂ) (hw : w ∈ V) :
      ContDiffAt ℝ ∞ f (t,w) :=
    hf.contDiffAt ((hU.prod hV).mem_nhds ⟨ht,hw⟩)
  have cr : (fun t => A (t,z) (0,Complex.I)) =ᶠ[𝓝 s]
      (fun t => Complex.I * A (t,z) (0,1)) := by
    filter_upwards [hU.mem_nhds hs] with t ht
    obtain ⟨C,hC,hI⟩ := ScalarBar.ofHol (hhol t ht z hz)
    have hD : HasFDerivAt (fun w => f (t,w))
        ((A (t,z)).comp (ContinuousLinearMap.inr ℝ E ℂ)) z :=
      ((sm t ht z hz).differentiableAt (by simp)).hasFDerivAt.comp z
        (secondSlot t z)
    rw [hC.unique hD, mul_zero, sub_zero] at hI
    exact hI
  have hA : HasFDerivAt A B (s,z) :=
    (derivativeDifferentiable (sm s hs z hz)).hasFDerivAt
  have along (b : E × ℂ) :
      HasFDerivAt (fun t => A (t,z) b)
        ((ev b).comp (B.comp (ContinuousLinearMap.inl ℝ E ℂ))) s :=
    (ev b).hasFDerivAt.comp s (hA.comp s (firstSlot s z))
  have mixed : B (a,0) (0,Complex.I) = Complex.I * B (a,0) (0,1) := by
    have h := multiplyDerivative Complex.I (along (0,1))
    have e := (along (0,Complex.I)).unique (h.congr_of_eventuallyEq cr)
    exact DFunLike.congr_fun e a
  have hw : HasFDerivAt (fun w => A (s,w) (a,0))
      ((ev (a,0)).comp (B.comp (ContinuousLinearMap.inr ℝ E ℂ))) z :=
    (ev (a,0)).hasFDerivAt.comp z (hA.comp z (secondSlot s z))
  have he : (fun w => fderiv ℝ (fun t => f (t,w)) s a) =ᶠ[𝓝 z]
      (fun w => A (s,w) (a,0)) := by
    filter_upwards [hV.mem_nhds hz] with w hmem
    exact DFunLike.congr_fun (parameterDeriv (sm s hs w hmem)).fderiv a
  have hsym : IsSymmSndFDerivAt ℝ f (s,z) :=
    (sm s hs z hz).isSymmSndFDerivAt (by simp)
  apply ScalarBar.hol
  refine ⟨_, hw.congr_of_eventuallyEq he, ?_⟩
  change B (0,Complex.I) (a,0) = Complex.I * (B (0,1) (a,0) - 2 * 0)
  rw [mul_zero, sub_zero]
  exact (hsym (0,Complex.I) (a,0)).trans
    (mixed.trans (congrArg (fun b : ℂ => Complex.I * b) (hsym (a,0) (0,1))))

/- A finite subcover gives one parameter neighborhood valid at every
point of a compact chart support. -/
private lemma compactEventually {Y : Type} [TopologicalSpace Y]
    {s : Y} {K : Set ℂ} (hK : IsCompact K)
    {P : Y → ℂ → Prop}
    (h : ∀ z ∈ K, ∀ᶠ p in 𝓝 (s,z), P p.1 p.2) :
    ∀ᶠ t in 𝓝 s, ∀ z ∈ K, P t z := by
  classical
  have aux (z : K) : ∃ V : Set ℂ, IsOpen V ∧ z.val ∈ V ∧
      ∀ᶠ t in 𝓝 s, ∀ w ∈ V, P t w := by
    have hn : {p : Y × ℂ | P p.1 p.2} ∈ 𝓝 (s,z.val) := h z.val z.property
    rw [nhds_prod_eq] at hn
    obtain ⟨u,hu,v,hv,huv⟩ := Filter.mem_prod_iff.mp hn
    obtain ⟨V,hsub,hVo,hz⟩ := mem_nhds_iff.mp hv
    refine ⟨V,hVo,hz,?_⟩
    filter_upwards [hu] with t ht
    intro w hw
    exact huv (show (t,w) ∈ u ×ˢ v from ⟨ht,hsub hw⟩)
  let V : K → Set ℂ := fun z => (aux z).choose
  have hV (z : K) : IsOpen (V z) ∧ z.val ∈ V z ∧
      ∀ᶠ t in 𝓝 s, ∀ w ∈ V z, P t w := (aux z).choose_spec
  have cover : K ⊆ ⋃ z : K, V z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,(hV ⟨z,hz⟩).2.1⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V (fun z => (hV z).1) cover
  have fin (S : Finset K) : ∀ᶠ t in 𝓝 s, ∀ i ∈ S, ∀ z ∈ V i, P t z := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      filter_upwards [(hV i).2.2, ih] with t ht ht'
      intro b hb
      rcases Finset.mem_insert.mp hb with e | hmem
      · subst b
        exact ht
      · exact ht' b hmem
  filter_upwards [fin T] with t ht
  intro z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT hz)
  obtain ⟨hmem,hzi⟩ := Set.mem_iUnion.mp hi
  exact ht i hmem z hzi

/- Strict differentiability controls the two points (t,w) and (s,w)
near (s,z). Continuity of the differential permits replacing its value
at (s,z) by its value at (s,w) in the Taylor polynomial. -/
private lemma compactTaylor {f : E × ℂ → ℂ} {s : E}
    {W : Set (E × ℂ)} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {K : Set ℂ} (hK : IsCompact K) (hsub : ∀ z ∈ K, (s,z) ∈ W)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in 𝓝 s, ∀ z ∈ K,
      ‖f (t,z) - f (s,z) - fderiv ℝ (fun u => f (u,z)) s (t-s)‖ ≤
        c * ‖t-s‖ := by
  let A := fderiv ℝ f
  have sm (p : E × ℂ) (hp : p ∈ W) : ContDiffAt ℝ ∞ f p :=
    hf.contDiffAt (hW.mem_nhds hp)
  refine compactEventually hK ?_
  intro z hz
  have hcont : ContinuousAt A (s,z) :=
    (derivativeDifferentiable (sm (s,z) (hsub z hz))).continuousAt
  have hstrict : HasStrictFDerivAt f (A (s,z)) (s,z) := by
    refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f' := A) ?_ hcont
    filter_upwards [hW.mem_nhds (hsub z hz)] with p hp
    exact ((sm p hp).differentiableAt (by simp)).hasFDerivAt
  have hsmall := (Asymptotics.isLittleO_iff.mp hstrict.isLittleO) (half_pos hc)
  have hfix : Continuous (fun p : E × ℂ => (s,p.2)) :=
    continuous_const.prodMk continuous_snd
  have shift : Tendsto (fun p : E × ℂ => (s,p.2)) (𝓝 (s,z)) (𝓝 (s,z)) :=
    hfix.tendsto (s,z)
  have both : Tendsto (fun p : E × ℂ => (p,(s,p.2)))
      (𝓝 (s,z)) (𝓝 ((s,z),(s,z))) :=
    (continuous_id.prodMk hfix).tendsto (s,z)
  have limA : Tendsto A (𝓝 (s,z)) (𝓝 (A (s,z))) := hcont
  have near : ∀ᶠ p in 𝓝 (s,z), (s,p.2) ∈ W :=
    shift (hW.mem_nhds (hsub z hz))
  have close : ∀ᶠ p in 𝓝 (s,z), dist (A (s,p.2)) (A (s,z)) < c / 2 :=
    Metric.tendsto_nhds.mp (limA.comp shift) (c / 2) (half_pos hc)
  filter_upwards [both.eventually hsmall, near, close] with p hp hpW hpB
  let d : E × ℂ := p - (s,p.2)
  have he : d = (p.1 - s, (0 : ℂ)) := by
    change (p.1 - s, p.2 - p.2) = (p.1 - s, (0 : ℂ))
    rw [sub_self]
  have hd : ‖d‖ = ‖p.1 - s‖ := by
    rw [he]
    change max ‖p.1 - s‖ ‖(0 : ℂ)‖ = ‖p.1 - s‖
    rw [norm_zero, max_eq_left (norm_nonneg _)]
  change ‖f p - f (s,p.2) - A (s,z) d‖ ≤ c / 2 * ‖d‖ at hp
  have hop : ‖A (s,z) - A (s,p.2)‖ ≤ c / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hpB.le
  have hdiff : ‖(A (s,z) - A (s,p.2)) d‖ ≤ c / 2 * ‖d‖ :=
    ((A (s,z) - A (s,p.2)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  change ‖f p - f (s,p.2) - fderiv ℝ (fun u => f (u,p.2)) s (p.1-s)‖ ≤
    c * ‖p.1-s‖
  rw [(parameterDeriv (sm (s,p.2) hpW)).fderiv]
  change ‖f p - f (s,p.2) - A (s,p.2) (p.1-s,0)‖ ≤ c * ‖p.1-s‖
  rw [← he]
  calc
    _ = ‖(f p - f (s,p.2) - A (s,z) d) + (A (s,z) - A (s,p.2)) d‖ := by
      rw [sub_apply, sub_add_sub_cancel]
    _ ≤ c / 2 * ‖d‖ + c / 2 * ‖d‖ :=
      (norm_add_le _ _).trans (add_le_add hp hdiff)
    _ = c * ‖p.1-s‖ := by rw [← add_mul, add_halves, hd]

private lemma normScaled {r : ℝ} (hr : 0 ≤ r) (v : ℂ) :
    ‖(r : ℂ)⁻¹ * v‖ = r⁻¹ * ‖v‖ := by
  rw [norm_mul, norm_inv]
  simp [Real.norm_eq_abs, abs_of_nonneg hr]

private lemma smallScaled {r c : ℝ} {v : ℂ} (hr : 0 ≤ r) (hc : 0 < c)
    (h : ‖v‖ ≤ c / 2 * r) : ‖(r : ℂ)⁻¹ * v‖ < c := by
  rw [normScaled hr]
  by_cases h0 : r = 0
  · rw [h0, inv_zero, zero_mul]
    exact hc
  calc
    _ ≤ r⁻¹ * (c / 2 * r) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr)
    _ = c / 2 := by rw [mul_comm (c / 2) r, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ < c := half_lt_self hc

private lemma hasDerivativeOfRemainder {F : E → ℂ} {D : E →L[ℝ] ℂ} {s : E}
    (h : Tendsto (fun t => (‖t-s‖ : ℂ)⁻¹ * (F t - F s - D (t-s)))
      (𝓝 s) (𝓝 0)) : HasFDerivAt F D s := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp h c hc] with t ht
  change ‖F t - F s - D (t-s)‖ ≤ c * ‖t-s‖
  by_cases he : t = s
  · subst t
    simp
  have hn : ‖t-s‖ ≠ 0 := fun h0 => he (sub_eq_zero.mp (norm_eq_zero.mp h0))
  rw [dist_zero_right, normScaled (norm_nonneg (t-s))] at ht
  calc
    _ = ‖t-s‖ * (‖t-s‖⁻¹ * ‖F t - F s - D (t-s)‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ ≤ ‖t-s‖ * c := mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)
    _ = c * ‖t-s‖ := mul_comm _ _

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {j : CurveAtlas X ι}

/- Membership in quadratic j checks the zero extension, holomorphicity
and the fixed square-Jacobian transition equation separately. -/
private lemma sectionDerivative {U : Set E} (hU : IsOpen U)
    (q : E → quadratic j)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun p : E × ℂ => (q p.1).val i p.2)
      (U ×ˢ (j.e i).target)) {s : E} (hs : s ∈ U) :
    ∃ d : E → quadratic j, ∀ a i z,
      (d a).val i z = fderiv ℝ (fun t => (q t).val i z) s a := by
  let d : E → ι → ℂ → ℂ := fun a i z =>
    fderiv ℝ (fun t => (q t).val i z) s a
  have hd (a : E) : d a ∈ quadratic j := by
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      have he : (fun t => (q t).val i z) = (fun _ : E => (0 : ℂ)) :=
        funext fun t => (q t).property.1 i z hz
      have h0 : HasFDerivAt (fun t => (q t).val i z) (0 : E →L[ℝ] ℂ) s := by
        rw [he]
        apply hasFDerivAt_const
      exact DFunLike.congr_fun h0.fderiv a
    · intro i z hz
      exact holomorphicVariation hU (j.e i).open_target (hq i)
        (fun t _ w hw => (q t).property.2.1 i w hw) hs hz a
    · intro i k x hi hk
      let c := (j.jac i k x) ^ 2
      let v : E → ℂ := fun t => (q t).val k (j.e k x)
      have hv : DifferentiableAt ℝ v s := by
        have hkc : ContDiffAt ℝ ∞
            (fun p : E × ℂ => (q p.1).val k p.2) (s,j.e k x) :=
          (hq k).contDiffAt ((hU.prod (j.e k).open_target).mem_nhds
            ⟨hs,(j.e k).map_source hk⟩)
        exact (parameterDeriv hkc).differentiableAt
      have he : (fun t => (q t).val i (j.e i x)) = (fun t => c * v t) :=
        funext fun t => (q t).property.2.2 i k x hi hk
      change fderiv ℝ (fun t => (q t).val i (j.e i x)) s a = c * fderiv ℝ v s a
      rw [he]
      exact DFunLike.congr_fun (multiplyDerivative c hv.hasFDerivAt).fderiv a
  exact ⟨fun a => ⟨d a,hd a⟩, fun _ _ _ => rfl⟩

/- Scalar evaluation of the section derivative is real linear. Its
continuity follows from finite dimensionality of the parameter space. -/
private lemma differentialMap [FiniteDimensional ℝ E]
    (L : quadratic j →ₗ[ℂ] ℂ) (q d : E → quadratic j) (s : E)
    (hd : ∀ a i z, (d a).val i z = fderiv ℝ (fun t => (q t).val i z) s a) :
    ∃ D : E →L[ℝ] ℂ, ∀ a, D a = L (d a) := by
  let A : E →ₗ[ℝ] ℂ :=
    { toFun := fun a => L (d a)
      map_add' := by
        intro a b
        have he : d (a+b) = d a + d b := by
          apply Subtype.ext
          funext i z
          change (d (a+b)).val i z = (d a).val i z + (d b).val i z
          rw [hd, hd, hd, map_add]
        change L (d (a+b)) = L (d a) + L (d b)
        rw [he, map_add]
      map_smul' := by
        intro r a
        have he : d (r • a) = (r : ℂ) • d a := by
          apply Subtype.ext
          funext i z
          change (d (r • a)).val i z = (r : ℂ) * (d a).val i z
          rw [hd, hd, map_smul, Complex.real_smul]
        change L (d (r • a)) = r • L (d a)
        rw [he, map_smul, smul_eq_mul, Complex.real_smul] }
  exact ⟨⟨A,A.continuous_of_finiteDimensional⟩, fun _ => rfl⟩

open scoped ComplexConjugate

/- The Beltrami law cancels one of the two holomorphic Jacobian
factors and contributes its conjugate. This is precisely the area
transformation law for the integrand. -/
private lemma densityOnOverlap (m : BeltramiRep j) (r : quadratic j)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    r.val i (j.e i x) * m.v i (j.e i x) =
      (j.jac i k x * conj (j.jac i k x)) *
        (r.val k (j.e k x) * m.v k (j.e k x)) := by
  have law : j.jac i k x * m.v i (j.e i x) =
      conj (j.jac i k x) * m.v k (j.e k x) := by
    first
    | exact m.law i k x hi hk
    | exact (m.law i k x hi hk).symm
  rw [r.property.2.2 i k x hi hk]
  calc
    _ = (j.jac i k x * r.val k (j.e k x)) *
        (j.jac i k x * m.v i (j.e i x)) := by ring
    _ = _ := by
      rw [law]
      ring

variable [CompactSpace X] [T2Space X]

private lemma fixedAt [FiniteDimensional ℝ E]
    (ξ : RealTangent j) (m : BeltramiRep j) (hm : classOf m = ξ)
    {U : Set E} (hU : IsOpen U) (q : E → quadratic j)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun p : E × ℂ => (q p.1).val i p.2)
      (U ×ˢ (j.e i).target)) {s : E} (hs : s ∈ U) :
    DifferentiableAt ℝ (fun t => functional ξ (q t)) s ∧
      ∃ d : E → quadratic j,
        (∀ a i z, (d a).val i z = fderiv ℝ (fun t => (q t).val i z) s a) ∧
        ∀ a, fderiv ℝ (fun t => functional ξ (q t)) s a = functional ξ (d a) := by
  obtain ⟨d,hd⟩ := sectionDerivative hU q hq hs
  have hdesc := coordinateIndependenceAndDescent.{u, v, 0, 0, 0} ξ m hm
  obtain ⟨D,hD⟩ := differentialMap (functional ξ) q d s hd
  let R : E → quadratic j := fun t =>
    (‖t-s‖ : ℂ)⁻¹ • (q t - q s - d (t-s))
  have hR : LocalUniform (𝓝 s) R 0 := by
    intro i K hK hsub ε hε
    have hsmall := compactTaylor (s := s) (hU.prod (j.e i).open_target)
      (hq i) hK (fun z hz => ⟨hs,hsub hz⟩) (half_pos hε)
    filter_upwards [hsmall] with t ht
    intro z hz
    change ‖(‖t-s‖ : ℂ)⁻¹ *
      ((q t).val i z - (q s).val i z - (d (t-s)).val i z) - (0 : ℂ)‖ < ε
    rw [sub_zero, hd (t-s) i z]
    exact smallScaled (norm_nonneg (t-s)) hε (ht z hz)
  -- Apply the compact-support integral bounds of the imported pairing theorem.
  have hlim : Tendsto (fun t => functional ξ (R t)) (𝓝 s)
      (𝓝 (functional ξ 0)) :=
    hdesc.2.2.2.2 E (𝓝 s) R 0 hR
  have hpair : HasFDerivAt (fun t => functional ξ (q t)) D s := by
    apply hasDerivativeOfRemainder
    simpa only [R, map_smul, smul_eq_mul, map_sub, map_zero, hD] using hlim
  exact ⟨hpair.differentiableAt, d, hd, fun a =>
    (DFunLike.congr_fun hpair.fderiv a).trans (hD a)⟩

open MeasureTheory
open scoped BigOperators

/-- Differentiation of the fixed Beltrami pairing on holomorphic quadratic
sections. The coordinate integral and overlap identity record the geometric
normalization. The derivative section has exactly the parameter derivatives
of the original coefficients. The affine family gives both coefficients of
the induced first jet, including evaluation at any square-zero parameter. -/
theorem differentiateBeltramiIntegral
    (ξ : RealTangent j) (m : BeltramiRep j) (hm : classOf m = ξ) :
    (∀ (A : Type w) (P : AtlasPartition j A) (r : quadratic j),
      chartIntegral P m r = functional ξ r ∧
      functional ξ r = (-2 * Complex.I) *
        (∑' a : A, ∫ z in (j.e (P.p a).i).target,
          ((P.p a).w ((j.e (P.p a).i).symm z) : ℂ) *
            (r.val (P.p a).i z * m.v (P.p a).i z))) ∧
    (∀ (r : quadratic j) (i k : ι) (x : X),
      x ∈ (j.e i).source → x ∈ (j.e k).source →
      r.val i (j.e i x) * m.v i (j.e i x) =
        (j.jac i k x * conj (j.jac i k x)) *
          (r.val k (j.e k x) * m.v k (j.e k x))) ∧
    (∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U →
      ∀ q : (Fin n → ℝ) → quadratic j,
        (∀ i, ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℂ => (q p.1).val i p.2)
          (U ×ˢ (j.e i).target)) →
        DifferentiableOn ℝ (fun t => functional ξ (q t)) U ∧
        ∀ s ∈ U, DifferentiableAt ℝ (fun t => functional ξ (q t)) s ∧
          ∃ d : (Fin n → ℝ) → quadratic j,
            (∀ a i z, (d a).val i z = fderiv ℝ (fun t => (q t).val i z) s a) ∧
            (∀ a, fderiv ℝ (fun t => functional ξ (q t)) s a = functional ξ (d a)) ∧
            ∀ (A : Type w) (P : AtlasPartition j A),
              DifferentiableAt ℝ (fun t => chartIntegral P m (q t)) s ∧
              ∀ a, fderiv ℝ (fun t => chartIntegral P m (q t)) s a =
                chartIntegral P m (d a)) ∧
    ∀ q₀ q₁ : quadratic j,
      let F : ℝ → ℂ := fun t => functional ξ (q₀ + (t : ℂ) • q₁)
      DifferentiableAt ℝ F 0 ∧
      (F 0, fderiv ℝ F 0 1) = (functional ξ q₀, functional ξ q₁) ∧
      ∀ (A : Type w') [CommRing A] [Algebra ℂ A] (ε : A), ε ^ 2 = 0 →
        algebraMap ℂ A (F 0) + ε * algebraMap ℂ A (fderiv ℝ F 0 1) =
          algebraMap ℂ A (functional ξ q₀) + ε * algebraMap ℂ A (functional ξ q₁) := by
  have hdesc := coordinateIndependenceAndDescent.{u, v, w, 0, 0} ξ m hm
  refine ⟨?_, densityOnOverlap m, ?_, ?_⟩
  · intro A P r
    have h := hdesc.1 m hm A P r
    refine ⟨h, ?_⟩
    calc
      functional ξ r = chartIntegral P m r := h.symm
      _ = (-2 * Complex.I) * (∑' a : A, localIntegral (P.p a) m r) := rfl
      _ = _ := rfl
  · intro n U hU q hq
    have each (s : Fin n → ℝ) (hs : s ∈ U) := fixedAt ξ m hm hU q hq hs
    refine ⟨fun s hs => (each s hs).1.differentiableWithinAt, ?_⟩
    intro s hs
    obtain ⟨hf,d,hd,hdF⟩ := each s hs
    refine ⟨hf,d,hd,hdF,?_⟩
    intro A P
    have e : (fun t => chartIntegral P m (q t)) =
        (fun t => functional ξ (q t)) :=
      funext fun t => hdesc.1 m hm A P (q t)
    rw [e]
    exact ⟨hf, fun a => (hdF a).trans (hdesc.1 m hm A P (d a)).symm⟩
  · intro q₀ q₁
    let F : ℝ → ℂ := fun t => functional ξ (q₀ + (t : ℂ) • q₁)
    have affine (c : ℂ) : functional ξ (q₀ + c • q₁) =
        functional ξ q₀ + c * functional ξ q₁ := by
      simpa only [one_smul, one_mul] using hdesc.2.2.2.1 1 c q₀ q₁
    have eF : F = (fun t : ℝ => t • functional ξ q₁ + functional ξ q₀) := by
      funext t
      change functional ξ (q₀ + (t : ℂ) • q₁) = _
      rw [affine, Complex.real_smul, add_comm]
    let D : ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (functional ξ q₁)
    have hD : HasFDerivAt F D 0 := by
      rw [eF]
      exact D.hasFDerivAt.add_const (functional ξ q₀)
    have h0 : F 0 = functional ξ q₀ := by simp [F]
    have h1 : fderiv ℝ F 0 1 = functional ξ q₁ := by
      rw [hD.fderiv]
      exact one_smul ℝ (functional ξ q₁)
    refine ⟨hD.differentiableAt, ?_, ?_⟩
    · exact Prod.ext h0 h1
    · intro A _ _ ε _
      -- An affine family already has no terms of degree two or higher.
      change algebraMap ℂ A (F 0) + ε * algebraMap ℂ A (fderiv ℝ F 0 1) = _
      rw [h0, h1]

end NzLean.VariationNonabelianHodgeStructure.BeltramiPairingFirstJet
