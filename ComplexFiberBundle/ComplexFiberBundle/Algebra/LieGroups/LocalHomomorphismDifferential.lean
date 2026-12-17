import ComplexFiberBundle.Algebra.LieAlgebras.SemisimpleCoordinates
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
proof of Lemma 3.23. This module supplies the differential criterion for
the multiplication homomorphism. A continuous inverse germ of a Lie
homomorphism satisfies a local group law. Estimates for its iterated
products give a linear bound, from which the differential is both
injective and surjective. We also construct normalized identity
coordinates for every complex Lie group and verify the coordinate
regularity required by the derived-subgroup theorem.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open ComplexFiberBundle.Algebra.LieAlgebras

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2700000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem smallIncrement {P : Type*} [Group P] [TopologicalSpace P]
    (a : IdentityChart P E) (ha : ContDiffAt ℂ ∞ a.mulC 0) :
    ∀ᶠ p : E × E in 𝓝 0, ‖a.mulC p - p.1 - p.2‖ ≤ ‖p.2‖ / 2 := by
  let D := fderiv ℂ a.mulC 0
  have hd : HasStrictFDerivAt a.mulC D 0 :=
    ha.hasStrictFDerivAt (ha.differentiableAt (by simp)).hasFDerivAt (by simp)
  have he : ∀ᶠ p : (E × E) × (E × E) in 𝓝 (0,0),
      ‖a.mulC p.1 - a.mulC p.2 - D (p.1 - p.2)‖ ≤
        (1 : ℝ) / 4 * ‖p.1 - p.2‖ :=
    hd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have t₁ : Tendsto (fun p : E × E => (p,(p.1,(0 : E))))
      (𝓝 0) (𝓝 (0,0)) :=
    (show Continuous (fun p : E × E => (p,(p.1,(0 : E)))) from
      continuous_id.prodMk (continuous_fst.prodMk continuous_const)).tendsto 0
  have t₂ : Tendsto (fun p : E × E => (((0 : E),p.2),((0 : E),(0 : E))))
      (𝓝 0) (𝓝 (0,0)) :=
    (show Continuous (fun p : E × E => (((0 : E),p.2),((0 : E),(0 : E)))) from
      (continuous_const.prodMk continuous_snd).prodMk continuous_const).tendsto 0
  have tx : Tendsto (@Prod.fst E E) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have ty : Tendsto (@Prod.snd E E) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [t₁.eventually he,t₂.eventually he,tx.eventually a.read_pt,
    ty.eventually a.read_pt] with p h₁ h₂ hx hy
  rcases p with ⟨x,y⟩
  change ‖a.mulC (x,y) - a.mulC (x,0) - D ((x,y) - (x,0))‖ ≤
    (1 : ℝ) / 4 * ‖(x,y) - (x,(0 : E))‖ at h₁
  change ‖a.mulC (0,y) - a.mulC (0,0) - D (((0 : E),y) - 0)‖ ≤
    (1 : ℝ) / 4 * ‖((0 : E),y) - 0‖ at h₂
  have h₁₀ : a.mulC (x,0) = x := by
    change a.read (a.pt x * a.pt 0) = x
    rw [a.pt_zero,mul_one]
    exact hx
  have h₀₂ : a.mulC (0,y) = y := by
    change a.read (a.pt 0 * a.pt y) = y
    rw [a.pt_zero,one_mul]
    exact hy
  have h₀₀ : a.mulC (0,0) = 0 := by
    change a.read (a.pt 0 * a.pt 0) = 0
    rw [a.pt_zero,one_mul,a.read_one]
  have hs : (x,y) - (x,(0 : E)) = ((0 : E),y) :=
    Prod.ext (sub_self _) (sub_zero _)
  have hn : ‖((0 : E),y)‖ = ‖y‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg y)]
  rw [h₁₀,hs,hn] at h₁
  simp only [h₀₂,h₀₀,sub_zero,hn] at h₂
  change ‖a.mulC (x,y) - x - y‖ ≤ ‖y‖ / 2
  calc
    ‖a.mulC (x,y) - x - y‖ =
        ‖(a.mulC (x,y) - x - D (0,y)) - (y - D (0,y))‖ := by
          congr 1
          abel
    _ ≤ ‖a.mulC (x,y) - x - D (0,y)‖ + ‖y - D (0,y)‖ := norm_sub_le _ _
    _ ≤ ‖y‖ / 2 := by linarith only [h₁,h₂]

/-- A continuous local homomorphism in identity coordinates has a linear
bound at the identity. The induction keeps all partial products in the
neighborhood where the group law estimates hold. -/
private theorem localLinearBound {P Q : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    (a : IdentityChart P E) (b : IdentityChart Q F)
    (ha : ContDiffAt ℂ ∞ a.mulC 0) (hb : ContDiffAt ℂ ∞ b.mulC 0)
    (s : F → E) (s0 : s 0 = 0) (ts : Tendsto s (𝓝 0) (𝓝 0))
    (hs : ∀ᶠ p : F × F in 𝓝 0, s (b.mulC p) = a.mulC (s p.1,s p.2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 (0 : F), c * ‖s y‖ ≤ ‖y‖ := by
  have tx : Tendsto (@Prod.fst F F) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have ty : Tendsto (@Prod.snd F F) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have tp : Tendsto (fun p : F × F => (s p.1,s p.2)) (𝓝 0) (𝓝 0) :=
    (ts.comp tx).prodMk_nhds (ts.comp ty)
  have hball : ∀ᶠ x in 𝓝 (0 : F), ‖s x‖ ≤ 1 := by
    have h : ∀ᶠ v in 𝓝 (0 : E), v ∈ Metric.ball 0 1 :=
      Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [ts.eventually h] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le
  have hpair : ∀ᶠ p : F × F in 𝓝 0,
      ‖s p.1‖ ≤ 1 ∧ ‖b.mulC p‖ ≤ ‖p.1‖ + 2 * ‖p.2‖ ∧
      ‖s (b.mulC p) - s p.1 - s p.2‖ ≤ ‖s p.2‖ / 2 := by
    filter_upwards [tx.eventually hball,smallIncrement b hb,
      tp.eventually (smallIncrement a ha),hs] with p h₁ h₂ h₃ h₄
    refine ⟨h₁,?_,?_⟩
    · linarith only [h₂,norm_sub_norm_le (b.mulC p) p.1,
        norm_sub_norm_le (b.mulC p - p.1) p.2,norm_nonneg p.2]
    · rw [h₄]
      exact h₃
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp hpair
  have step (x y : F) (hx : ‖x‖ < δ) (hy : ‖y‖ < δ) :
      ‖s x‖ ≤ 1 ∧ ‖b.mulC (x,y)‖ ≤ ‖x‖ + 2 * ‖y‖ ∧
      ‖s (b.mulC (x,y)) - s x - s y‖ ≤ ‖s y‖ / 2 := by
    have h : (x,y) ∈ Metric.ball (0 : F × F) δ := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt hx hy
    exact hsmall h
  refine ⟨δ / 8,by linarith,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : F) (show 0 < δ / 4 by linarith)] with y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  by_contra hn
  have hbad : ‖y‖ < δ / 8 * ‖s y‖ := lt_of_not_ge hn
  have hy' : ‖y‖ < δ := by linarith
  have hsy : 0 < ‖s y‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [h,norm_zero,mul_zero] at hbad
    exact (not_lt_of_ge (norm_nonneg y)) hbad
  have control (n : ℕ) (x : F) (hx : ‖x‖ < δ)
      (he : ‖s x - n • s y‖ ≤ (n : ℝ) * ‖s y‖ / 2) :
      (n : ℝ) * ‖s y‖ ≤ 2 := by
    have hns : ‖n • s y‖ = (n : ℝ) * ‖s y‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℂ,norm_smul]
      simp
    have h := norm_sub_norm_le (n • s y) (s x)
    rw [hns,norm_sub_rev] at h
    linarith only [he,h,(step x y hx hy').1]
  have iter (n : ℕ) : ∃ x : F, ‖x‖ < δ ∧
      ‖x‖ ≤ δ / 4 * ((n : ℝ) * ‖s y‖) ∧
      ‖s x - n • s y‖ ≤ (n : ℝ) * ‖s y‖ / 2 := by
    induction n with
    | zero =>
      refine ⟨0,by simpa only [norm_zero] using hδ,?_,?_⟩
      · simp
      · simp [s0]
    | succ n ih =>
      obtain ⟨x,hx,hsize,herr⟩ := ih
      have ht := mul_le_mul_of_nonneg_left (control n x hx herr)
        (show 0 ≤ δ / 4 by linarith)
      obtain ⟨_,hu,hv⟩ := step x y hx hy'
      refine ⟨b.mulC (x,y),?_,?_,?_⟩
      · linarith only [hu,hsize,ht,hy]
      · rw [Nat.cast_succ]
        linarith only [hu,hsize,hbad.le]
      · rw [Nat.cast_succ,succ_nsmul]
        have he : s (b.mulC (x,y)) - (n • s y + s y) =
            (s (b.mulC (x,y)) - s x - s y) + (s x - n • s y) := by abel
        rw [he]
        refine (norm_add_le _ _).trans ?_
        linarith only [hv,herr]
  obtain ⟨n,hn'⟩ := exists_nat_gt (2 / ‖s y‖)
  obtain ⟨x,hx,_,he⟩ := iter n
  exact (not_lt_of_ge (control n x hx he)) ((div_lt_iff₀ hsy).mp hn')

private theorem smallScalar (x : E) {P : E → Prop} (h : ∀ᶠ v in 𝓝 0, P v) :
    ∃ z : ℂ, z ≠ 0 ∧ P (z • x) := by
  have ht : Tendsto (fun z : ℂ => z • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (MatrixLie.ray x).continuousAt.tendsto
  have hz : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := eventually_mem_nhdsWithin
  exact (hz.and ((ht.mono_left nhdsWithin_le_nhds).eventually h)).exists

/-- The lower bound gives injectivity. To prove surjectivity, approximate
a small multiple of each target vector by the linear image and rescale. -/
private theorem derivativeEquiv [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {D : E →L[ℂ] F} (hd : HasFDerivAt f D 0) (h0 : f 0 = 0)
    (s : F → E) (ts : Tendsto s (𝓝 0) (𝓝 0))
    (hs : ∀ᶠ y in 𝓝 0, f (s y) = y) {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ x in 𝓝 0, c * ‖x‖ ≤ ‖f x‖) :
    ∃ L : E ≃L[ℂ] F, D = (L : E →L[ℂ] F) := by
  have err {r : ℝ} (hr : 0 < r) :
      ∀ᶠ x in 𝓝 (0 : E), ‖f x - D x‖ ≤ r * ‖x‖ := by
    simpa only [h0,sub_zero] using hd.isLittleO.bound hr
  have ker (x : E) (hx : D x = 0) : x = 0 := by
    obtain ⟨z,hz,h₁,h₂⟩ := smallScalar x (hl.and (err (half_pos hc)))
    rw [map_smul,hx,smul_zero,sub_zero] at h₂
    by_contra h
    have hp : 0 < ‖z • x‖ := norm_pos_iff.mpr (smul_ne_zero hz h)
    linarith only [h₁,h₂,mul_pos hc hp]
  have hi : Function.Injective D := by
    intro x y h
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
  have ho : Function.Surjective D := by
    intro y
    let R : Submodule ℂ F := LinearMap.range D.toLinearMap
    by_contra hn
    have hy : y ∈ (R : Set F)ᶜ := hn
    have hclosed : IsClosed (R : Set F) := R.isClosed_of_finiteDimensional
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hy)
    let k := ε / (‖y‖ + 1)
    have hp : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
    have hk : 0 < k := div_pos hε hp
    have hky : k * ‖y‖ < ε := by
      calc
        k * ‖y‖ < k * (‖y‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hk
        _ = ε := div_mul_cancel₀ ε hp.ne'
    obtain ⟨z,hz,hsol,hlo,he⟩ :=
      smallScalar y (hs.and (ts.eventually (hl.and (err (mul_pos hk hc)))))
    rw [hsol,norm_smul] at hlo
    rw [hsol] at he
    let x := s (z • y)
    have hnear : ‖z • y - D x‖ < ‖z‖ * ε := by
      calc
        ‖z • y - D x‖ ≤ k * c * ‖x‖ := he
        _ = k * (c * ‖x‖) := mul_assoc _ _ _
        _ ≤ k * (‖z‖ * ‖y‖) := mul_le_mul_of_nonneg_left hlo hk.le
        _ = ‖z‖ * (k * ‖y‖) := mul_left_comm _ _ _
        _ < ‖z‖ * ε := mul_lt_mul_of_pos_left hky (norm_pos_iff.mpr hz)
    have hv : z⁻¹ • D x ∈ Metric.ball y ε := by
      have heq : y - z⁻¹ • D x = z⁻¹ • (z • y - D x) := by
        rw [smul_sub,inv_smul_smul₀ hz]
      rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev,heq,norm_smul,norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz)).mpr hnear
    exact (hball hv) (R.smul_mem _ (show D x ∈ R from ⟨x,rfl⟩))
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hi,ho⟩).toContinuousLinearEquiv,?_⟩
  exact ContinuousLinearMap.ext fun _ => rfl

/-- The given manifold chart at the group identity, translated so that
the identity has coordinate zero. -/
def originChart (E : Type*) [NormedAddCommGroup E]
    (P : Type*) [Group P] [TopologicalSpace P] [ChartedSpace E P] :
    IdentityChart P E := by
  let e := chartAt E (1 : P)
  have he : (1 : P) ∈ e.source := mem_chart_source E _
  have tv : Tendsto (fun v : E => v + e 1) (𝓝 0) (𝓝 (e 1)) := by
    simpa only [zero_add] using
      (show Continuous (fun v : E => v + e 1) from continuous_id.add continuous_const).tendsto 0
  refine {
    read := fun x => e x - e 1
    pt := fun v => e.symm (v + e 1)
    read_one := sub_self _
    pt_zero := ?_
    toZero := ?_
    toOne := ?_
    read_pt := ?_
    pt_read := ?_ }
  · rw [zero_add,e.left_inv he]
  · have h := (e.continuousAt he).tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : P => e 1) (𝓝 1) (𝓝 (e 1)))
    simpa only [sub_self] using h
  · simpa only [Function.comp_def,e.left_inv he] using
      (e.symm.continuousAt (e.map_source he)).tendsto.comp tv
  · filter_upwards [tv (e.open_target.mem_nhds (e.map_source he))] with v hv
    change v + e 1 ∈ e.target at hv
    rw [e.right_inv hv,add_sub_cancel_right]
  · filter_upwards [e.open_source.mem_nhds he] with x hx
    rw [sub_add_cancel,e.left_inv hx]

private theorem smoothOriginMul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Type*) [Group P] [TopologicalSpace P] [ChartedSpace E P]
    [LieGroup 𝓘(ℂ,E) ⊤ P] :
    ContDiffAt ℂ ∞ (originChart E P).mulC 0 := by
  let e := chartAt E (1 : P)
  have hm : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ⊤
      (fun p : P × P => p.1 * p.2) := contMDiff_mul _ _
  have h := (contMDiffAt_iff.mp (hm ((1 : P),1))).2
  change ContDiffWithinAt ℂ ⊤
    (fun v : E × E => chartAt E ((1 : P) * 1) (e.symm v.1 * e.symm v.2))
    (Set.range (id : E × E → E × E)) (e 1,e 1) at h
  rw [one_mul,Set.range_id,contDiffWithinAt_univ] at h
  let u : E × E → E × E := fun v => v + (e 1,e 1)
  let m : E × E → E := fun v => e (e.symm v.1 * e.symm v.2)
  have hu : ContDiffAt ℂ ⊤ u 0 := contDiffAt_id.add contDiffAt_const
  have hm' : ContDiffAt ℂ ⊤ m (u 0) := by
    rw [show u 0 = (e 1,e 1) from zero_add _]
    exact h
  have hr : ContDiffAt ℂ ⊤ (fun v => m (u v) - e 1) (0 : E × E) :=
    (hm'.comp 0 hu).sub contDiffAt_const
  change ContDiffAt ℂ ∞ (fun v => m (u v) - e 1) (0 : E × E)
  exact hr.of_le le_top

/-- A holomorphic map fixing the identity is smooth in the normalized
identity chart. This applies to inversion and to every inner automorphism. -/
private theorem smoothOriginMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Type*) [Group P] [TopologicalSpace P] [ChartedSpace E P]
    [LieGroup 𝓘(ℂ,E) ⊤ P]
    (f : P → P) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ f) (h1 : f 1 = 1) :
    ContDiffAt ℂ ∞
      (fun v => (originChart E P).read (f ((originChart E P).pt v))) 0 := by
  let e := chartAt E (1 : P)
  have h := (contMDiffAt_iff.mp (hf (1 : P))).2
  change ContDiffWithinAt ℂ ⊤
    (fun v : E => chartAt E (f 1) (f (e.symm v)))
    (Set.range (id : E → E)) (e 1) at h
  rw [h1,Set.range_id,contDiffWithinAt_univ] at h
  let u : E → E := fun v => v + e 1
  let k : E → E := fun v => e (f (e.symm v))
  have hu : ContDiffAt ℂ ⊤ u 0 := contDiffAt_id.add contDiffAt_const
  have hk : ContDiffAt ℂ ⊤ k (u 0) := by
    rw [show u 0 = e 1 from zero_add _]
    exact h
  have hr : ContDiffAt ℂ ⊤ (fun v => k (u v) - e 1) (0 : E) :=
    (hk.comp 0 hu).sub contDiffAt_const
  change ContDiffAt ℂ ∞ (fun v => k (u v) - e 1) (0 : E)
  exact hr.of_le le_top

/-- All fields of `IdentityChart.Holomorphic` from SemisimpleCoordinates
follow from the complex Lie group structure. In particular, conjugation
is treated for arbitrary elements of the group. -/
theorem originChartHolomorphic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Type*) [Group P] [TopologicalSpace P] [ChartedSpace E P]
    [LieGroup 𝓘(ℂ,E) ⊤ P] : (originChart E P).Holomorphic := by
  refine ⟨smoothOriginMul E P,?_,?_⟩
  · have hi : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun x : P => x⁻¹) :=
      contMDiff_inv _ _
    exact smoothOriginMap E P (fun x : P => x⁻¹) hi (by simp only [inv_one])
  · intro g
    have hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun _ : P => g) := contMDiff_const
    have hid : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun x : P => x) := contMDiff_id
    have hgi : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun _ : P => g⁻¹) := contMDiff_const
    have hconj : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun x : P => g * x * g⁻¹) :=
      (hg.mul hid).mul hgi
    exact smoothOriginMap E P (fun x : P => g * x * g⁻¹) hconj
      (by simp only [mul_one,mul_inv_cancel])

private theorem coordinateEquiv [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {P Q : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (a : IdentityChart P E) (b : IdentityChart Q F)
    (ha : ContDiffAt ℂ ∞ a.mulC 0) (hb : ContDiffAt ℂ ∞ b.mulC 0)
    (f : P →* Q) (tf : Tendsto f (𝓝 1) (𝓝 1))
    (r : Q → P) (tr : Tendsto r (𝓝 1) (𝓝 1))
    (rf : ∀ᶠ x in 𝓝 1, r (f x) = x)
    (fr : ∀ᶠ y in 𝓝 1, f (r y) = y)
    {D : E →L[ℂ] F} (hd : HasFDerivAt (fun x => b.read (f (a.pt x))) D 0) :
    ∃ L : E ≃L[ℂ] F, D = (L : E →L[ℂ] F) := by
  let u : E → F := fun x => b.read (f (a.pt x))
  let v : F → E := fun y => a.read (r (b.pt y))
  have tp : Tendsto (fun x => f (a.pt x)) (𝓝 0) (𝓝 1) := tf.comp a.toOne
  have tq : Tendsto (fun y => r (b.pt y)) (𝓝 0) (𝓝 1) := tr.comp b.toOne
  have tu : Tendsto u (𝓝 0) (𝓝 0) := b.toZero.comp tp
  have tv : Tendsto v (𝓝 0) (𝓝 0) := a.toZero.comp tq
  have uv : ∀ᶠ y in 𝓝 0, u (v y) = y := by
    filter_upwards [tq.eventually a.pt_read,b.toOne.eventually fr,b.read_pt]
      with y h₁ h₂ h₃
    dsimp only [u,v]
    rw [h₁,h₂,h₃]
  have vu : ∀ᶠ x in 𝓝 0, v (u x) = x := by
    filter_upwards [tp.eventually b.pt_read,a.toOne.eventually rf,a.read_pt]
      with x h₁ h₂ h₃
    dsimp only [u,v]
    rw [h₁,h₂,h₃]
  have u0 : u 0 = 0 := by
    dsimp only [u]
    rw [a.pt_zero,map_one,b.read_one]
  have v0 := vu.self_of_nhds
  rw [u0] at v0
  have tx : Tendsto (fun p : F × F => b.pt p.1) (𝓝 0) (𝓝 1) :=
    b.toOne.comp (continuous_fst.tendsto (0 : F × F))
  have ty : Tendsto (fun p : F × F => b.pt p.2) (𝓝 0) (𝓝 1) :=
    b.toOne.comp (continuous_snd.tendsto (0 : F × F))
  have rx : Tendsto (fun p : F × F => r (b.pt p.1)) (𝓝 0) (𝓝 1) := tr.comp tx
  have ry : Tendsto (fun p : F × F => r (b.pt p.2)) (𝓝 0) (𝓝 1) := tr.comp ty
  have vm : ∀ᶠ p : F × F in 𝓝 0, v (b.mulC p) = a.mulC (v p.1,v p.2) := by
    filter_upwards [(MatrixLie.mulOne tx ty).eventually b.pt_read,
      rx.eventually a.pt_read,ry.eventually a.pt_read,
      (MatrixLie.mulOne rx ry).eventually rf,tx.eventually fr,ty.eventually fr]
      with p h₁ h₂ h₃ h₄ h₅ h₆
    rw [map_mul,h₅,h₆] at h₄
    change a.read (r (b.pt (b.read (b.pt p.1 * b.pt p.2)))) =
      a.read (a.pt (a.read (r (b.pt p.1))) * a.pt (a.read (r (b.pt p.2))))
    rw [h₁,h₂,h₃,h₄]
  obtain ⟨c,hc,hbound⟩ := localLinearBound a b ha hb v v0 tv vm
  have hl : ∀ᶠ x in 𝓝 0, c * ‖x‖ ≤ ‖u x‖ := by
    filter_upwards [tu.eventually hbound,vu] with x hx h
    rwa [h] at hx
  exact derivativeEquiv hd u0 v tv uv hc hl

/-- For a holomorphic group homomorphism, a two-sided inverse germ
continuous at the identity forces an invertible complex differential. -/
theorem equivDifferentialOfLocalInverse
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace E P] [LieGroup 𝓘(ℂ,E) ⊤ P]
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [ChartedSpace F Q] [LieGroup 𝓘(ℂ,F) ⊤ Q]
    (f : P →* Q) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f)
    (r : Q → P) (tr : Tendsto r (𝓝 1) (𝓝 1))
    (rf : ∀ᶠ x in 𝓝 1, r (f x) = x)
    (fr : ∀ᶠ y in 𝓝 1, f (r y) = y) :
    ∃ L : E ≃L[ℂ] F, (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f (1 : P) : E →L[ℂ] F) =
      (L : E →L[ℂ] F) := by
  let e := chartAt E (1 : P)
  let d := chartAt F (1 : Q)
  let k : E → F := fun x => d (f (e.symm x))
  have hk : ContDiffAt ℂ ⊤ k (e 1) := by
    have h := (contMDiffAt_iff.mp (hf (1 : P))).2
    change ContDiffWithinAt ℂ ⊤
      (fun x : E => chartAt F (f 1) (f (e.symm x)))
      (Set.range (id : E → E)) (e 1) at h
    rw [map_one,Set.range_id,contDiffWithinAt_univ] at h
    exact h
  let D := fderiv ℂ k (e 1)
  have hd : HasFDerivAt k D (e 1) := (hk.differentiableAt (by simp)).hasFDerivAt
  have hn : HasFDerivAt
      (fun x => (originChart F Q).read (f ((originChart E P).pt x))) D 0 := by
    have hl : HasFDerivAt (fun x : E => x + e 1) (ContinuousLinearMap.id ℂ E) 0 :=
      (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).add_const (e 1)
    have hd' : HasFDerivAt k D ((0 : E) + e 1) := by
      rw [zero_add]
      exact hd
    have h := (hd'.comp 0 hl).sub_const (d 1)
    have he : D.comp (ContinuousLinearMap.id ℂ E) = D :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [he] at h
    exact h
  have tf : Tendsto f (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using hf.continuous.tendsto (1 : P)
  obtain ⟨L,hL⟩ := coordinateEquiv (originChart E P) (originChart F Q)
    (smoothOriginMul E P) (smoothOriginMul F Q) f tf r tr rf fr hn
  have hm : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) f (1 : P) D := by
    refine ⟨hf.continuous.continuousAt,?_⟩
    change HasFDerivWithinAt (fun x : E => chartAt F (f 1) (f (e.symm x)))
      D (Set.range (id : E → E)) (e 1)
    rw [map_one]
    exact hd.hasFDerivWithinAt
  exact ⟨L,hm.mfderiv.trans hL⟩

/-- The inverse transition from the prescribed complex atlas to smooth
identity coordinates is analytic when the forward transition is analytic.
The differential estimate is applied to the identity homomorphism. -/
theorem holomorphicInverseTransition
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace F P] [LieGroup 𝓘(ℂ,F) ⊤ P]
    (a : IdentityChart P E) (hm : ContDiffAt ℂ ∞ a.mulC 0)
    (h : ContDiffAt ℂ ⊤ (fun v => chartAt F (1 : P) (a.pt v)) 0) :
    ContDiffAt ℂ ⊤ (fun y => a.read ((chartAt F (1 : P)).symm y))
      (chartAt F (1 : P) 1) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let e := chartAt F (1 : P)
  let k : E → F := fun v => e (a.pt v)
  have hk : ContDiffAt ℂ ⊤ k 0 := h
  have hd : HasFDerivAt k (fderiv ℂ k 0) 0 :=
    (hk.differentiableAt (by simp)).hasFDerivAt
  have hsub : HasFDerivAt
      (fun v => (originChart F P).read ((MonoidHom.id P) (a.pt v)))
      (fderiv ℂ k 0) 0 := hd.sub_const (e 1)
  obtain ⟨L,hL⟩ := coordinateEquiv a (originChart F P) hm (smoothOriginMul F P)
    (MonoidHom.id P) tendsto_id id tendsto_id
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) hsub
  have hd' : HasFDerivAt k (L : E →L[ℂ] F) 0 := by
    rw [← hL]
    exact hd
  let b := hk.toOpenPartialHomeomorph k hd' (by simp)
  have hb : ContDiffAt ℂ ⊤ b.symm (k 0) := hk.to_localInverse hd' (by simp)
  have hb0 : b.symm (k 0) = 0 := hk.localInverse_apply_image hd' (by simp)
  have ht : k 0 ∈ b.target :=
    hk.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have tb : Tendsto b.symm (𝓝 (k 0)) (𝓝 0) := by
    have h' := hb.continuousAt.tendsto
    rw [hb0] at h'
    exact h'
  have hleft : ∀ᶠ v in 𝓝 (0 : E), a.read (e.symm (k v)) = v := by
    have he : (1 : P) ∈ e.source := mem_chart_source F _
    filter_upwards [a.toOne (e.open_source.mem_nhds he),a.read_pt] with v hv hr
    change a.pt v ∈ e.source at hv
    change a.read (e.symm (e (a.pt v))) = v
    rw [e.left_inv hv,hr]
  have heq : (fun y => a.read (e.symm y)) =ᶠ[𝓝 (k 0)] b.symm := by
    filter_upwards [b.open_target.mem_nhds ht,tb.eventually hleft] with y hy hy'
    have he : k (b.symm y) = y := b.right_inv hy
    rw [he] at hy'
    exact hy'
  have hc : ContDiffAt ℂ ⊤ (fun y => a.read (e.symm y)) (k 0) :=
    hb.congr_of_eventuallyEq heq
  have hzero : k 0 = e 1 := congrArg (fun x : P => e x) a.pt_zero
  rw [hzero] at hc
  exact hc

end ComplexFiberBundle.Algebra.LieGroups

end