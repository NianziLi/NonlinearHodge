import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionRoot
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionClosed
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionCover
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionSource

import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionLocal
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionChange

/-!
# The projected bivector density of a compact submersion

Each base chart uses its own finite family of relative charts. The
formula for scalar tests implies the transition law on overlaps.
Complex linearity and surjectivity give positivity without any regular
choice of a unitary frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Filter Set Coupling.Global SubmersionClosed FiberBlocks
open scoped Manifold ContDiff Topology

namespace SubmersionProjection

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {σ : Measure S}
    {n : ℕ} {f : X → S} {A : VolumeAtlas σ τ}
    {U W : X → Fin n → B × V}

def pairing (A : VolumeAtlas σ τ) (f : X → S) (U W : X → Fin n → B × V)
    (i : Fin A.count) (Q : B →L[ℝ] B →L[ℝ] ℝ) (x : X) : ℝ :=
  ∑ r, (Q (projected A f U i x r) (projected A f W i x r) -
    Q (projected A f W i x r) (projected A f U i x r))

omit [MeasurableSpace V] [MeasurableSpace X] in
theorem expand (Q : B →L[ℝ] B →L[ℝ] ℝ) (i : Fin A.count) (x : X) :
    pairing A f U W i Q x =
      ∑ p : Fin A.dim × Fin A.dim, Q (A.basis p.1) (A.basis p.2) * coef A f U W i p.1 p.2 x := by
  have he (u v : B) : Q u v = ∑ p : Fin A.dim × Fin A.dim,
      Q (A.basis p.1) (A.basis p.2) * (A.basis.repr u p.1 * A.basis.repr v p.2) := by
    have h := congrArg₂ (fun a b => Q a b) (A.basis.sum_repr u) (A.basis.sum_repr v)
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at h
    rw [Fintype.sum_prod_type,← h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [pairing,coef,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin A.dim × Fin A.dim))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [he,he (projected A f W i x r),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

variable (P : ∀ i, SubmersionAtlas μ τ ν f (A.patch i).chart)
    (hs : ∀ i Q, (P i).Smooth (pairing A f U W i Q))

def column (U W : X → Fin n → B × V) (i : Fin A.count) (j l : Fin A.dim) :=
  (P i).push (coef A f U W i j l)

include hs

theorem coef_smooth [FiniteDimensional ℝ B] (i : Fin A.count) (j l : Fin A.dim) :
    (P i).Smooth (coef A f U W i j l) :=
  hs i ((A.basis.coord j).toContinuousLinearMap.smulRight (A.basis.coord l).toContinuousLinearMap)

variable [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ B]

theorem contract (i : Fin A.count) (b : B) (Q : B →L[ℝ] B →L[ℝ] ℝ) :
    (P i).push (pairing A f U W i Q) b =
      ∑ j, ∑ l, column P U W i j l b * Q (A.basis j) (A.basis l) := by
  rw [funext (expand (A := A) (f := f) (U := U) (W := W) Q i),
      SubmersionAtlas.push_sum (fun p : Fin A.dim × Fin A.dim => coef_smooth P hs i p.1 p.2),
      Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

omit hs

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

omit [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ B] in
include hf in
theorem project (i : Fin A.count) (x : X) (hx : f x ∈ (A.patch i).chart.source)
    (v : B × V) : D (B × V) B ((A.patch i).chart ∘ f) x v =
      D B B (A.patch i).chart (f x) (D (B × V) B f x v) := by
  exact DFunLike.congr_fun (mfderiv_comp x (A.chart_diff i _ hx)
    ((hf x).mdifferentiableAt (by simp))) v

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    (surj : Function.Surjective f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (spans : ∀ x, Submodule.span ℝ (range (U x) ∪ range (W x)) = ⊤)
    (complex : ∀ x r, D (B × V) B f x (W x r) = Complex.I • D (B × V) B f x (U x r))

omit [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ B] in
theorem square (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (u : B) :
    chartJ A i s (chartJ A i s u) = -u := by
  change D B B (A.patch i).chart s
    (Complex.I • D B B (A.patch i).chart.symm ((A.patch i).chart s) (chartJ A i s u)) = _
  rw [chartJ_inverse i s hi, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, Graphs.GraphVolume.forward_chart A i s hi]

omit [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ B] in
include hf complex in
theorem rotate (i : Fin A.count) (x : X) (hx : f x ∈ (A.patch i).chart.source) (r : Fin n) :
    chartJ A i (f x) (projected A f U i x r) = projected A f W i x r := by
  rw [projected,projected,project hf i x hx,project hf i x hx,complex x r]
  simp only [chartJ,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,Graphs.GraphVolume.reverse_chart A i (f x) hx]

omit [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
include hf onto spans in
theorem project_span (i : Fin A.count) (x : X) (hx : f x ∈ (A.patch i).chart.source) :
    Submodule.span ℝ (range (projected A f U i x) ∪ range (projected A f W i x)) = ⊤ := by
  let L := (D (B × V) B ((A.patch i).chart ∘ f) x).toLinearMap
  have hL : Function.Surjective L := by
    intro b
    obtain ⟨v,hv⟩ := onto x (D B B (A.patch i).chart.symm ((A.patch i).chart (f x)) b)
    refine ⟨v,?_⟩
    change D (B × V) B ((A.patch i).chart ∘ f) x v = _
    rw [project hf i x hx,hv,Graphs.GraphVolume.forward_chart A i _ hx]
  have he := congrArg (Submodule.map L) (spans x)
  rw [Submodule.map_span, image_union, ← range_comp, ← range_comp,
    Submodule.map_top, LinearMap.range_eq_top.mpr hL] at he
  exact he

include hs hf complex

private theorem invariant (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (Q : B →L[ℝ] B →L[ℝ] ℝ) :
    let J := chartJ A i s
    (∑ j, ∑ l, column P U W i j l ((A.patch i).chart s) * Q (J (A.basis j)) (J (A.basis l))) =
      ∑ j, ∑ l, column P U W i j l ((A.patch i).chart s) * Q (A.basis j) (A.basis l) := by
  intro J
  have he := contract P hs i ((A.patch i).chart s) (Q.bilinearComp J J)
  simp only [ContinuousLinearMap.bilinearComp_apply] at he
  rw [← he,← contract P hs]
  apply SubmersionAtlas.push_congr _ ((A.patch i).chart.map_source hi)
  intro x hx
  rw [(A.patch i).chart.left_inv hi] at hx
  refine Finset.sum_congr rfl (fun r _ => ?_)
  let u := projected A f U i x r
  let v := projected A f W i x r
  have e : J u = v := by
    unfold J
    rw [← hx]
    exact rotate hf complex i x (by rwa [hx]) r
  have e' : J v = -u := by rw [← e]; exact square i s hi _
  change Q (J u) (J v) - Q (J v) (J u) = Q u v - Q v u
  rw [e',e,map_neg,map_neg,neg_apply]
  ring

omit hf complex [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem skew (i : Fin A.count) (b : B) (Q : B →L[ℝ] B →L[ℝ] ℝ) :
    (∑ j, ∑ l, column P U W i j l b * Q (A.basis l) (A.basis j)) =
      -(∑ j, ∑ l, column P U W i j l b * Q (A.basis j) (A.basis l)) := by
  have he := contract P hs i b Q.flip
  simp only [ContinuousLinearMap.flip_apply] at he
  rw [← he,← contract P hs]
  have e : pairing A f U W i Q.flip = -pairing A f U W i Q := by
    funext x
    simp only [pairing, ContinuousLinearMap.flip_apply, Pi.neg_apply,← Finset.sum_neg_distrib,neg_sub]
  rw [e]
  simp only [SubmersionAtlas.push,SubmersionAtlas.total,SubmersionAtlas.localDensity,
    SubmersionAtlas.ratio,Pi.neg_apply,neg_div,mul_neg,Finset.sum_neg_distrib,integral_neg]

include onto spans surj

private theorem positive (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (c : B →L[ℝ] ℝ) (hc : c ≠ 0) :
    0 < ∑ j, ∑ l, column P U W i j l ((A.patch i).chart s) *
      (c (A.basis j) * -c (chartJ A i s (A.basis l))) := by
  let J := chartJ A i s
  let Q := c.smulRight (-(c.comp J))
  have e := contract P hs i ((A.patch i).chart s) Q
  change 0 < ∑ j, ∑ l, column P U W i j l ((A.patch i).chart s) * Q (A.basis j) (A.basis l)
  rw [← e]
  apply SubmersionAtlas.push_pos (hs i Q) surj _ ((A.patch i).chart.map_source hi)
  intro x hx
  rw [(A.patch i).chart.left_inv hi] at hx
  let u := projected A f U i x
  let v := projected A f W i x
  have h (r) : Q (u r) (v r) - Q (v r) (u r) = c (u r) ^ 2 + c (v r) ^ 2 := by
    have he : J (u r) = v r := by
      unfold J
      rw [← hx]
      exact rotate hf complex i x (by rwa [hx]) r
    have he' : J (v r) = -u r := by rw [← he];exact square i s hi _
    change c (u r) * -c (J (v r)) - c (v r) * -c (J (u r)) = _
    rw [he',he,map_neg]
    ring
  change 0 < ∑ r, (Q (u r) (v r) - Q (v r) (u r))
  simp_rw [h]
  have nn (r : Fin n) : 0 ≤ c (u r) ^ 2 + c (v r) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun r _ => nn r))
  intro hz
  have each (r) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => nn r)).mp hz.symm r (Finset.mem_univ _)
  have zero (r) : c (u r) = 0 ∧ c (v r) = 0 := by
    have hr := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp (each r)
    exact ⟨sq_eq_zero_iff.mp hr.1,sq_eq_zero_iff.mp hr.2⟩
  have top : (⊤ : Submodule ℝ B) ≤ LinearMap.ker c.toLinearMap := by
    rw [← project_span (A := A) hf onto spans i x (by rwa [hx]),Submodule.span_le]
    rintro _ (⟨r,rfl⟩ | ⟨r,rfl⟩)
    · exact (zero r).1
    · exact (zero r).2
  exact hc (ContinuousLinearMap.ext fun t => top (Submodule.mem_top (x := t)))

omit hs hf complex onto spans surj

variable [BorelSpace B] [τ.IsAddHaarMeasure] (hA : A.Regular)

include hA in
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B] [BorelSpace B]
    [τ.IsAddHaarMeasure] in
theorem transition (i j : Fin A.count) :
    ContDiffOn ℝ ∞ ((A.patch j).chart ∘ (A.patch i).chart.symm)
      ((A.patch i).chart.symm.trans (A.patch j).chart).source :=
  contMDiffOn_iff_contDiffOn.mp ((hA.forward j).comp
    ((hA.inverse i).mono inter_subset_left) fun _ hz => hz.2)

include hA in
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem jacobian : A.JacobianLaw :=
  A.jacobianLaw_of_continuous hA.jac (fun i j => (transition hA i j).of_le (by simp))

variable [T2Space S] [CompactSpace S] [σ.IsOpenPosMeasure] [FiniteDimensional ℝ V]

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
include hf hA hs in
theorem change (i j : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (hj : s ∈ (A.patch j).chart.source) (Q : B →L[ℝ] B →L[ℝ] ℝ) :
    let t := A.baseChange i j s hi hj
    A.baseAbsDet t * (∑ k, ∑ l, column P U W j k l ((A.patch j).chart s) *
      Q (A.basis k) (A.basis l)) =
    ∑ k, ∑ l, column P U W i k l ((A.patch i).chart s) *
      Q (t (A.basis k)) (t (A.basis l)) := by
  intro t
  let c := (A.patch i).chart
  let d := (A.patch j).chart
  let M (y : S) := fderiv ℝ (d ∘ c.symm) (c y)
  let a (k : Fin A.dim × Fin A.dim) (y : S) :=
    Q (M y (A.basis k.1)) (M y (A.basis k.2))
  have hc : ContinuousOn M (c.source ∩ d.source) := by
    apply ((transition hA i j).continuousOn_fderiv_of_isOpen
      (c.symm.trans d).open_source (by simp)).comp (c.continuousOn.mono inter_subset_left)
    intro y hy
    exact ⟨c.map_source hy.1,by change c.symm (c y) ∈ d.source; rw [c.left_inv hy.1];exact hy.2⟩
  have ha (k) : ContinuousOn (a k) (c.source ∩ d.source) :=
    (Q.continuous.comp_continuousOn (hc.clm_apply continuousOn_const)).clm_apply
      (hc.clm_apply continuousOn_const)
  have he (x : X) (hx : f x ∈ c.source ∩ d.source) :
      pairing A f U W j Q x =
        ∑ k, a k (f x) * coef A f U W i k.1 k.2 x := by
    have e (v : X → Fin n → B × V) (r : Fin n) :
        projected A f v j x r = M (f x) (projected A f v i x r) := by
      rw [projected,projected,project hf j x hx.2,project hf i x hx.1,
        show M (f x) = _ from (A.baseChange_eq i j _ hx.1 hx.2).symm]
      let L : B ≃L[ℝ] B := A.tangentCoords i (f x) hx.1
      let R : B ≃L[ℝ] B := A.tangentCoords j (f x) hx.2
      change R (D (B × V) B f x (v x r)) = R (L.symm (L (D (B × V) B f x (v x r))))
      rw [L.symm_apply_apply]
    refine Eq.trans ?_ (expand (A := A) (f := f) (U := U) (W := W)
      (Q.bilinearComp (M (f x)) (M (f x))) i x)
    simp only [pairing, e, ContinuousLinearMap.bilinearComp_apply]
  have eq := SubmersionAtlas.push_change A hA
    (fun k : Fin A.dim × Fin A.dim => coef_smooth P hs i k.1 k.2) (hs j Q) a ha he s hi hj
  rw [A.jac_baseChange (jacobian hA) i j _ hi hj,contract P hs,mul_assoc,
    Fintype.sum_prod_type] at eq
  apply mul_left_cancel₀ ((A.patch i).positive s hi).ne'
  rw [eq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold a
  rw [show M s = t.toContinuousLinearMap from (A.baseChange_eq i j _ hi hj).symm]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

variable {T : VolumeAtlas μ (τ.prod ν)}

/-- Assemble the smooth closed positive bivector from a family of
relative coordinate covers. -/
def tensor (P : ∀ i, SubmersionAtlas μ τ ν f (A.patch i).chart)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (surj : Function.Surjective f) (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (spans : ∀ x, Submodule.span ℝ (range (U x) ∪ range (W x)) = ⊤)
    (complex : ∀ x r, D (B × V) B f x (W x r) = Complex.I • D (B × V) B f x (U x r))
    (hA : A.Regular) (g : Balanced T n)
    (hT : T.Regular) (hg : ∀ j k l b, b ∈ (T.patch j).chart.target → ContDiffAt ℝ ∞ (g.D j k l) b)
    (hv : ∀ j x, x ∈ (T.patch j).chart.source → ∀ r,
      g.v j x r = D (B × V) (B × V) (T.patch j).chart x (U x r))
    (hw : ∀ j x, x ∈ (T.patch j).chart.source → ∀ r,
      g.w j x r = D (B × V) (B × V) (T.patch j).chart x (W x r)) : SubmersionTensor A := by
  have h (i Q) : (P i).Smooth (pairing A f U W i Q) :=
    (P i).smooth_test g U W hv hw hT hg Q
  have hd (i j l) : ContDiff ℝ ∞ (column P U W i j l) :=
    SubmersionAtlas.push_smooth (coef_smooth P h i j l)
  exact {
    D := column P U W
    smooth := fun i j l _ _ => (hd i j l).contDiffAt
    closed := fun i l => SubmersionClosed.closed g hT A hA f hf U W hv hw i l
      (fun j => column P U W i j l) (fun j _ _ => (hd i j l).contDiffAt)
      (fun j _ hψ _ ht => SubmersionAtlas.test (coef_smooth P h i j l) _ hψ.continuous ht)
    raw := fun i s hi => {
      D := fun k l => column P U W i k l ((A.patch i).chart s)
      square := square i s hi
      skew := skew P h i _
      invariant := invariant P h hf complex i s hi
      positive := positive P h hf surj onto spans complex i s hi }
    raw_coeff := fun _ _ _ _ _ => rfl
    change := change P h hf hA }

end SubmersionProjection
end NonlinearBKNMorphism.Bochner
