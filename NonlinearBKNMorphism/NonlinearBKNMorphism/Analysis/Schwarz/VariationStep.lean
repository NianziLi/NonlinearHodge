import NonlinearBKNMorphism.Analysis.Schwarz.DistanceSupport
import NonlinearBKNMorphism.Geometry.Mabuchi.StableMinimizingSegments
import Mathlib.Topology.Order.IntermediateValue

/-!
# Composing variations of a minimizing segment

The endpoint family of each variation is prescribed and the starting
family is free. The families then agree identically at the join of
two segments. Cauchy–Schwarz adds their energies with their original
time parameters. Continuous induction avoids differentiating a
minimizing segment at a change of coordinates.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments

namespace NonlinearBKNMorphism.Schwarz

variable {M ι : Type*} [MetricSpace M] [Fintype ι]

/-- Real and imaginary axes in the parameter of a holomorphic variation. -/
def parameter (b : Bool) (t : ℝ) : ℂ := if b then (t : ℂ) * Complex.I else t

@[simp] theorem parameter_zero (b : Bool) : parameter b 0 = 0 := by
  simp [parameter]

theorem parameter_continuous (b : Bool) : Continuous (parameter b) := by
  cases b
  · change Continuous (fun t : ℝ => (t:ℂ))
    fun_prop
  · change Continuous (fun t : ℝ => (t:ℂ) * Complex.I)
    fun_prop

/-- An admissible family at time b can be continued back to time a.
The scalar A bounds the trace per unit time. -/
def VariationStep (P : ℝ → M → (ι → ℂ → M) → Prop)
    (D A a b : ℝ) (p q : M) : Prop :=
  ∀ Z, P b q Z → ∃ Y, P a p Y ∧ ∃ F : ι × Bool → ℝ → ℝ,
    (∀ i, F i 0 = (b-a) * D ^ 2 ∧ ContDiffAt ℝ 2 (F i) 0 ∧
      ∀ᶠ t in 𝓝 0, dist (Y i.1 (parameter i.2 t)) (Z i.1 (parameter i.2 t)) ^ 2 ≤
        (b-a) * F i t) ∧
    ∑ i, deriv (deriv (F i)) 0 ≤ (b-a) * A

private theorem segment_add {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    {p q r : M} (hp : dist p q ^ 2 ≤ u * x) (hq : dist q r ^ 2 ≤ v * y) :
    dist p r ^ 2 ≤ (u+v) * (x+y) := by
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle p q r) 2).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  linarith [sq_nonneg (v * dist p q - u * dist q r),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ v * (u+v) by positivity),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ u * (u+v) by positivity)]

private theorem second_add {u v : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u 0)
    (hv : ContDiffAt ℝ 2 v 0) :
    deriv (deriv (fun t => u t + v t)) 0 = deriv (deriv u) 0 + deriv (deriv v) 0 := by
  have h : deriv (fun t => u t + v t) =ᶠ[𝓝 0] fun t => deriv u t + deriv v t := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with t ht hs
    exact ((ht.differentiableAt (by simp)).hasDerivAt.add
      (hs.differentiableAt (by simp)).hasDerivAt).deriv
  have du := (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dv := (hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact h.deriv_eq.trans (du.hasDerivAt.add dv.hasDerivAt).deriv

/-- Adjacent energy estimates give the estimate on their union. -/
theorem VariationStep.trans {P : ℝ → M → (ι → ℂ → M) → Prop} {a b c D A : ℝ}
    {p q r : M} (h : VariationStep P D A a b p q) (k : VariationStep P D A b c q r)
    (hab : a < b) (hbc : b < c) : VariationStep P D A a c p r := by
  intro Z hZ
  obtain ⟨Y,hY,G,hG,hg⟩ := k Z hZ
  obtain ⟨X,hX,F,hF,hf⟩ := h Y hY
  refine ⟨X,hX,fun i t => F i t + G i t,?_,?_⟩
  · intro i
    refine ⟨?_,(hF i).2.1.add (hG i).2.1,?_⟩
    · change F i 0 + G i 0 = _
      rw [(hF i).1,(hG i).1]
      ring
    · filter_upwards [(hF i).2.2,(hG i).2.2] with t ht hu
      have hsum := segment_add (sub_pos.mpr hab) (sub_pos.mpr hbc) ht hu
      rwa [show b-a+(c-b)=c-a by ring] at hsum
  · simp_rw [fun i => second_add (hF i).2.1 (hG i).2.1,Finset.sum_add_distrib]
    linarith

private theorem subinterval_induction (R : ℝ → ℝ → Prop)
    (ht : ∀ a b c, a < b → b < c → R a b → R b c → R a c)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 x,
      y ∈ Icc (0:ℝ) 1 → (x < y → R x y) ∧ (y < x → R y x)) :
    R 0 1 := by
  let S := {x : ℝ | x = 0 ∨ R 0 x}
  have extend {x y : ℝ} (hx : x ∈ S) (hn : 0 ≤ x) (hxy : x < y) (h : R x y) : y ∈ S := by
    right
    rcases hx with rfl | hx
    · exact h
    · rcases hn.eq_or_lt with rfl | hlt
      · exact h
      · exact ht _ _ _ hlt hxy hx h
  have hm : (1 : ℝ) ∈ S := by
    refine mem_of_csSup_mem_of_forall_exists_gt ?_ (Or.inl rfl) zero_le_one ?_
    · let T := S ∩ Icc (0:ℝ) 1
      have h0 : T.Nonempty := ⟨0,Or.inl rfl,left_mem_Icc.mpr zero_le_one⟩
      have hb : BddAbove T := bddAbove_Icc.mono inter_subset_right
      have he : sSup T ∈ closure T := csSup_mem_closure h0 hb
      have hx : sSup T ∈ Icc (0:ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc he
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff_frequently.mp he |>.and_eventually (hl _ hx)
        |>.exists
      rcases (le_csSup hb hy).eq_or_lt with hyx | hyx
      · exact hyx ▸ hy.1
      · exact extend hy.1 hy.2.1 hyx ((hy' hy.2).2 hyx)
    · rintro x ⟨hx,hx₀,hx₁⟩
      have hh : ∀ᶠ y in 𝓝[>] x, y ∈ Iio 1 :=
        (show ∀ᶠ y in 𝓝 x, y ∈ Iio 1 from Iio_mem_nhds hx₁).filter_mono nhdsWithin_le_nhds
      have hlx : ∀ᶠ y in 𝓝[>] x, y ∈ Ioi x := self_mem_nhdsWithin
      obtain ⟨y,⟨hy,hyx⟩,hy'⟩ := ((hlx.and hh).and
        ((hl x ⟨hx₀,hx₁.le⟩).filter_mono nhdsWithin_le_nhds)).exists
      have hxy : x < y := hy
      have hyy : y < 1 := hyx
      exact ⟨y,extend hx hx₀ hxy ((hy' ⟨hx₀.trans hxy.le,hyy.le⟩).1 hxy),hxy,hyy.le⟩
  exact Or.resolve_left hm one_ne_zero

/-- A bound for all sufficiently short segments near each point. The
normal chart can be based at either endpoint of a time interval. -/
def LocalVariation (P : ℝ → M → (ι → ℂ → M) → Prop) (A : ℝ) : Prop :=
  ∀ x : M, ∀ᶠ y in 𝓝 x, ∀ a b D : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 ≤ D → D ≤ 1 →
    dist x y = (b-a) * D →
    VariationStep P D A a b x y ∧ VariationStep P D A a b y x

theorem LocalVariation.global {P : ℝ → M → (ι → ℂ → M) → Prop} {A : ℝ}
    (h : LocalVariation P A) {p q : M} {c : unitInterval → M}
    (hc : IsMinimizingSegment dist p q c) (hd : dist p q ≤ 1) :
    VariationStep P (dist p q) A 0 1 p q := by
  let π := Set.projIcc (0:ℝ) 1 zero_le_one
  let γ : ℝ → M := c ∘ π
  have hγ : Continuous γ := by
    have hl : LipschitzWith ⟨dist p q,dist_nonneg⟩ c := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [hc.2.2]
      exact (mul_comm _ _).le
    exact hl.continuous.comp (by unfold π; fun_prop)
  have hdist (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      dist (γ a) (γ b) = |a-b| * dist p q := by
    simp only [γ,Function.comp_apply,hc.2.2,π,projIcc_of_mem _ ha,projIcc_of_mem _ hb,
      Subtype.dist_eq,Real.dist_eq]
  have h0 : γ 0 = p := by
    change c (Set.projIcc (0:ℝ) 1 zero_le_one 0) = p
    rw [projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    exact hc.1
  have h1 : γ 1 = q := by
    change c (Set.projIcc (0:ℝ) 1 zero_le_one 1) = q
    rw [projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]
    exact hc.2.1
  suffices hh : VariationStep P (dist p q) A 0 1 (γ 0) (γ 1) by rwa [h0,h1] at hh
  refine subinterval_induction
    (fun a b => VariationStep P (dist p q) A a b (γ a) (γ b))
    (fun _ _ _ hu hv H K => H.trans K hu hv) ?_
  intro x hx
  filter_upwards [(hγ.tendsto x).eventually (h (γ x))] with y hy
  intro hy'
  constructor
  · intro hxy
    have e := hdist x y hx hy'
    rw [abs_of_neg (sub_neg.mpr hxy),neg_sub] at e
    exact (hy x y _ hx.1 hxy hy'.2 dist_nonneg hd e).1
  · intro hyx
    have e := hdist x y hx hy'
    rw [abs_of_pos (sub_pos.mpr hyx)] at e
    exact (hy y x _ hy'.1 hyx hx.2 dist_nonneg hd e).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]

def centerAxes (B : M → Module.Basis ι ℂ E) (q : M) (i : ι) (z : ℂ) : M :=
  (chartAt E q).symm (chartAt E q q + z • B q i)

omit [Fintype ι] in
theorem centerAxes_parameter (B : M → Module.Basis ι ℂ E) (q : M) (i : ι × Bool)
    (t : ℝ) : centerAxes B q i.1 (parameter i.2 t) = axis B q i t := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [centerAxes,axis,parameter,chartLine,mul_smul]

/-- Local comparisons imply the upper trace bound for every pair at
distance at most one, including pairs in the cut locus. -/
theorem distanceTrace_of_variation (B : M → Module.Basis ι ℂ E)
    (hm : ∀ p q : M, ∃ c, IsMinimizingSegment dist p q c)
    {P : ℝ → M → (ι → ℂ → M) → Prop} {A : ℝ}
    (h : LocalVariation P A)
    (hstart : ∀ p Y, P 0 p Y → ∀ i, ∀ᶠ z in 𝓝 0, Y i z = p)
    (hend : ∀ q, P 1 q (centerAxes B q)) :
    DistanceTraceBound B A := by
  intro p q hd
  obtain ⟨c,hc⟩ := hm p q
  obtain ⟨Y,hY,F,hF,hA⟩ := h.global hc hd _ (hend q)
  refine ⟨F,fun i => ⟨by simpa using (hF i).1,(hF i).2.1,?_⟩,by simpa using hA⟩
  have hv : Tendsto (parameter i.2) (𝓝 0) (𝓝 0) := by
    simpa only [parameter_zero] using (parameter_continuous i.2).tendsto 0
  filter_upwards [(hF i).2.2,hv.eventually (hstart p Y hY i.1)] with t ht hy
  simpa only [hy,centerAxes_parameter,sub_zero,one_mul] using ht

end NonlinearBKNMorphism.Schwarz

