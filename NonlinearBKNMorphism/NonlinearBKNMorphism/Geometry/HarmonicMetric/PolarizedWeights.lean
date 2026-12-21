import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts

/-!
# Gluing relative metrics on a polarized family

We use the angular normalization of the line metric in the first paper.
A weight w means squared frame length exp(-2πw). A partition pulled
back from the base is constant on every fiber, so averaging such weights
preserves their common fiberwise curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Coupling.Global Subfibrations
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ}

private theorem curvature_scale {f : Coord n → ℝ} {x : Coord n}
    (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) (v w : Coord n) :
    curvature (a • f) x v w = a * curvature f x v w := by
  have h : fderiv ℝ (a • f) =ᶠ[𝓝 x] a • fderiv ℝ f := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt one_ne_zero) a
  have h' := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [curvature,h.fderiv_eq,curvature]
  erw [fderiv_const_smul h']
  simp only [smul_apply,smul_eq_mul]
  ring

private theorem curvature_sum {ι : Type*} {x : Coord n} (t : Finset ι)
    (f : ι → Coord n → ℝ) (h : ∀ i ∈ t, ContDiffAt ℝ ∞ (f i) x)
    (v w : Coord n) :
    curvature (∑ i ∈ t, f i) x v w = ∑ i ∈ t, curvature (f i) x v w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [curvature]
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, ContDiffAt ℝ ∞ (f j) x := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hs : ContDiffAt ℝ ∞ (∑ j ∈ t, f j) x := by
      rw [show (∑ j ∈ t, f j) = fun y => ∑ j ∈ t, f j y from funext fun _ => Finset.sum_apply ..]
      exact ContDiffAt.sum ht
    rw [Finset.sum_insert hi,Finset.sum_insert hi,curvature_add (h i (by simp)) hs,ih ht]

variable {A B X S : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [TopologicalSpace X] [ChartedSpace A X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    {π : X → S} {Q : Bochner.Line.Atlas A X}

/-- Relative Hermitian weights in the holomorphic frames of Q. -/
structure Weight (Q : Bochner.Line.Atlas A X) (U : Set X) where
  w : X → X → ℝ
  smooth : ∀ i x, x ∈ U → x ∈ Q.U i → ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (w i) x
  change : ∀ i j x, x ∈ U → x ∈ Q.U i → x ∈ Q.U j →
    w i x = w j x + height (Q.g i j x)

namespace Weight

variable {ι : Type*} {U : ι → Set S} (W : ∀ a, Weight Q (π ⁻¹' U a))
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,B) S Set.univ) (hρ : ρ.IsSubordinate U)
    (hπ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ π)

def average (i x : X) : ℝ := ∑ a ∈ ρ.finsupport (π x), ρ a (π x) * (W a).w i x

include hρ hπ in
theorem average_smooth {i x : X} (h : x ∈ Q.U i) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (average W ρ i) x := by
  let t := ρ.fintsupport (π x)
  have he : average W ρ i =ᶠ[𝓝 x] fun y => ∑ a ∈ t, ρ a (π y) * (W a).w i y := by
    filter_upwards [(hπ x).continuousAt.eventually
      (ρ.eventually_finsupport_subset (π x))] with y hy
    apply Finset.sum_subset hy
    intro a _ ha
    rw [SmoothPartitionOfUnity.mem_finsupport,Function.mem_support] at ha
    rw [not_ne_iff.mp ha,zero_mul]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ he
  apply ContMDiffAt.sum
  intro a ha
  exact (((ρ a).contMDiff _).comp x (hπ x)).mul
    ((W a).smooth i x (hρ a ((ρ.mem_fintsupport_iff _ _).mp ha)) h)

include hρ in
theorem average_change {i j x : X} (hi : x ∈ Q.U i) (hj : x ∈ Q.U j) :
    average W ρ i x = average W ρ j x + height (Q.g i j x) := by
  have h (a) (ha : a ∈ ρ.finsupport (π x)) : (W a).w i x =
      (W a).w j x + height (Q.g i j x) :=
    (W a).change i j x (hρ a ((ρ.mem_fintsupport_iff _ _).mp
      (ρ.finsupport_subset_fintsupport _ ha))) hi hj
  unfold average
  rw [Finset.sum_congr rfl (fun a ha => congrArg (ρ a (π x) * ·) (h a ha))]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    ρ.sum_finsupport _ (Set.mem_univ _),one_mul]

/-- The global metric on precisely the same holomorphic line. -/
def glued : Bochner.Line.Atlas A X where
  U := Q.U
  opened := Q.opened
  center := Q.center
  g := Q.g
  reg := Q.reg
  diag := Q.diag
  cocycle := Q.cocycle
  h i x := Real.exp (-2 * Real.pi * average W ρ i x)
  pos _ _ _ := Real.exp_pos _
  smooth i x hi := by
    have h : ContDiff ℝ ∞ (fun a : ℝ => Real.exp (-2 * Real.pi * a)) :=
      (contDiff_const.mul contDiff_id).exp
    exact (h.contMDiff _).comp x (average_smooth W ρ hρ hπ hi)
  metric i j x hi hj := by
    have h := lengthSq_change (Q.g_ne hi hj) (average_change W ρ hρ hi hj) 1
    simpa only [lengthSq,mul_one,norm_one,one_pow] using h.symm

include hρ in
theorem vertical_average {p : Coord n → X} {z : Coord n} {s : S}
    (hf : ∀ᶠ y in 𝓝 z, π (p y) = s) (i : X) (v w : Coord n) (b : ℝ)
    (hs : ∀ a, s ∈ U a → ContDiffAt ℝ ∞ ((W a).w i ∘ p) z)
    (hk : ∀ a, s ∈ U a → curvature ((W a).w i ∘ p) z v w = b) :
    curvature (average W ρ i ∘ p) z v w = b := by
  let f := fun a => ρ a s • ((W a).w i ∘ p)
  have he : average W ρ i ∘ p =ᶠ[𝓝 z] ∑ a ∈ ρ.finsupport s, f a := by
    filter_upwards [hf] with y hy
    rw [Function.comp_apply,average,hy,Finset.sum_apply]
    rfl
  have hm (a) (ha : a ∈ ρ.finsupport s) : s ∈ U a :=
    hρ a ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport _ ha))
  have hd (a) (ha : a ∈ ρ.finsupport s) : ContDiffAt ℝ ∞ (f a) z :=
    (hs a (hm a ha)).const_smul (ρ a s)
  rw [curvature_germ he,curvature_sum _ _ hd]
  refine (Finset.sum_congr rfl (g := fun a => ρ a s * b) ?_).trans ?_
  · intro a ha
    exact (curvature_scale (hs a (hm a ha)) _ _ _).trans (congrArg (_ * ·) (hk a (hm a ha)))
  · rw [← Finset.sum_mul,ρ.sum_finsupport s (Set.mem_univ _),one_mul]


variable [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ,A) 1 X]

private theorem chart_formula (L : Bochner.Line.Atlas A X)
    {p : Coord n → X} {z : Coord n} (hp : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,A) ∞ p z)
    (v w : Coord n) :
    val L.c₁ (p z) ![D (Coord n) A p z v,D (Coord n) A p z w] =
      -(4 * Real.pi)⁻¹ * levi (L.logWeight (p z) ∘ p) z ![v,w] := by
  let _ := complexAtlasSmooth A X
  let _ := realAtlasOfComplex A X
  let c := chartAt A (p z)
  have hc : p z ∈ c.source := mem_chart_source _ _
  have he : L.logWeight (p z) ∘ p =ᶠ[𝓝 z] L.weightChart (p z) (p z) ∘ (c ∘ p) := by
    filter_upwards [hp.continuousAt.eventually (c.open_source.eventually_mem hc)] with y hy
    change L.logWeight (p z) (p y) = L.logWeight (p z) (c.symm (c (p y)))
    rw [c.left_inv hy]
  have ht : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ c (p z) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hu : c.symm (c (p z)) ∈ L.U (p z) := by rw [c.left_inv hc]; exact L.center _
  have hh := ddc_local he (L.chart_log _ (c.map_source hc) hu)
    (ht.comp z hp) ((smoothAt_of_complex ht).comp z (smoothAt_of_complex hp))
  have de (v : Coord n) : D (Coord n) A (c ∘ p) z v = D (Coord n) A p z v :=
    (DFunLike.congr_fun (mfderiv_comp z ((smoothAt_of_complex ht).mdifferentiableAt (by simp))
      ((smoothAt_of_complex hp).mdifferentiableAt (by simp))) v).trans
      (Bochner.Line.Atlas.chart_center (B := A) (p z) (D (Coord n) A p z v))
  change levi (L.logWeight (p z) ∘ p) z = _ at hh
  rw [hh,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have ht' : (fun i => D (Coord n) A (c ∘ p) z (![v,w] i)) =
      ![D (Coord n) A p z v,D (Coord n) A p z w] := by
    funext i
    fin_cases i
    · exact de v
    · exact de w
  exact congrArg (fun u => -(4 * Real.pi)⁻¹ * levi (L.weightChart (p z) (p z)) (c (p z)) u)
    ht'.symm

/-- The angular curvature in any vertical holomorphic parameter is
the restriction of the Chern form of the global metric. -/
theorem vertical {p : Coord n → X} {z : Coord n} {s : S}
    (hp : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,A) ∞ p z)
    (hf : ∀ᶠ y in 𝓝 z, π (p y) = s) (v w : Coord n) (b : ℝ)
    (hk : ∀ a, s ∈ U a → curvature ((W a).w (p z) ∘ p) z v w = b) :
    val (glued W ρ hρ hπ).c₁ (p z) ![D (Coord n) A p z v,D (Coord n) A p z w] = b := by
  let f := average W ρ (p z) ∘ p
  let a := -2 * Real.pi
  have h : ContDiffAt ℝ ∞ f z := ((average_smooth W ρ hρ hπ (Q.center _)).comp z
    (smoothAt_of_complex hp)).contDiffAt
  have he : (glued W ρ hρ hπ).logWeight (p z) ∘ p = a • f :=
    funext fun t => Real.log_exp _
  have hg : ContDiffAt ℝ ∞ (a • f) z := h.const_smul a
  have hs (j) (hj : s ∈ U j) : ContDiffAt ℝ ∞ ((W j).w (p z) ∘ p) z :=
    (((W j).smooth _ _ (show π (p z) ∈ U j from hf.self_of_nhds.symm ▸ hj)
      (Q.center _)).comp z (smoothAt_of_complex hp)).contDiffAt
  have hc : curvature f z v w = b := vertical_average W ρ hρ hf _ v w b hs hk
  rw [chart_formula _ hp,he,levi_apply hg]
  have he' := curvature_scale h a v w
  rw [hc,curvature] at he'
  unfold a at he' ⊢
  rw [← inv_neg,← div_eq_inv_mul, div_eq_iff (by exact neg_ne_zero.mpr (by positivity) : -(4 * Real.pi) ≠ 0)]
  linarith

end Weight

end NonlinearBKNMorphism.Polarized
