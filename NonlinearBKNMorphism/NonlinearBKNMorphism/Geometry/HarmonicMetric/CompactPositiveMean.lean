import NonlinearBKNMorphism.Geometry.HarmonicMetric.CompactPositiveOpen

/-!
# The curvature of a metric averaged over the base

Along a complex line killed by the differential of the projection, the
first derivatives and the Levi form of a weight from the base vanish.
Consequently no derivatives of the partition of unity appear in the
vertical curvature of the weighted metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.CompactPositive

open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1000000

variable {A B X S : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℂ,A) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local notation "IX" => 𝓘(ℝ,A)
local notation "IS" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,A)
local notation "IB" => 𝓘(ℂ,B)


open private chart_regular from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

omit [FiniteDimensional ℂ A] in
private theorem levi_weight {u w : A → ℝ} {p : A}
    (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p)
    {v : A} (h₁ : fderiv ℝ w p v = 0) (h₂ : fderiv ℝ w p (Complex.I • v) = 0)
    (h₃ : levi w p ![v,Complex.I • v] = 0) :
    levi (w * u) p ![v,Complex.I • v] = w p * levi u p ![v,Complex.I • v] := by
  have he : fderiv ℝ (w * u) =ᶠ[𝓝 p] w • fderiv ℝ u + u • fderiv ℝ w := by
    filter_upwards [(hw.of_le (m := 1) (by simp)).eventually (by simp),
      (hu.of_le (m := 1) (by simp)).eventually (by simp)] with x h k
    exact fderiv_mul h.differentiableAt_one k.differentiableAt_one
  have hd := ((hw.differentiableAt (by simp)).hasFDerivAt.smul
    ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).add
      ((hu.differentiableAt (by simp)).hasFDerivAt.smul
        ((hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  have hprod : ContDiffAt ℝ ∞ (w * u) p := hw.mul hu
  rw [levi_diag hprod,he.fderiv_eq,hd.fderiv,levi_diag hu]
  rw [levi_diag hw] at h₃
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,h₁,h₂]
  linear_combination u p * h₃

local instance : FiniteDimensional ℝ A := Module.Finite.trans (R := ℝ) ℂ A
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold IC ∞ X := complexAtlasSmooth A X
local instance : IsManifold IX ∞ X := realAtlasOfComplex A X
local instance : IsManifold IB ∞ S := complexAtlasSmooth B S
local instance : IsManifold IS ∞ S := realAtlasOfComplex B S

variable (f : X → S) (hf : MDifferentiable 𝓘(ℂ,A) 𝓘(ℂ,B) f)

include hf in
theorem weighted (u : X → ℝ) (hu : ContMDiff IX IR ∞ u)
    (w : S → ℝ) (hw : ContMDiff IS IR ∞ w) (x : X) {v : A} (hv : D A B f x v = 0) :
    val (ddc A ((w ∘ f) * u)) x ![v,Complex.I • v] =
      w (f x) * val (ddc A u) x ![v,Complex.I • v] := by
  let c := chartAt A x
  let d := chartAt B (f x)
  have hc : x ∈ c.source := mem_chart_source _ _
  have hd : f x ∈ d.source := mem_chart_source _ _
  have hr := smooth_of_complex (holomorphic_smooth hf)
  have hf' := (hr x).mdifferentiableAt (by simp)
  have hv' : D A B f x (Complex.I • v) = 0 := by
    have e : D A B f x (Complex.I • v) = Complex.I • D A B f x v :=
      complexJ_mfderiv (hf x) hf' v
    rw [e,hv,smul_zero]
  have hW : ContDiffAt ℝ ∞ ((w ∘ f) ∘ c.symm) (c x) := chart_regular (hw.comp hr) x x hc
  have hU : ContDiffAt ℝ ∞ (u ∘ c.symm) (c x) := chart_regular hu x x hc
  have hv₁ (a : A) (ha : D A B f x a = 0) :
      fderiv ℝ ((w ∘ f) ∘ c.symm) (c x) a = 0 := by
    rw [deriv_inChart (((hw.comp hr) x).mdifferentiableAt (by simp)),
      mfderiv_comp _ ((hw _).mdifferentiableAt (by simp)) hf']
    change D B ℝ w (f x) (D A B f x a) = 0
    rw [ha,map_zero]
  have hg : ContMDiffAt IB IB ∞ d (f x) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
  have hi := smoothAt_of_complex hg
  have he : w ∘ f =ᶠ[𝓝 x] (w ∘ d.symm) ∘ (d ∘ f) := by
    filter_upwards [hf.continuous.continuousAt.eventually (d.open_source.eventually_mem hd)]
      with y hy
    simp only [Function.comp_apply,d.left_inv hy]
  have h := ddc_local he (chart_regular hw (f x) (f x) hd)
    (hg.comp x (holomorphic_smooth hf x)) (hi.comp x (hr x))
  have hv₂ (a : A) (ha : D A B f x a = 0) : D A B (d ∘ f) x a = 0 := by
    refine (DFunLike.congr_fun (mfderiv_comp _ (hi.mdifferentiableAt (by simp)) hf') a).trans ?_
    change D B B d (f x) (D A B f x a) = 0
    rw [ha,map_zero]
  have hzero : levi ((w ∘ f) ∘ c.symm) (c x) ![v,Complex.I • v] = 0 := by
    change (show A [⋀^Fin 2]→L[ℝ] ℝ from ddc A (w ∘ f) x) ![v,Complex.I • v] = 0
    rw [h,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change levi (w ∘ d.symm) (d (f x)) (fun i => D A B (d ∘ f) x (![v,Complex.I • v] i)) = 0
    have hz : (fun i => D A B (d ∘ f) x (![v,Complex.I • v] i)) = ![(0 : B),0] := by
      funext i
      fin_cases i
      · exact hv₂ _ hv
      · exact hv₂ _ hv'
    rw [hz]
    exact (levi (w ∘ d.symm) _).map_coord_zero 0 rfl
  have a := levi_weight hU hW (hv₁ _ hv) (hv₁ _ hv') hzero
  rw [show ((w ∘ f) ∘ c.symm) (c x) = w (f x) by simp only [Function.comp_apply,c.left_inv hc]] at a
  exact a

private theorem ddc_finite {ι : Type} (g : ι → X → ℝ) (hg : ∀ i, ContMDiff IX IR ∞ (g i))
    (T : Finset ι) (x : X) (v : A) :
    val (ddc A (fun y => ∑ i ∈ T, g i y)) x ![v,Complex.I • v] =
      ∑ i ∈ T, val (ddc A (g i)) x ![v,Complex.I • v] := by
  classical
  let c := chartAt A x
  have hx : x ∈ c.source := mem_chart_source _ _
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change levi (fun _ : A => (0 : ℝ)) (c x) ![v,Complex.I • v] = 0
    rw [levi_diag contDiffAt_const]
    simp
  | @insert i T hi ih =>
    let G := fun y => ∑ j ∈ T, g j y
    have hG : ContMDiff IX IR ∞ G := fun y => ContMDiffAt.sum fun j _ => hg j y
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact levi_sum (chart_regular (hg i) x x hx) (chart_regular hG x x hx) v _

variable (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S univ)
  (u : S → X → ℝ) (hu : ∀ s, ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (u s))

def patched (x : X) := ∑ i ∈ ρ.finsupport (f x), ρ i (f x) * u i x

include hu hf in
theorem patched_smooth : ContMDiff IX IR ∞ (patched f ρ u) := by
  intro x
  have hr := smooth_of_complex (holomorphic_smooth hf)
  have h : ContMDiffAt IX IR ∞
      (fun z => ∑ i ∈ ρ.fintsupport (f x), ρ i (f z) * u i z) x := by
    apply ContMDiffAt.sum
    intro i _
    exact (((ρ i).contMDiff _).comp x (hr x)).mul (hu i x)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hr x).continuousAt.eventually (ρ.eventually_fintsupport_subset (f x))]
    with y hy
  apply Finset.sum_subset ((ρ.finsupport_subset_fintsupport (f y)).trans hy)
  intro i _ hi
  have hz : ρ i (f y) = 0 := by
    by_contra hn
    exact hi ((ρ.mem_finsupport (f y)).mpr hn)
  rw [hz,zero_mul]

include hu hf in
theorem curvature_sum (L : Bochner.Line.Atlas A X) (x : X) {v : A} (hv : D A B f x v = 0) :
    val (scale L (patched f ρ u) (patched_smooth f hf ρ u hu)).c₁ x ![v,Complex.I • v] =
    ∑ i ∈ ρ.fintsupport (f x), ρ i (f x) *
      val (scale L (u i) (hu i)).c₁ x ![v,Complex.I • v] := by
  let G (i : S) := ((⇑(ρ i)) ∘ f) * u i
  let T := ρ.fintsupport (f x)
  have hg (i : S) : ContMDiff IX IR ∞ (G i) :=
    ((ρ i).contMDiff.comp (smooth_of_complex (holomorphic_smooth hf))).mul (hu i)
  have he : patched f ρ u =ᶠ[𝓝 x] fun y => ∑ i ∈ T, G i y := by
    filter_upwards [hf.continuous.continuousAt.eventually (ρ.eventually_fintsupport_subset (f x))]
      with y hy
    apply Finset.sum_subset ((ρ.finsupport_subset_fintsupport (f y)).trans hy)
    intro i _ hi
    have hz : ρ i (f y) = 0 := by
      by_contra hn
      exact hi ((ρ.mem_finsupport (f y)).mpr hn)
    exact show ρ i (f y) * u i y = 0 by rw [hz,zero_mul]
  let c := chartAt A x
  have hx : x ∈ c.source := mem_chart_source _ _
  have eq : val (ddc A (patched f ρ u)) x = val (ddc A (fun y => ∑ i ∈ T, G i y)) x := by
    have ht := (c.continuousAt_symm (c.map_source hx)).tendsto
    rw [c.left_inv hx] at ht
    exact levi_congr (he.comp_tendsto ht)
  have sum : ∑ i ∈ T, ρ i (f x) = 1 := by
    refine Eq.trans ?_ (ρ.sum_finsupport (f x) (mem_univ _))
    symm
    exact Finset.sum_subset (ρ.finsupport_subset_fintsupport _) fun i _ hi => by
      by_contra hn
      exact hi ((ρ.mem_finsupport (f x)).mpr hn)
  simp_rw [scale_curvature]
  rw [eq,ddc_finite G hg]
  have e (i : S) := weighted f hf (u i) (hu i) (ρ i) (ρ i).contMDiff x hv
  simp_rw [G,e,mul_add,mul_div_assoc']
  rw [Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul,← Finset.sum_div]

end NonlinearBKNMorphism.HarmonicMetric.CompactPositive
