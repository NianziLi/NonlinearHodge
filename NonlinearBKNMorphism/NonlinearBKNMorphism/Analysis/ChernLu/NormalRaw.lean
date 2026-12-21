import NonlinearBKNMorphism.Analysis.ChernLu.NormalCharts

/-!
# Normal holomorphic frames from a positive (1,1)-form

Only pointwise unitary bases are needed. The original chart metric is
smooth because each squared length is a diagonal entry of the pullback
form. A holomorphic gauge normalizes its first derivatives. Its inverse
gives the dual tangent frame for the base estimate.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

section Charts

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

def backD (s : S) (x : B) : B →L[ℂ] B :=
  mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s).symm x

omit [FiniteDimensional ℂ B] in
theorem backD_chart (s t : S) (ht : t ∈ (chartAt B s).source) (v : B) :
    backD s (chartAt B s t) (chartD s t v) = v := by
  let c := chartAt B s
  have he : c.symm ∘ c =ᶠ[𝓝 t] id :=
    (c.open_source.eventually_mem ht).mono fun q hq => c.left_inv hq
  have h := he.mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,B))
  rw [mfderiv_comp _ (symm_hol s (c.map_source ht)) (chart_hol s ht), mfderiv_id] at h
  exact DFunLike.congr_fun h v

omit [FiniteDimensional ℂ B] in
theorem chartD_center (s : S) (v : B) : chartD s s v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℂ,B)) (x := s)) v

theorem backD_real (s : S) (x : B) (hx : x ∈ (chartAt B s).target) (v : B) :
    D B B (chartAt B s).symm x v = backD s x v := by
  let f := (chartAt B s).symm
  have hr : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) f x :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt B s).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := symm_hol s hx
  let g := chartAt B (f x) ∘ f ∘ (chartAt B x).symm
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : B → B)) (chartAt B x x) :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  unfold D backD mfderiv
  rw [ite_eq_left hr, ite_eq_left hc]
  change fderivWithin ℝ g (Set.range (id : B → B)) (chartAt B x x) v =
    fderivWithin ℂ g (Set.range (id : B → B)) (chartAt B x x) v
  rw [Set.range_id, fderivWithin_univ, fderivWithin_univ, (hw.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

def rawMap (s : S) (z : Model B) : Model B →L[ℂ] Model B :=
  let U := unitary Ω hΩ s
  let x := U.symm z
  let t := (chartAt B s).symm x
  (unitary Ω hΩ t).toContinuousLinearMap.comp ((backD s x).comp U.symm.toContinuousLinearMap)

def rawMetric (s : S) (z : Model B) : Model B →L[ℂ] Model B :=
  star (rawMap Ω hΩ s z) * rawMap Ω hΩ s z

theorem rawMap_apply (s t : S) (ht : t ∈ (chartAt B s).source) (v : B) :
    rawMap Ω hΩ s (position Ω hΩ s t) (unitary Ω hΩ s (chartD s t v)) = unitary Ω hΩ t v := by
  simp only [rawMap, position, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    (chartAt B s).left_inv ht, backD_chart s t ht]

theorem rawMetric_center (s : S) : rawMetric Ω hΩ s (position Ω hΩ s s) = 1 := by
  have he : rawMap Ω hΩ s (position Ω hΩ s s) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (unitary Ω hΩ s).surjective v
    have h := rawMap_apply Ω hΩ s s (mem_chart_source B s) w
    rw [chartD_center] at h
    exact h
  rw [rawMetric, he, star_one, one_mul]

theorem rawMetric_star (s : S) (z : Model B) :
    star (rawMetric Ω hΩ s z) = rawMetric Ω hΩ s z := by
  rw [rawMetric, star_mul, star_star]

theorem rawMap_squared (s : S) (v : Model B) :
    ContDiffAt ℝ 2 (fun z => ‖rawMap Ω hΩ s z v‖ ^ 2) (position Ω hΩ s s) := by
  let c := chartAt B s
  let U := unitary Ω hΩ s
  let z := position Ω hΩ s s
  have hx : U.symm z ∈ c.target := by
    change U.symm (U (c s)) ∈ _
    rw [U.symm_apply_apply]
    exact c.map_source (mem_chart_source B s)
  have hp := (regularity_plot hΩ.1 c.open_target (p := c.symm) contMDiffOn_chart_symm).1
  have h := hp.contDiffAt (c.open_target.mem_nhds hx)
  let a := U.symm v
  have hv := (ContinuousAlternatingMap.apply ℝ B ℝ ![a,I • a]).contDiff.contDiffAt.comp _
    (h.comp z (U.symm.contDiff.contDiffAt.restrict_scalars ℝ))
  apply (hv.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [U.symm.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hx)] with w hw
  let x := U.symm w
  change ‖unitary Ω hΩ (c.symm x) (backD s x a)‖ ^ 2 = plot Ω c.symm x ![a,I • a]
  rw [unitary_norm]
  change _ = val Ω (c.symm x) (D B B c.symm x ∘ ![a,I • a])
  congr 1
  funext i
  fin_cases i <;> simp only [Function.comp_apply, c, backD_real s x hw]
  · rfl
  · exact (map_smul (backD s x) I a).symm

theorem rawMap_real (s : S) (v w : Model B) :
    ContDiffAt ℝ 2 (fun z => (inner ℂ (rawMap Ω hΩ s z v) (rawMap Ω hΩ s z w)).re)
      (position Ω hΩ s s) := by
  have h := (((rawMap_squared Ω hΩ s (v+w)).sub (rawMap_squared Ω hΩ s v)).sub
    (rawMap_squared Ω hΩ s w)).div_const 2
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  simp only [map_add, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
  ring

theorem rawMap_complex (s : S) (v w : Model B) :
    ContDiffAt ℝ 2 (fun z => inner ℂ (rawMap Ω hΩ s z v) (rawMap Ω hΩ s z w))
      (position Ω hΩ s s) := by
  have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (rawMap_real Ω hΩ s v w)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (rawMap_real Ω hΩ s (I • v) w)).mul
      (contDiffAt_const (c := I)))
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, map_smul, inner_smul_left,
    Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.re_add_im]

theorem rawMetric_smooth (s : S) :
    ContDiffAt ℝ 2 (rawMetric Ω hΩ s) (position Ω hΩ s s) := by
  let e := stdOrthonormalBasis ℂ (Model B)
  let F := rawMap Ω hΩ s
  let L := fun z => ∑ j, ∑ i, inner ℂ (F z (e i)) (F z (e j)) •
    InnerProductSpace.rankOne ℂ (e i) (e j)
  have he : rawMetric Ω hΩ s = L := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    let A := rawMetric Ω hΩ s z
    have h (i j) : inner ℂ (F z (e i)) (F z (e j)) = e.repr (A (e j)) i := by
      rw [OrthonormalBasis.repr_apply_apply]
      exact (ContinuousLinearMap.adjoint_inner_right (F z) (e i) (F z (e j))).symm
    simp only [L,h,sum_apply,smul_apply,
      InnerProductSpace.rankOne_apply]
    have ht (j) : ∑ i, e.repr (A (e j)) i • inner ℂ (e j) v • e i =
        e.repr v j • A (e j) := by
      simp_rw [smul_comm (_ : ℂ) (inner ℂ (e j) v), ← Finset.smul_sum]
      rw [e.sum_repr, OrthonormalBasis.repr_apply_apply]
    simp only [ht, ← map_smul A, ← map_sum, e.sum_repr]
    rfl
  rw [he]
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro i _
  exact (rawMap_complex Ω hΩ s (e i) (e j)).smul contDiffAt_const

end Charts

end NonlinearBKNMorphism.ChernLu.Normal

