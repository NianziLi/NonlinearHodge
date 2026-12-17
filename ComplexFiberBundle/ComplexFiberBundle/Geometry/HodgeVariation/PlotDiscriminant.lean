import ComplexFiberBundle.Geometry.HodgeVariation.PlotFactorDivision
import ComplexFiberBundle.Geometry.HodgeVariation.PlotFlat
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilDeterminant
import Mathlib.Topology.Instances.Matrix
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {x : E} {F h : E → ℂ}


open NonlinearHodge.PaperGeometry.Weil.Remak

abbrev Jac (f : E → E) (x : E) : ℂ := LinearMap.det (fderiv ℂ f x).toLinearMap

variable {f : E → E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem jac_regular (hs : Function.Surjective (fderiv ℂ f x)) : Jac f x ≠ 0 :=
  fun hz => (LinearMap.range_lt_top_of_det_eq_zero hz).ne (LinearMap.range_eq_top.mpr hs)

theorem adjugate_family (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ A : (E →L[ℂ] E) → (E →L[ℂ] E), Continuous A ∧ ∀ T : E →L[ℂ] E,
      ∀ v, T (A T v) = T.toLinearMap.det • v := by
  let b := Module.finBasis ℂ E
  let n := Fin (Module.finrank ℂ E)
  let φ : (E →L[ℂ] E) ≃ₗ[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b b)
  let ψ := φ.toContinuousLinearEquiv
  refine ⟨fun T => ψ.symm (ψ T).adjugate,
    ψ.symm.continuous.comp ψ.continuous.matrix_adjugate, ?_⟩
  intro T v
  let a := ψ.symm (ψ T).adjugate
  have hA : LinearMap.toMatrix b b a.toLinearMap = (ψ T).adjugate :=
    ψ.apply_symm_apply _
  have ht : T.toLinearMap.comp a.toLinearMap = T.toLinearMap.det • LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b,hA,map_smul,LinearMap.toMatrix_id]
    change ψ T * (ψ T).adjugate = _ • _
    rw [Matrix.mul_adjugate]
    exact congrArg (fun c : ℂ => c • (1 : Matrix n n ℂ)) (LinearMap.det_toMatrix b T.toLinearMap)
  exact LinearMap.congr_fun ht v

theorem jac_hol (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (Jac f) x :=
  by
    have hd : DifferentiableAt ℂ (fderiv ℂ f) x := differentiableAt_jacobian hf
    exact (differentiable_end_det (fderiv ℂ f x)).comp x hd

theorem regular_descent (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z)
    (hreg : Jac f x ≠ 0) (hg : DifferentiableAt ℂ (F ∘ f) x) :
    DifferentiableAt ℂ F (f x) := by
  let e := ((fderiv ℂ f x).toLinearMap.equivOfDetNeZero hreg).toContinuousLinearEquiv
  obtain ⟨u,hu,_,hi,hd⟩ := inverse_chart hf (e := e) hf.self_of_nhds.hasFDerivAt
  have hu' : DifferentiableAt ℂ (F ∘ f) (u (f x)) := by rwa [hu]
  exact (hu'.comp _ hd.self_of_nhds).congr_of_eventuallyEq
    (hi.mono fun z hz => congrArg F hz.symm)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem cube_formula {B : E → ℂ}
    {A : E →L[ℂ] E}
    (ha : ∀ v, fderiv ℂ f x (A v) = Jac f x • v)
    (hh : DifferentiableAt ℂ h (f x))
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ F x)
    (he : h ∘ f =ᶠ[𝓝 x] fun z => F z ^ 3)
    (hB : Jac f x * B x = F x)
    (hn : Jac f x ≠ 0) :
    fderiv ℂ h (f x) = (3 * F x * B x) • ((fderiv ℂ F x).comp A) := by
  have hr := (hh.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hg.hasFDerivAt.pow 3).congr_of_eventuallyEq he)
  ext v
  have eq := DFunLike.congr_fun hr (A v)
  simp only [ContinuousLinearMap.comp_apply,ha,map_smul,smul_apply,
    smul_eq_mul] at eq ⊢
  apply mul_left_cancel₀ hn
  rw [eq,← hB]
  norm_num
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
theorem open_transfer {V : Set E} {P : E → Prop} (ho : IsOpen V) (hx : x ∈ V)
    (hf : ∀ W ⊆ V, IsOpen W → IsOpen (f '' W))
    (hp : ∀ᶠ z in 𝓝 x, P (f z)) :
    ∀ᶠ y in 𝓝 (f x), P y := by
  obtain ⟨W,hw,oW,hxW⟩ := _root_.mem_nhds_iff.mp (hp.and (ho.eventually_mem hx))
  filter_upwards [(hf W (fun _ hy => (hw hy).2) oW).mem_nhds ⟨x,hxW,rfl⟩] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact (hw hz).1

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
theorem transfer_cont {V : Set E} (ho : IsOpen V) (hx : x ∈ V)
    (hf : ∀ W ⊆ V, IsOpen W → IsOpen (f '' W))
    (hp : ContinuousAt (F ∘ f) x) : ContinuousAt F (f x) := by
  intro W hW
  exact open_transfer ho hx hf (P := fun y => F y ∈ W) (hp hW)

/-- An invariant multiple of the Jacobian gives a discriminant downstairs.
The third power ensures that the downstairs differential tends to zero
even over points with nontrivial ramification. -/
theorem cube_descends {V : Set E} {B : E → ℂ}
    (ho : IsOpen V) (hx : x ∈ V)
    (hm : ∀ W ⊆ V, IsOpen W → IsOpen (f '' W))
    (hf : ∀ z ∈ V, DifferentiableAt ℂ f z)
    (hF : ∀ z ∈ V, DifferentiableAt ℂ F z)
    (hc : ∀ z ∈ V, ContinuousAt B z)
    (hB : ∀ z ∈ V, Jac f z * B z = F z)
    (he : ∀ z ∈ V, h (f z) = F z ^ 3) :
    DifferentiableAt ℂ h (f x) := by
  have he' (z : E) (hz : z ∈ V) : h ∘ f =ᶠ[𝓝 z] fun t => F t ^ 3 :=
    (ho.eventually_mem hz).mono he
  have dh (z : E) (hz : z ∈ V) : DifferentiableAt ℂ (h ∘ f) z :=
    ((hF z hz).pow 3).congr_of_eventuallyEq (he' z hz)
  have hreg (z : E) (hz : z ∈ V) (hn : h (f z) ≠ 0) : Jac f z ≠ 0 := by
    intro e
    apply hn
    rw [he z hz,← hB z hz,e,zero_mul]
    norm_num
  have reg (z : E) (hz : z ∈ V) (hn : h (f z) ≠ 0) : DifferentiableAt ℂ h (f z) :=
    regular_descent ((ho.eventually_mem hz).mono hf) (hreg z hz hn) (dh z hz)
  by_cases hn : h (f x) = 0
  · have hzx : F x = 0 := by
      rw [he x hx] at hn
      exact by_contradiction fun hne => pow_ne_zero 3 hne hn
    refine (flat_at_zero (open_transfer ho hx hm
      ((ho.eventually_mem hx).mono fun z hz => transfer_cont ho hz hm (dh z hz).continuousAt))
      hn ?_).differentiableAt
    obtain ⟨A,cA,hA⟩ := adjugate_family E
    let g := fun z => (3 * F z * B z) •
      ((fderiv ℂ F z).comp (A (fderiv ℂ f z)))
    have cf : DifferentiableAt ℂ (fderiv ℂ f) x :=
      differentiableAt_jacobian ((ho.eventually_mem hx).mono hf)
    have cF : DifferentiableAt ℂ (fderiv ℂ F) x :=
      differentiableAt_jacobian ((ho.eventually_mem hx).mono hF)
    have cg : ContinuousAt g x :=
      ((continuousAt_const.mul (hF x hx).continuousAt).mul (hc x hx)).smul
        (cF.continuousAt.clm_comp (cA.continuousAt.comp cf.continuousAt))
    have hg : g x = 0 := by ext v; simp [g,hzx]
    intro ε hε
    have heps : ∀ᶠ z in 𝓝 x, ‖g z‖ < ε := cg.norm.eventually
      (gt_mem_nhds (by simpa [hg] using hε))
    apply open_transfer ho hx hm
    filter_upwards [ho.mem_nhds hx,heps] with z hz hε'
    intro hne
    refine ⟨reg z hz hne, ?_⟩
    rw [cube_formula (B := B) (hA (fderiv ℂ f z)) (reg z hz hne)
      (hf z hz) (hF z hz) (he' z hz) (hB z hz) (hreg z hz hne)]
    exact hε'.le
  · exact reg x hx hn

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
