import NonlinearBKNMorphism.Analysis.Vanishing.ChartPrimitive
import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import Batteries.Tactic.OpenPrivate

/-!
# The global potential form on a real manifold with integrable complex structure

The primitive is intrinsic to the real endomorphism. In a smooth adapted
chart its exterior derivative is the pullback of one half of the real
Levi form. This gives exactness and type (1,1) without a supplied local
expression for a two-form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing

open Filter Complex Bochner Coupling.Global Graphs.ComplexCoordinates
open scoped ContDiff Manifold Topology
open private dc dc_smooth from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

variable {Q E X : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [TopologicalSpace X] [ChartedSpace Q X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {J : X → Q →ₗ[ℝ] Q} {φ : X → ℝ}

/-- One half of the real dᶜ of a scalar function. -/
def potentialOne (J : X → Q →ₗ[ℝ] Q) (φ : X → ℝ) (x : X) : Q →L[ℝ] ℝ :=
  (1/2 : ℝ) • (-((D Q ℝ φ x).comp (J x).toContinuousLinearMap))

/-- The real two-form i∂∂̄φ, defined using only the original real atlas. -/
def potentialForm (J : X → Q →ₗ[ℝ] Q) (φ : X → ℝ) : Subfibrations.TwoForm Q X :=
  derivativeOne (potentialOne J φ)

variable [IsManifold 𝓘(ℝ,Q) ∞ X]

private theorem centerPlot (c : Chart J E)
    (hc : ContMDiffOn 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ c.e c.e.source)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) (x : X) (hx : x ∈ c.e.source) :
    let a := chartAt Q x
    let g := c.e ∘ a.symm
    let k := φ ∘ c.e.symm
    let t := a x
    ContDiffAt ℝ ∞ g t ∧ ContDiffAt ℝ ∞ k (g t) ∧
      plotOne (potentialOne J φ) a.symm =ᶠ[𝓝 t] fun y =>
        (1/2 : ℝ) • (-(fderiv ℝ k (g y)).comp
          ((ContinuousLinearMap.lsmul ℝ ℂ (E := E) I).comp (fderiv ℝ g y))) := by
  let a := chartAt Q x
  let g := c.e ∘ a.symm
  let k := φ ∘ c.e.symm
  let t := a x
  have ha : x ∈ a.source := mem_chart_source _ _
  have ht := a.map_source ha
  have hi := contMDiffOn_chart_symm (I := 𝓘(ℝ,Q)) (n := ∞) (x := x)
  have ht' : a.symm t ∈ c.e.source := by rwa [show a.symm t = x from a.left_inv ha]
  have hg := ((hc.contMDiffAt (c.e.open_source.mem_nhds ht')).comp t
    (hi.contMDiffAt (a.open_target.mem_nhds ht))).contDiffAt
  have hk := ((hφ _).comp (g t) ((c.smooth_symm hc).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source ht')))).contDiffAt
  refine ⟨hg, hk, ?_⟩
  filter_upwards [a.open_target.mem_nhds ht,
    (a.symm.continuousAt ht).preimage_mem_nhds (c.e.open_source.mem_nhds ht')] with y hy hy'
  have dg : fderiv ℝ g y =
      (realD Q E c.e (a.symm y)).comp (realD Q Q a.symm y) := by
    rw [← realD_model]
    exact realD_comp y ((c.forward _ hy').mdifferentiableAt one_ne_zero)
      ((hi.contMDiffAt (a.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  have dk : fderiv ℝ k (g y) =
      (realD Q ℝ φ (a.symm y)).comp (realD E Q c.e.symm (g y)) := by
    rw [← realD_model, show k = φ ∘ c.e.symm from rfl,
      realD_comp (g y) ((hφ _).mdifferentiableAt (by simp))
        ((c.inverse _ (c.e.map_source hy')).mdifferentiableAt one_ne_zero),
      show c.e.symm (g y) = a.symm y from c.e.left_inv hy']
  apply ContinuousLinearMap.ext
  intro v
  change (1/2 : ℝ) * (-realD Q ℝ φ (a.symm y) (J (a.symm y) (realD Q Q a.symm y v))) =
    (1/2 : ℝ) * (-fderiv ℝ k (g y) (I • fderiv ℝ g y v))
  rw [dg, dk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← c.cr _ hy']
  exact congrArg (fun w => (1/2 : ℝ) * (-realD Q ℝ φ (a.symm y) w)) (c.left hy' _).symm

/-- An adapted chart identifies the intrinsic form with the usual Levi form. -/
theorem potentialForm_chart (c : Chart J E)
    (hc : ContMDiffOn 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ c.e c.e.source)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) (x : X) (hx : x ∈ c.e.source) :
    val (potentialForm J φ) x =
      (1/2 : ℝ) • (Subfibrations.levi (φ ∘ c.e.symm) (c.e x)).compContinuousLinearMap
        (D Q E c.e x) := by
  let a := chartAt Q x
  let g := c.e ∘ a.symm
  let k := φ ∘ c.e.symm
  let t := a x
  obtain ⟨hg, hk, he⟩ := centerPlot c hc hφ x hx
  have h : asOne ∘ plotOne (potentialOne J φ) a.symm =ᶠ[𝓝 t]
      (1/2 : ℝ) • (fun y => (dc k (g y)).compContinuousLinearMap (fderiv ℝ g y)) := by
    filter_upwards [he] with y hy
    rw [Function.comp_apply, hy]
    ext b
    rfl
  have h₁ : g t = c.e x := congrArg c.e (a.left_inv (mem_chart_source Q x))
  have h₂ : fderiv ℝ g t = D Q E c.e x :=
    Subfibrations.deriv_inChart ((c.forward _ hx).mdifferentiableAt one_ne_zero)
  change extDeriv (asOne ∘ plotOne (potentialOne J φ) a.symm) t = _
  rw [h.extDeriv_eq, extDeriv_smul,
    extDeriv_pullback ((dc_smooth hk).differentiableAt (by simp)) hg (by simp)]
  change (1/2 : ℝ) • (Subfibrations.levi k (g t)).compContinuousLinearMap (fderiv ℝ g t) = _
  rw [h₁, h₂]

theorem potentialOne_primitive {C : Cover J E} (hC : C.Smooth)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) :
    PrimitiveOf (potentialOne J φ) (potentialForm J φ) := by
  apply primitiveOf_center
  intro x
  obtain ⟨hg, hk, he⟩ := centerPlot (C.atPoint x) (hC x) hφ x (C.mem x)
  have hd := (hk.fderiv_right (m := ∞) (by simp)).comp (chartAt Q x x) hg
  have hL := contDiffAt_const (c := ContinuousLinearMap.lsmul ℝ ℂ (E := E) I)
    |>.clm_comp (hg.fderiv_right (m := ∞) (by simp))
  exact ((hd.clm_comp hL).neg.const_smul (1/2 : ℝ)).congr_of_eventuallyEq he

theorem potentialForm_exact {C : Cover J E} (hC : C.Smooth)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) : ExactTwo (potentialForm J φ) :=
  ⟨_, potentialOne_primitive hC hφ⟩

theorem potentialForm_compat {C : Cover J E}
    (hC : C.Smooth) (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) (x : X) (v w : Q) :
    val (potentialForm J φ) x ![J x v, J x w] = val (potentialForm J φ) x ![v,w] := by
  let c := C.atPoint x
  have hx := C.mem x
  have hk := ((hφ _).comp (c.e x) ((c.smooth_symm (hC x)).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source hx)))).contDiffAt
  rw [potentialForm_chart c (hC x) hφ x hx]
  have h (a b : Q) : (D Q E c.e x) ∘ ![a,b] = ![realD Q E c.e x a,realD Q E c.e x b] := by
    funext i
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [h, h, c.cr x hx, c.cr x hx, Subfibrations.levi_type hk]

theorem potentialForm_type {A : Subfibrations.AlmostComplex Q X} {C : Cover A.J E}
    (hC : C.Smooth) (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) :
    Subfibrations.TypeEleven A (potentialForm A.J φ) :=
  fun x v w => potentialForm_compat hC hφ x v w

omit [IsManifold 𝓘(ℝ,Q) ∞ X] in
/-- Test a potential on any pseudoholomorphic parameterization. -/
theorem primitive_levi [FiniteDimensional ℝ E] {Ω : Subfibrations.TwoForm Q X}
    (h : PrimitiveOf (potentialOne J φ) Ω)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) {p : E → X} {U : Set E} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Q) ∞ p U)
    (hI : ∀ t ∈ U, ∀ v : E, D E Q p t (I • v) = J (p t) (D E Q p t v))
    (x : E) (hx : x ∈ U) :
    plot Ω p x = (1/2 : ℝ) • Subfibrations.levi (φ ∘ p) x := by
  have he : asOne ∘ plotOne (potentialOne J φ) p =ᶠ[𝓝 x]
      (1/2 : ℝ) • dc (φ ∘ p) := by
    filter_upwards [ho.mem_nhds hx] with t ht
    have hd : fderiv ℝ (φ ∘ p) t = (D Q ℝ φ (p t)).comp (D E Q p t) := by
      rw [← realD_model]
      exact realD_comp t ((hφ _).mdifferentiableAt (by simp))
        ((hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp))
    apply ContinuousAlternatingMap.ext
    intro b
    change (1/2 : ℝ) * (-D Q ℝ φ (p t) (J (p t) (D E Q p t (b 0)))) =
      (1/2 : ℝ) * (-fderiv ℝ (φ ∘ p) t (I • b 0))
    rw [hd, ContinuousLinearMap.comp_apply, hI t ht]
  rw [← (h.extDeriv_plot ho hp x hx).2, he.extDeriv_eq, extDeriv_smul]
  rfl

omit [IsManifold 𝓘(ℝ,Q) ∞ X] in
/-- Pullback of i∂∂̄ through a pseudoholomorphic map, with a single
primitive on its entire domain. -/
theorem primitive_pull {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
    [FiniteDimensional ℝ E] {Ω : Subfibrations.TwoForm Q X}
    (h : PrimitiveOf (potentialOne J φ) Ω)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) {u : S → X}
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Q) ∞ u)
    (hI : ∀ t, ∀ v : E, D E Q u t (I • v) = J (u t) (D E Q u t v)) :
    PrimitiveOf (potentialOne (Subfibrations.complexJ E S).J (φ ∘ u))
      (Subfibrations.pullTwo E u Ω) := by
  have he : potentialOne (Subfibrations.complexJ E S).J (φ ∘ u) =
      fun t => (potentialOne J φ (u t)).comp (D E Q u t) := by
    funext t
    have hd : D E ℝ (φ ∘ u) t = (D Q ℝ φ (u t)).comp (D E Q u t) :=
      realD_comp t ((hφ _).mdifferentiableAt (by simp)) ((hu t).mdifferentiableAt (by simp))
    apply ContinuousLinearMap.ext
    intro v
    change (1/2 : ℝ) * (-D E ℝ (φ ∘ u) t (I • v)) =
      (1/2 : ℝ) * (-D Q ℝ φ (u t) (J (u t) (D E Q u t v)))
    rw [hd, ContinuousLinearMap.comp_apply, hI t]
  rw [he]
  intro n p
  exact h.pull hu p

section ComplexDomain

variable [NormedSpace ℂ Q] [IsScalarTower ℝ ℂ Q] [IsManifold 𝓘(ℂ,Q) 1 X]

/-- A potential on a complex manifold agrees with the chart definition
of i∂∂̄. This also identifies the pullback form along a section. -/
theorem primitive_ddc {Ω : Subfibrations.TwoForm Q X}
    (h : PrimitiveOf (potentialOne (Subfibrations.complexJ Q X).J φ) Ω)
    (hφ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ φ) (x : X) :
    val Ω x = (1/2 : ℝ) • val (Subfibrations.ddc Q φ) x := by
  let c := chartAt Q x
  have hx : x ∈ c.source := mem_chart_source Q x
  have hs : ContMDiffOn 𝓘(ℝ,Q) 𝓘(ℝ,Q) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hi : ContMDiffOn 𝓘(ℂ,Q) 𝓘(ℂ,Q) 1 c.symm c.target := contMDiffOn_chart_symm
  have hr : ContMDiffOn 𝓘(ℝ,Q) 𝓘(ℝ,Q) ∞ c c.source := contMDiffOn_chart
  have hI (t : Q) (ht : t ∈ c.target) (v : Q) :
      D Q Q c.symm t (I • v) = (Subfibrations.complexJ Q X).J (c.symm t) (D Q Q c.symm t v) :=
    Subfibrations.complexJ_mfderiv
      ((hi.contMDiffAt (c.open_target.mem_nhds ht)).mdifferentiableAt one_ne_zero)
      ((hs.contMDiffAt (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)) v
  have he := primitive_levi h hφ c.open_target hs hI (c x) (c.map_source hx)
  have hd : D Q Q c.symm (c x) = ContinuousLinearMap.id ℝ Q := by
    apply ContinuousLinearMap.ext
    intro v
    have h' := realD_left_inv c hx
      ((hr.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hs.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt
        (by simp)) v
    change D Q Q c.symm (c x) (D Q Q (chartAt Q x) x v) = v at h'
    rwa [center_chart_derivative] at h'
  unfold plot at he
  rw [hd, c.left_inv hx] at he
  exact he

end ComplexDomain

end NonlinearBKNMorphism.Vanishing
