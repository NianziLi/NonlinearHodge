import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.VaryingContractions

/-!
# Testing the Higgs equations in centered base charts

The base chart may be chosen with center at the image of the point under
consideration. In the centered chart, constant fields from another chart
have holomorphic coefficients. Their derivatives do not contribute to the
bracket of the contracted fields, because all contractions are vertical.
-/

noncomputable section
open Filter Set VectorField NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs.HiggsTensor
open ComplexCoordinates

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

section Base

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

private def baseJ (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] (_ : S) : B →ₗ[ℝ] B :=
  ((Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ).toLinearMap

/-- The base charts are adapted to multiplication by `I` on tangent spaces. -/
private def base (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (s : S) : Chart (baseJ B (S := S)) B := by
  let _ := realBaseSmooth B S
  let a := chartAt B s
  have hf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) 1 a a.source := contMDiffOn_chart
  have hi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) 1 a.symm a.target := contMDiffOn_chart_symm
  refine ⟨a, fun _ hx => hf.contMDiffAt (a.open_source.mem_nhds hx),
    fun _ hx => hi.contMDiffAt (a.open_target.mem_nhds hx), ?_⟩
  intro t ht v
  have hr := (hf.contMDiffAt (a.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt ht
  have he : ⇑(realD B B a t) = ⇑(baseD a t) :=
    funext fun b => (Linearization.Curved.base_deriv_real hc hr b).symm
  change realD B B a t (Complex.I • v) = Complex.I • realD B B a t v
  rw [he,map_smul]

variable (s t q : S) (hs : q ∈ (chartAt B s).source) (ht : q ∈ (chartAt B t).source)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
private theorem transition_smooth (hs : q ∈ (chartAt B s).source)
    (ht : q ∈ (chartAt B t).source) :
    ContDiffAt ℂ ∞ (chartAt B t ∘ (chartAt B s).symm) (chartAt B s q) := by
  let _ := complexBaseSmooth B S
  have ha : ContMDiffAt IC IC ∞ (chartAt B s).symm (chartAt B s q) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas s)
      ((chartAt B s).map_source hs)
  have hb : ContMDiffAt IC IC ∞ (chartAt B t) ((chartAt B s).symm (chartAt B s q)) := by
    rw [(chartAt B s).left_inv hs]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas t) ht
  exact contMDiffAt_iff_contDiffAt.mp (hb.comp _ ha)

/-- Coordinates in chart `t` of the vector with constant coordinates `b` in chart `s`. -/
private def changeVector (s t : S) (b y : B) : B :=
  fderiv ℂ (chartAt B t ∘ (chartAt B s).symm) (chartAt B s ((chartAt B t).symm y)) b

include hs ht

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
private theorem changeVector_diff (b : B) :
    DifferentiableAt ℂ (changeVector s t b) (chartAt B t q) := by
  have a := transition_smooth s t q hs ht
  have d := (a.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h : DifferentiableAt ℂ (fderiv ℂ (chartAt B t ∘ (chartAt B s).symm))
      ((chartAt B s ∘ (chartAt B t).symm) (chartAt B t q)) := by
    rw [Function.comp_apply,(chartAt B t).left_inv ht]
    exact d
  exact (h.comp _ ((transition_smooth t s q ht hs).differentiableAt (by simp))).clm_apply
    (differentiableAt_const (c := b))

private theorem changeVector_eq (b : B) :
    realD B B (chartAt B t).symm (chartAt B t q)
      (changeVector s t b (chartAt B t q)) =
    realD B B (chartAt B s).symm (chartAt B s q) b := by
  let a := chartAt B s
  let d := chartAt B t
  have ha : MDifferentiableAt IB IB a.symm (a q) :=
    ((base B s).inverse _ (a.map_source hs)).mdifferentiableAt one_ne_zero
  have hd : MDifferentiableAt IB IB d (a.symm (a q)) := by
    rw [a.left_inv hs]
    exact ((base B t).forward _ ht).mdifferentiableAt one_ne_zero
  have h := ((transition_smooth s t q hs ht).differentiableAt (by simp)).hasFDerivAt
  have he : changeVector s t b (d q) = realD B B d q (realD B B a.symm (a q) b) := by
    unfold changeVector
    rw [d.left_inv ht]
    refine (DFunLike.congr_fun (h.restrictScalars ℝ).fderiv.symm b).trans ?_
    rw [← realD_model,realD_comp (a q) hd ha,a.left_inv hs]
    rfl
  rw [he]
  exact (base B t).left ht _

end Base

variable [T2Space S] [SecondCountableTopology S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {I : TotalJ P}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- At each point use the preferred chart on the base. Its center is
fixed when taking a derivative or computing a Lie bracket. -/
structure Centered (θ : HiggsTensor P) (C : Cover I.endomorphism E) : Prop where
  hol : ∀ (x : X) (y : E), y ∈ (C.atPoint x).e.target → ∀ b,
    DifferentiableAt ℂ
      ((C.atPoint x).field (θ.contraction (P.f ((C.atPoint x).e.symm y)) b)) y
  commute : ∀ (x : X) (y : E), y ∈ (C.atPoint x).e.target → ∀ b b',
    lieBracket ℂ ((C.atPoint x).field (θ.contraction (P.f ((C.atPoint x).e.symm y)) b))
      ((C.atPoint x).field (θ.contraction (P.f ((C.atPoint x).e.symm y)) b')) y = 0

variable {θ : HiggsTensor P} {C : Cover I.endomorphism E}

theorem Integrable.centered (h : θ.Integrable C) : θ.Centered C where
  hol x y hy := h.hol x _ y hy (mem_chart_source _ _)
  commute x y hy := h.commute x _ y hy (mem_chart_source _ _)

section Contractions

variable [IsScalarTower ℝ ℂ E]

/-- At a fixed point of the overlap the field depends complex linearly
on the argument in base coordinates. -/
private def coeffAt (θ : HiggsTensor P) (c : Chart I.endomorphism E) (t : S) (y : E)
    (hy : y ∈ c.e.target) (ht : P.f (c.e.symm y) ∈ (chartAt B t).source) : B →ₗ[ℂ] E := by
  let x := c.e.symm y
  let a := realD B B (chartAt B t).symm (chartAt B t (P.f x))
  let L : B →ₗ[ℝ] E :=
    { toFun := fun b => realD (B × V) E c.e x (θ.theta x (a b)).val
      map_add' := by intros; rw [map_add,map_add,Submodule.coe_add]; exact map_add _ _ _
      map_smul' := by intros; rw [map_smul,map_smul,Submodule.coe_smul]; exact map_smul _ _ _ }
  have ha (b : B) : a (Complex.I • b) = Complex.I • a b :=
    (base B t).cr_inv ((chartAt B t).map_source ht) b
  have hi (b : B) : L (Complex.I • b) = Complex.I • L b := by
    change realD (B × V) E c.e x (θ.theta x (a (Complex.I • b))).val = _
    rw [ha,θ.linear_I,← I.vertical]
    exact c.cr x (c.e.map_target hy) _
  refine { toFun := L, map_add' := map_add _, map_smul' := ?_ }
  intro r b
  change L (r • b) = r • L b
  rw [complex_smul_split r b,complex_smul_split r (L b),map_add,map_smul,map_smul,hi]

/-- Extend by zero outside the overlap. All uses below are local. -/
private def coeff (θ : HiggsTensor P) (c : Chart I.endomorphism E) (t : S) (y : E) :
    B →ₗ[ℂ] E := by
  classical
  exact if h : y ∈ c.e.target ∧ P.f (c.e.symm y) ∈ (chartAt B t).source then
    coeffAt θ c t y h.1 h.2 else 0

private theorem coeff_eq (θ : HiggsTensor P) (c : Chart I.endomorphism E)
    (t : S) (y : E) (hy : y ∈ c.e.target) (ht : P.f (c.e.symm y) ∈ (chartAt B t).source)
    (b : B) : coeff θ c t y b = c.field (θ.contraction t b) y := by
  unfold coeff
  rw [dite_eq_left ⟨hy,ht⟩]
  rfl

private theorem change_germ (θ : HiggsTensor P) (c : Chart I.endomorphism E)
    (s t : S) (y : E) (hy : y ∈ c.e.target)
    (hs : P.f (c.e.symm y) ∈ (chartAt B s).source)
    (ht : P.f (c.e.symm y) ∈ (chartAt B t).source) (b : B) :
    c.field (θ.contraction s b) =ᶠ[𝓝 y]
      fun z => coeff θ c t z (changeVector s t b (chartAt B t (P.f (c.e.symm z)))) := by
  have h := (P.smooth.continuous.continuousAt).comp (c.e.continuousAt_symm hy)
  filter_upwards [c.e.open_target.mem_nhds hy,
    h.preimage_mem_nhds ((chartAt B s).open_source.mem_nhds hs),
    h.preimage_mem_nhds ((chartAt B t).open_source.mem_nhds ht)] with z hz hzs hzt
  rw [coeff_eq θ c t z hz hzt]
  unfold Chart.field contraction
  rw [changeVector_eq s t (P.f (c.e.symm z)) hzs hzt]

private theorem change_base (h : θ.Centered C) (x : X) (s : S) (y : E)
    (hy : y ∈ (C.atPoint x).e.target)
    (hs : P.f ((C.atPoint x).e.symm y) ∈ (chartAt B s).source) :
    (∀ b, DifferentiableAt ℂ ((C.atPoint x).field (θ.contraction s b)) y) ∧
    ∀ b b', lieBracket ℂ ((C.atPoint x).field (θ.contraction s b))
      ((C.atPoint x).field (θ.contraction s b')) y = 0 := by
  let c := C.atPoint x
  let t := P.f (c.e.symm y)
  let π := chartAt B t ∘ P.f ∘ c.e.symm
  let Φ := coeff θ c t
  have ht := mem_chart_source B t
  have hf := P.smooth.mdifferentiable (by simp)
  have hπ : DifferentiableAt ℂ π y :=
    c.holomorphic (base B t) (f := P.f) hy ht (hf _) (I.base _)
  have hΦ (b : B) : (fun z => Φ z b) =ᶠ[𝓝 y] c.field (θ.contraction t b) := by
    have hc := P.smooth.continuous.continuousAt.comp (c.e.continuousAt_symm hy)
    filter_upwards [c.e.open_target.mem_nhds hy,
      hc.preimage_mem_nhds ((chartAt B t).open_source.mem_nhds ht)] with z hz hzt
    exact coeff_eq θ c t z hz hzt b
  have hd (b : B) : DifferentiableAt ℂ (fun z => Φ z b) y :=
    (h.hol x y hy b).congr_of_eventuallyEq (hΦ b)
  have hv (b : B) : fderiv ℂ π y (Φ y b) = 0 := by
    rw [(hΦ b).eq_of_nhds]
    have hθ (z : X) : realD (B × V) B P.f z (θ.contraction t b z) = (0 : B) :=
      (θ.theta z _).property
    refine (c.related (base B t) (b := fun _ => 0) hf I.base hθ hy ht).trans ?_
    exact map_zero _
  have hb (b b' : B) :
      lieBracket ℂ (fun z => Φ z b) (fun z => Φ z b') y = 0 :=
    ((hΦ b).lieBracket_vectorField_eq (hΦ b')).trans (h.commute x y hy b b')
  have he := change_germ θ c s t y hy hs ht
  have hg (b : B) : DifferentiableAt ℂ (changeVector s t b) (π y) :=
    changeVector_diff s t t hs ht b
  constructor
  · intro b
    exact (VaryingContractions.differentiableAt_linear (Φ := Φ) hπ hd (hg b)).congr_of_eventuallyEq
      (he b)
  · intro b b'
    exact ((he b).lieBracket_vectorField_eq (he b')).trans
      (VaryingContractions.lieBracket_zero_linear (Φ := Φ) hπ hd hv hb (hg b) (hg b'))

/-- Testing only the base chart centered at the projection is sufficient. -/
theorem Centered.integrable (h : θ.Centered C) : θ.Integrable C where
  hol x s y hy hs := (change_base h x s y hy hs).1
  commute x s y hy hs := (change_base h x s y hy hs).2

theorem centered_iff_integrable (θ : HiggsTensor P) (C : Cover I.endomorphism E) :
    θ.Centered C ↔ θ.Integrable C :=
  ⟨Centered.integrable,Integrable.centered⟩

end Contractions
end NonlinearBKNMorphism.Graphs.HiggsTensor
