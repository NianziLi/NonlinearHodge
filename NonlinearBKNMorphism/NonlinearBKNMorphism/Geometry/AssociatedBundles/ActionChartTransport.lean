import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GroupHolPair
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
The action of a group element on vertical generators in preferred
tangent coordinates. The signed infinitesimal action and adjoint
map are the ones in the principal harmonic metric construction.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.Arithmetic.AssociatedTau
open ComplexFiberBundle.Geometry.HarmonicMetrics
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.ActionChartField

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u d
variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)

section Transport
variable (ha : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun z : G.carrier × Y.carrier => z.1 • z.2))

private theorem read_derivative {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (L : A →L[ℂ] A) (f : A → A) (x : A) (h : HasFDerivAt f L x) :
    fderiv ℂ f x = L := h.fderiv

include ha

/-- The joint manifold condition supplies the chart condition used by
the equivariance theorem for the infinitesimal action. -/
theorem holAction : HolAction G Y := by
  intro g y c h
  let i : Patch G := ⟨g,0⟩
  let j : Patch Y := ⟨y,0⟩
  let k : Patch Y := ⟨c,0⟩
  let a := center G g
  let b := center Y y
  have hi : i.back = back G g := funext fun w => congrArg (frame G g).symm (add_zero w)
  have hj : j.back = back Y y := funext fun w => congrArg (frame Y y).symm (add_zero w)
  have hk : k.read = frame Y c := funext fun _ => sub_zero _
  have h₁ : a ∈ i.window := by
    change a + 0 ∈ (frame G g).target
    rw [add_zero]
    exact (frame G g).map_source (here G g)
  have h₂ : b ∈ j.window := by
    change b + 0 ∈ (frame Y y).target
    rw [add_zero]
    exact (frame Y y).map_source (here Y y)
  have he : i.back a • j.back b ∈ k.src := by
    rw [hi,hj]
    unfold a b
    rw [back_center,back_center]
    exact h
  obtain ⟨U,_,hU,hA⟩ := (actionCharts_of_joint ha).2 i j k a b h₁ h₂ he
  have hF := (hA (a,b) hU).contDiffAt (n := ∞)
  unfold chartExpression at hF
  rw [hi,hj,hk] at hF
  refine ⟨?_,hF⟩
  have ht : ContinuousAt (fun z : G.model × Y.model => (i.back z.1,j.back z.2)) (a,b) :=
    ((i.back_cont h₁).comp (f := Prod.fst) (x := (a,b)) continuousAt_fst).prodMk ((j.back_cont h₂).comp (f := Prod.snd) (x := (a,b)) continuousAt_snd)
  have h' := (ha.continuous.continuousAt.comp ht).eventually
    ((frame Y c).open_source.eventually_mem he)
  rw [hi,hj] at h'
  exact h'

theorem left_diff (h : G.carrier) (y : Y.carrier) :
    MDifferentiableAt IY IY (fun z : Y.carrier => h • z) y :=
  (ha (h,y)).comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

private theorem left_derivative (h : G.carrier) (y : Y.carrier) (v : Y.model) :
    mfderiv IY IY (fun z : Y.carrier => h • z) y v = leftDerivative G Y h y v := by
  have hd := (left_diff G Y ha h y).hasMFDerivAt.2
  change HasFDerivWithinAt (coord Y Y y (h • y) (fun z => h • z))
    (mfderiv IY IY (fun z : Y.carrier => h • z) y : Y.model →L[ℂ] Y.model)
    (Set.range (id : Y.model → Y.model)) (center Y y) at hd
  rw [Set.range_id] at hd
  have h₀ : HasFDerivAt (coord Y Y y (h • y) (fun z => h • z))
      (mfderiv IY IY (fun z : Y.carrier => h • z) y : Y.model →L[ℂ] Y.model) (center Y y) :=
    hd.hasFDerivAt Filter.univ_mem
  have h₁ : leftDerivative G Y h y =
      (mfderiv IY IY (fun z : Y.carrier => h • z) y : Y.model →L[ℂ] Y.model) :=
    read_derivative (A := Y.model) _ _ _ h₀
  exact DFunLike.congr_fun h₁.symm v

variable [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

theorem pushforward (h : G.carrier) (a : G.model) (y : Y.carrier) :
    mfderiv IY IY (fun z : Y.carrier => h • z) y (actionField G Y a y) =
      actionField G Y (localAd G h a) (h • y) :=
  (left_derivative G Y ha h y _).trans
    (actionField_equivariant G Y (complexGroup_of_lie G) (holAction G Y ha) h a y).symm

theorem pushforward_inv (h : G.carrier) (a : G.model) (y : Y.carrier) :
    mfderiv IY IY (fun z : Y.carrier => h⁻¹ • z) y (actionField G Y (localAd G h a) y) =
      actionField G Y a (h⁻¹ • y) := by
  obtain ⟨z,rfl⟩ : ∃ z, h • z = y := ⟨h⁻¹ • y,smul_inv_smul h y⟩
  let f := fun z : Y.carrier => h • z
  let g := fun z : Y.carrier => h⁻¹ • z
  have he : g ∘ f = id := funext fun t => inv_smul_smul h t
  have hc := mfderiv_comp z (left_diff G Y ha h⁻¹ (f z)) (left_diff G Y ha h z)
  change mfderiv IY IY (g ∘ f) z = _ at hc
  rw [he,mfderiv_id] at hc
  have hd := DFunLike.congr_fun hc.symm (actionField G Y a z)
  exact (congrArg (mfderiv IY IY g (f z)) (pushforward G Y ha h a z).symm).trans
    (hd.trans (congrArg (actionField G Y a) (inv_smul_smul h z).symm))

end Transport

section Coefficients
variable [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

private def partReal (α : E →L[ℝ] G.model) : E →L[ℝ] G.model where
  toFun v := coeff10 (α v) (α (Complex.I • v))
  map_add' v w := by
    simp only [smul_add,map_add,coeff10]
    rw [add_sub_add_comm,smul_add]
  map_smul' r v := by
    change coeff10 (α (r • v)) (α (Complex.I • r • v)) =
      r • coeff10 (α v) (α (Complex.I • v))
    rw [smul_comm Complex.I r,map_smul,map_smul]
    unfold coeff10
    rw [smul_comm Complex.I r,← smul_sub,smul_comm (2 : ℂ)⁻¹ r]
  cont := by unfold coeff10; fun_prop

omit [Group G.carrier] in
private theorem partReal_I (α : E →L[ℝ] G.model) (v : E) :
    partReal G α (Complex.I • v) = Complex.I • partReal G α v := by
  change coeff10 (α (Complex.I • v)) (α (Complex.I • Complex.I • v)) =
    Complex.I • coeff10 (α v) (α (Complex.I • v))
  unfold coeff10
  rw [smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,map_neg,
    smul_comm Complex.I (2 : ℂ)⁻¹,smul_sub Complex.I,smul_smul Complex.I Complex.I,
    Complex.I_mul_I,neg_one_smul,smul_neg,sub_neg_eq_add,sub_neg_eq_add,add_comm]

/-- The complex-linear part of a real-linear Lie-algebra coefficient. -/
def part (α : E →L[ℝ] G.model) : E →L[ℂ] G.model where
  toFun := partReal G α
  map_add' := map_add _
  map_smul' c v := by
    change partReal G α (c • v) = c • partReal G α v
    rw [complex_smul_split c v,complex_smul_split c (partReal G α v),
      map_add,map_smul,map_smul,partReal_I]
  cont := (partReal G α).continuous

/-- Evaluation of the vertical Higgs coefficient following a gauge
change. Its value reduces definitionally to the signed action. -/
def linearField (h : G.carrier) (α : E →L[ℝ] G.model) (y : Y.carrier) :
    E →L[ℂ] Y.model :=
  let T : G.model →ₗ[ℂ] Y.model :=
    (LinearMap.proj y).comp (actionField G Y)
  T.toContinuousLinearMap.comp ((localAd G h).comp (part G α))

theorem linearField_apply (h : G.carrier) (α : E →L[ℝ] G.model) (y : Y.carrier) (v : E) :
    linearField G Y h α y v =
      actionField G Y (localAd G h (coeff10 (α v) (α (Complex.I • v)))) y := rfl

end Coefficients
end NonlinearBKNMorphism.ActionChartField
