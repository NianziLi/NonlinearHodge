import NonlinearBKNMorphism.Geometry.Linearization.LineConnection
import NonlinearBKNMorphism.Geometry.Correspondence.BundleLifts

/-!
# Nonholomorphicity of the intrinsic vertical jet along a holomorphic graph

The Higgs tensor used in the coordinate example is the real tensor of
an actual smooth complex Higgs field. We compute its vertical covariant
derivative directly in the holomorphic relative tangent frame.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

open Complex NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved
open scoped ComplexConjugate

namespace NonlinearBKNMorphism.Graphs.Line.Obstruction

set_option maxHeartbeats 600000

def product : ProductChart bundle ℂ where
  d := OpenPartialHomeomorph.refl ℂ
  c := OpenPartialHomeomorph.refl Plane
  base := contMDiff_id.contMDiffOn
  invBase := contMDiff_id.contMDiffOn
  real := contMDiff_id.contMDiffOn
  invReal := contMDiff_id.contMDiffOn
  chart := contMDiff_id.contMDiffOn
  inv := contMDiff_id.contMDiffOn
  «over» _ _ := ⟨Set.mem_univ _,rfl⟩
  cr x _ v := by
    have d (w : RealT ℂ ℂ x) :
        fiberComponentD ℂ ℂ Prod.snd x w = (show Plane from w).2 := by
      unfold fiberComponentD
      rw [mfderiv_eq_fderiv,fderiv_snd]
      rfl
    exact (d _).trans (congrArg (I • ·) (d v.val).symm)

theorem product_argument (s b : ℂ) : product.argument b s = b := by
  change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) id s : ℂ →L[ℝ] ℂ) b = b
  rw [mfderiv_id]
  rfl

theorem frame_eq (p : Plane) :
    product.frame (x := p) (Set.mem_univ p) = lineFrame p := by
  apply LinearEquiv.ext
  intro v
  have h := product.action_frame (x := p) (Set.mem_univ p)
    (ContinuousLinearMap.id ℂ ℂ) v
  have e : dz Prod.snd p = 1 := by
    simp [dz,fderiv_snd,Complex.I_mul_I]
  apply Eq.symm
  calc
    lineFrame p v = lineFrame p v * dz Prod.snd p := by rw [e,mul_one]
    _ = tangentAction ℂ ℂ p v.val Prod.snd := by
      exact ((congrArg (fun a : V10 p => tangentAction ℂ ℂ p a.val Prod.snd)
        (generator_scalar p v).symm).trans (tangent_action _ _ _)).symm
    _ = _ := h

def constantHiggs : AlmostHiggsField bundle where
  field p := (lineFrame p).symm.toLinearMap
  smooth a x h := by
    obtain ⟨s,_,hr,_⟩ := h
    apply generator_smooth
    apply contMDiffAt_iff_contDiffAt.mp
    apply hr.congr_of_eventuallyEq
    filter_upwards with y
    change a y = (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) id y.1 : ℂ →L[ℂ] ℂ) (a y)
    rw [mfderiv_id]
    rfl

theorem real_higgs : realHiggs bundle constantHiggs = translation := rfl

theorem actual_integrable : (realHiggs bundle constantHiggs).Integrable atlas.toCover := by
  rw [real_higgs]
  exact integrable

theorem relative : RelativeField constantHiggs := by
  intro a x h b hb
  let U := fun p : Plane => constantHiggs.field p (a (bundle.f p))
  have hu := constantHiggs.smooth _ x h
  have hd : DifferentiableAt ℝ (component U) x :=
    (component_smooth hu).differentiableAt (by simp)
  have zero (v : ℂ) : fderiv ℝ (component U) x (0,v) = 0 := by
    have i := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have e : HasFDerivAt (component U) (fderiv ℝ (component U) x) (x.1,x.2) :=
      hd.hasFDerivAt
    have he :=
      (hasFDerivAt_const (𝕜 := ℝ) (a x.1) x.2).unique (e.comp x.2 i)
    exact DFunLike.congr_fun he.symm v
  have ed : dzBar (component U) x = 0 := by
    rw [dzBar,zero,zero]
    simp
  have ec : lineConnection.covBar x U (b x) = 0 := by
    apply (lineFrame x).injective
    rw [map_zero]
    change dzBar (component U) x * antiFrame x (b x) = 0
    rw [ed,zero_mul]
  obtain ⟨R,hR⟩ := lineConnection.dolbeault x b U hb hu
  refine ⟨R,?_⟩
  intro g hg
  have hr := hR g hg
  rw [ec] at hr
  have ez : tangentAction ℂ ℂ x (0 : bundle.T10 x).val g = 0 := by
    rw [← generator_scalar x (0 : bundle.T10 x),tangent_action]
    exact zero_mul _
  rw [ez,zero_add] at hr
  exact hr

theorem constant_eq (p : Plane) (a : ℂ) : product.constant a p = generator p a := by
  rw [product.constant_eq (x := p) (Set.mem_univ p),frame_eq]
  rfl

theorem symbol_eq (p : Plane) : lineConnection.symbol product p = symbol p := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have h := lineConnection.symbol_eq product (x := p) (Set.mem_univ p) a b
  change lineConnection.symbol product p a b =
    product.frame (x := p) (Set.mem_univ p)
      (lineConnection.cov p (product.constant b) (product.constant a p)) at h
  have e : component (product.constant b) = fun _ => b := by
    funext q
    unfold component
    rw [constant_eq]
    rfl
  rw [h,frame_eq,constant_eq,coordinate_cov,e]
  simp [dz]

theorem component_contracted (a : ℂ) :
    component (product.contracted constantHiggs a) = fun _ => a := by
  funext x
  change product.argument a x.1 = a
  exact product_argument _ _

/-- Pointwise formula on arbitrary base and fiber vectors. -/
theorem jet_read (p : Plane) (b a : ℂ) :
    lineFrame p (lineConnection.higgsJet constantHiggs p b (generator p a)) =
      conj p.2 * (a * b) := by
  have e := lineConnection.jet_eq constantHiggs product (x := p) (Set.mem_univ p) b
  rw [product_argument] at e
  rw [e,coordinate_cov,component_contracted,symbol_apply]
  simp [dz]

def intrinsicMatrix (s : ℂ) : ℂ :=
  lineFrame (diagonal.map s)
    (lineConnection.higgsJet constantHiggs (diagonal.map s) 1 (generator (diagonal.map s) 1))

theorem intrinsic_eq (s : ℂ) : intrinsicMatrix s = matrix s 1 := by
  rw [matrix_at_one,intrinsicMatrix,jet_read,one_mul,mul_one]
  rfl

theorem intrinsic_derivative (s : ℂ) : delta false intrinsicMatrix s 1 = 1 := by
  rw [show intrinsicMatrix = fun s => matrix s 1 from funext intrinsic_eq]
  exact derivative s

theorem intrinsic_nonholomorphic (s : ℂ) : ¬ DifferentiableAt ℂ intrinsicMatrix s := by
  intro h
  have hz : delta false intrinsicMatrix s 1 = 0 :=
    DFunLike.congr_fun (NonlinearHodge.PaperGeometry.LocalDolbeault.dbar_eq_zero_of_differentiableAt h) 1
  exact one_ne_zero ((intrinsic_derivative s).symm.trans hz)

/-- The two holomorphic inputs and the failure of holomorphicity
of the intrinsic linearization, read in the product tangent frame. -/
theorem counterexample :
    (realHiggs bundle constantHiggs).Integrable atlas.toCover ∧
    Differentiable ℂ diagonal.map ∧ lineConnection.Regular ∧
    (∀ p : Plane, ∀ a d : ℂ, lineConnection.symbol product p a d =
      delta true (fun z => (Real.log (weight (p.1,z)) : ℂ)) p.2 a * d) ∧
    ∀ s : ℂ, ¬ DifferentiableAt ℂ
      (fun t => lineFrame (diagonal.map t)
        (lineConnection.linearized relative (diagonal.map t) 1 (generator (diagonal.map t) 1))) s := by
  refine ⟨actual_integrable,diagonal_holomorphic,line_regular,?_,?_⟩
  · intro p a d
    rw [symbol_eq]
    exact chern _ _ _ _
  · intro s
    exact intrinsic_nonholomorphic s

end NonlinearBKNMorphism.Graphs.Line.Obstruction
