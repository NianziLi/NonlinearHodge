import NonlinearBKNMorphism.Geometry.Linearization.SectionPseudo
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalCharts

/-!
# The fiber derivative of a contracted Higgs tensor

The contraction depends on a local vector field on the base.
Its covariant derivative in vertical directions depends only on the
value at the center. We use this fact to construct the endomorphism
along a section, and allow arbitrary tensor changes of the connection.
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

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.ComplexGeometry.AssociatedBundle
local instance jetRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

namespace ProductChart

variable (C : ProductChart P W) [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem argument_center (hs : s ∈ C.d.source) (a : B) :
    C.argument (C.baseFrame hs a) s = a :=
  C.base_left hs a

/- In a fiberwise holomorphic field the vertical (1,0) part of the
differential is the actual complex differential of the fiber slice. -/
omit [FiniteDimensional ℂ W] in
theorem component_fiberD (U : (y : X) → P.T10 y)
    (h : RelativeAt (C.components U) (C.c x)) (a : W) :
    C.partialComponent U true x a = verticalD (C.components U) (C.c x) a := by
  unfold partialComponent
  have hv (b : W) : fderiv ℝ (C.components U) (C.c x) (0,b) =
      verticalD (C.components U) (C.c x) b := vertical_eq h b
  rw [hv,hv,map_smul]
  exact coeff10_base _

theorem contract_formula (N : FiberConnection P) (hθ : RelativeField θ)
    (hx : x ∈ C.c.source) (b : B) (v : P.T10 x) :
    C.frame hx (N.cov x (C.contracted θ b) v) =
      verticalD (C.higgsLocal θ b) (C.c x) (C.frame hx v) +
      N.symbol C (C.c x) (C.frame hx v) (C.higgsLocal θ b (C.c x)) := by
  have e : C.constant (C.frame hx v) x = v := by
    rw [C.constant_eq hx,LinearEquiv.symm_apply_apply]
  have h := N.cov_formula C (C.contracted θ b) hx
    (θ.smooth _ _ (C.argument_smooth hx b)) (C.frame hx v)
  rw [e,C.component_fiberD _ (C.higgs_relative hθ hx b),
    ← C.components_frame (C.contracted θ b) hx] at h
  exact h

/-- Two extensions of the same base vector agree along the whole
fiber. Therefore their vertical covariant derivatives also agree. -/
theorem contract_independent (N : FiberConnection P) (θ : AlmostHiggsField P)
    (C' : ProductChart P V) (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source)
    (a b : B) (hb : C.argument a (P.f x) = C'.argument b (P.f x)) :
    N.cov x (C.contracted θ a) = N.cov x (C'.contracted θ b) := by
  let U := C.contracted θ a
  let U' := C'.contracted θ b
  have ex : U x = U' x := congrArg (θ.field x) hb
  have e : (fun z => C.components U ((C.c x).1,z)) =ᶠ[𝓝 (C.c x).2]
      fun z => C.components U' ((C.c x).1,z) := by
    have ht : ContinuousAt (fun z : W => ((C.c x).1,z)) (C.c x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (C.c.open_target.mem_nhds (C.c.map_source hx))] with z hz
    have h := C.projection hz
    change P.f (C.c.symm ((C.c x).1,z)) = C.d.symm (C.c x).1 at h
    have eq : C.d.symm (C.c x).1 = P.f x := by
      rw [(C.over x hx).2,C.d.left_inv (C.over x hx).1]
    rw [eq] at h
    dsimp only [U,U',components,contracted]
    rw [h,hb]
  have hU := θ.smooth _ _ (C.argument_smooth hx a)
  have hU' := θ.smooth _ _ (C'.argument_smooth hx' b)
  have part (v : W) : fderiv ℝ (C.components U) (C.c x) (0,v) =
      fderiv ℝ (C.components U') (C.c x) (0,v) := by
    have j := (hasFDerivAt_const (𝕜 := ℝ) (C.c x).1 (C.c x).2).prodMk
      (hasFDerivAt_id (C.c x).2)
    have d := (C.components_smooth U hx hU).differentiableAt (by simp)
    have d' := (C.components_smooth U' hx hU').differentiableAt (by simp)
    have df := compAtImage d j rfl
    have df' := compAtImage d' j rfl
    exact DFunLike.congr_fun (df.fderiv.symm.trans (e.fderiv_eq.trans df'.fderiv)) v
  apply LinearMap.ext
  intro v
  have he : v = C.constant (C.frame hx v) x := by
    rw [C.constant_eq hx,LinearEquiv.symm_apply_apply]
  apply (C.frame hx).injective
  change C.frame hx (N.cov x U v) = C.frame hx (N.cov x U' v)
  rw [he,N.cov_formula C U hx hU,N.cov_formula C U' hx hU',ex]
  unfold partialComponent
  rw [part,part]

end ProductChart

namespace FiberConnection

variable (N : FiberConnection P)

/-- The first vertical jet, computed in the fiber connection. -/
def higgsJet (θ : AlmostHiggsField P) (x : X) (a : B) : Module.End ℂ (P.T10 x) :=
  let C := (product_at P x).choose
  let h := (product_at P x).choose_spec
  N.cov x (C.contracted θ (C.baseFrame (C.over _ h).1 a))

theorem jet_eq (θ : AlmostHiggsField P) (C : ProductChart P W) [FiniteDimensional ℂ W]
    (hx : x ∈ C.c.source) (a : B) :
    N.higgsJet θ x (C.argument a (P.f x)) = N.cov x (C.contracted θ a) := by
  let C' := (product_at P x).choose
  have h' : x ∈ C'.c.source := (product_at P x).choose_spec
  exact (C.contract_independent N θ C' hx h' a _ (C'.argument_center (C'.over x h').1 _).symm).symm

theorem jet_frame (hθ : RelativeField θ) (C : ProductChart P W) [FiniteDimensional ℂ W]
    (hx : x ∈ C.c.source) (a : B) (v : P.T10 x) :
    C.frame hx (N.higgsJet θ x (C.argument a (P.f x)) v) =
      verticalD (C.higgsLocal θ a) (C.c x) (C.frame hx v) +
      N.symbol C (C.c x) (C.frame hx v) (C.higgsLocal θ a (C.c x)) := by
  rw [N.jet_eq θ C hx a]
  exact C.contract_formula N hθ hx a v

theorem jet_section (hθ : RelativeField θ) (C : ProductChart P W) [FiniteDimensional ℂ W]
    (hs : s ∈ C.domain u) (a : B) (v : P.T10 (u.map s)) :
    C.frame (x := u.map s) hs (N.higgsJet θ (u.map s) (C.argument a s) v) =
      linearHiggs (N.symbol C) (C.higgsLocal θ a) (C.localGraph u) (C.d s)
        (C.frame (x := u.map s) hs v) := by
  have e := N.jet_frame hθ C (x := u.map s) hs a v
  rw [u.right,← C.point_eq hs] at e
  exact e

end FiberConnection
end NonlinearBKNMorphism.Linearization.Curved
