import NonlinearBKNMorphism.Geometry.Vertical.IntrinsicDolbeault
import NonlinearBKNMorphism.Geometry.Vertical.FieldExtension
import NonlinearBKNMorphism.Geometry.Vertical.IntegrableVertical

/-!
# Smooth antiholomorphic germs and the vertical operator on tangent vectors

Every antiholomorphic tangent vector has a smooth local extension.
Hence the projected bracket determines a pointwise operator, with
the same formula in every product chart.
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

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex Graphs Subfibrations

local instance smoothBaseGerm : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (D : QuotientDbar P) {x : X} (U : (q : X) → P.T10 q)



private def liftedPair (C : ProductChart P W) (r : B × W) (q : X) : B × W :=
  (I • r.1,I • (r.2 - (2:ℂ) • antiSymbol C D (C.c q) r.1))

private theorem liftedPair_exists (C : ProductChart P W) (r : B × W) (q : X)
    (h : q ∈ C.c.source) : ∃ a : antiPlane P D q,
      mfderiv IX IW C.c q (vr a.val) = r ∧
      mfderiv IX IW C.c q (vi a.val) = liftedPair D C r q := by
  obtain ⟨s,hs⟩ := (chart_inverse C h).2 r
  obtain ⟨t,ht⟩ := (chart_inverse C h).2 (liftedPair D C r q)
  refine ⟨⟨vec s t, (anti_iff_chart C D h _).mpr ?_⟩,hs,ht⟩
  rw [vr_vec,vi_vec,hs,ht]
  refine ⟨rfl,?_⟩
  let a := antiSymbol C D (C.c q) r.1
  change (2:ℂ)⁻¹ • (r.2 + I • I • (r.2 - (2:ℂ) • a)) = a
  rw [smul_smul,I_mul_I,neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,inv_smul_smul₀ (by norm_num)]

theorem anti_extension (C : ProductChart P W) (h : x ∈ C.c.source) (a : antiPlane P D x) :
    ∃ A : (q : X) → antiPlane P D q, A x = a ∧ SmoothComplexAt B V (fun q => (A q).val) x := by
  classical
  let r : B × W := mfderiv IX IW C.c x (vr a.val)
  let A (q : X) : antiPlane P D q :=
    if hq : q ∈ C.c.source then (liftedPair_exists D C r q hq).choose else 0
  have e (q : X) (hq : q ∈ C.c.source) :
      mfderiv IX IW C.c q (vr (A q).val) = r ∧
        mfderiv IX IW C.c q (vi (A q).val) = liftedPair D C r q := by
    unfold A
    rw [dite_eq_left hq]
    exact (liftedPair_exists D C r q hq).choose_spec
  have he : vr (A x).val = vr a.val := (chart_inverse C h).1 (e x h).1
  refine ⟨A,Subtype.ext (vec_ext he ?_),tangent_smooth C h _ (fun _ => r)
    (fun q hq => (e q hq).1) contMDiffAt_const,
    tangent_smooth C h _ (liftedPair D C r) (fun q hq => (e q hq).2) ?_⟩
  · have eq (b : antiPlane P D x) : vi b.val = Sections.inducedJ P D x (vr b.val) :=
      by
        apply (mem_antiPlane_iff P D x _ _).mp
        rw [show vec (vr b.val) (vi b.val) = b.val from vec_ext rfl rfl]
        exact b.property
    rw [eq,eq,he]
  · let F (y : B × W) := (I • r.1,I • (r.2 - (2:ℂ) • antiSymbol C D y r.1))
    have hd : ContDiffAt ℝ ∞ F (C.c x) :=
      contDiffAt_const.prodMk ((contDiffAt_const.sub
        (((antiSymbol_smooth C D h).clm_apply contDiffAt_const).const_smul (2:ℂ))).const_smul I)
    exact (contMDiffAt_iff_contDiffAt.mpr hd).comp x (C.chartAt h)

theorem verticalDbar_chart (C : ProductChart P W) (h : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : antiPlane P D x) :
    C.frame h (verticalDbar D U x a) =
      canonical (E := B × V) C D id U x (vr a.val) (vi a.val) := by
  obtain ⟨A,rfl,hA⟩ := anti_extension D C h a
  exact verticalDbar_framed D A U C h hA hU

/-- The (0,1) component of the constructed connection is the
intrinsic projected bracket on the total space. -/
theorem verticalDbar_eq_anti (K : Native.FiberConnection P W)
    (hK : K.FiberDolbeault) (T : AlmostConnection P)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : antiPlane P D x) :
    verticalDbar D U x a = K.anti (E := B × V) T D id U x (vr a.val) (vi a.val) := by
  let C := K.chart x
  have h := K.mem x
  have d := (smooth_components C h U hU).mdifferentiableAt (by simp)
  have ha : vi a.val = Sections.inducedJ P D x (vr a.val) := by
    apply (mem_antiPlane_iff P D x _ _).mp
    rw [show vec (vr a.val) (vi a.val) = a.val from vec_ext rfl rfl]
    exact a.property
  apply (C.frame h).injective
  rw [verticalDbar_chart D U C h hU]
  symm
  apply K.anti_frame T D id U hK x h mdifferentiableAt_id d
  rw [mfderiv_id]
  exact ha

open ComplexCoordinates

/-- Lemma 2.13, without a choice of connection: integrability supplies
the atlas in which the projected bracket is the ordinary Dolbeault
derivative of the fiber components. -/
theorem verticalDbar_holomorphic (hD : BracketClosed B V (antiPlane P D)) :
    ∃ C : BaseCover (dolbeaultJ P D), ∃ hC : C.toCover.Smooth,
      ∀ i x (hx : x ∈ (C.atPoint i).e.source) (τ : ∀ y, P.T10 y),
        SmoothComplexAt B V (fun y => (τ y).val) x →
        ∀ a : antiPlane P D x,
          (C.product hC i).frame hx (verticalDbar D τ x a) =
            splitC (V := V) false
              (mfderiv IX 𝓘(ℝ,V) (components (C.product hC i) id τ) x (vr a.val))
              (mfderiv IX 𝓘(ℝ,V) (components (C.product hC i) id τ) x (vi a.val)) := by
  obtain ⟨C,hC⟩ := DolbeaultModel.base_atlas P D hD
  refine ⟨C,hC,?_⟩
  intro i y hy τ hτ a
  rw [verticalDbar_chart D τ (C.product hC i) hy hτ]
  exact canonical_holomorphic D id τ C hC i hy _ _

end NonlinearBKNMorphism.Vertical.Native
