import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleCompatiblePatch

/-! # Smoothness of the intrinsic normalized twist and its inverse

Smoothness is tested on arbitrary parameter manifolds by viewing each
vertical tangent vector as a tangent vector of the total space.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3200000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace T] [ChartedSpace H T]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)

abbrev SmoothVerticalAt (I : ModelWithCorners ℝ E H) (f : T → D.total.carrier)
    (b : ∀ t, NativeVertical D (f t)) (p : T) : Prop :=
  ContMDiffAt I TX ∞ (fun t => (⟨f t,(b t).val⟩ : TangentBundle IX D.total.carrier)) p

namespace VariationAtlas

variable (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)
  {I : ModelWithCorners ℝ E H} {f : T → D.total.carrier} {p : T}
  {b : ∀ t, NativeVertical D (f t)}

theorem B_smooth (hb : SmoothVerticalAt I f b p) :
    SmoothVerticalAt I f (fun t => (a.descend (f t)).B (b t)) p := by
  have he : (fun t => (a.descend (f t)).B (b t)) = (fun t => Complex.I • b t) :=
    funext fun t => (a.laws (f t)).dolbeault _
  rw [he]
  exact tangent_I_smooth_along (M := D.total) (w := fun t => (b t).val) hb

include h

theorem A_smooth (hb : SmoothVerticalAt I f b p) :
    SmoothVerticalAt I f (fun t => (a.descend (f t)).A (b t)) p := by
  obtain ⟨i,hi,P,hP⟩ := h (f p)
  have hf := (tangent_smooth_along_iff (M := D.total) (w := fun t => (b t).val)
    (f := f) (I := I) (x := p)).mp hb |>.1
  have hx := (a.compatible_marking P hP.self_of_nhds).1
  apply P.marking.vertical_smooth (w := fun t => ((a.descend (f t)).A (b t)).val) hx hf
  · apply Eventually.of_forall
    intro t
    rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic (f t))).mfderiv]
    exact ((a.descend (f t)).A (b t)).property
  · have hd := P.marking.betti_derivative_smooth (w := fun t => (b t).val) (f := f) hx hb
    apply (P.J.contMDiffAt.comp p hd).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually hP] with t ht
    exact a.compatible_A P ht (b t)

theorem twist_smooth (hb : SmoothVerticalAt I f b p) :
    SmoothVerticalAt I f (fun t => (a.laws (f t)).twist (b t)) p := by
  have hab := a.A_smooth h (a.B_smooth hb)
  have hadd := tangent_add_smooth_along (M := D.total) (v := fun t => (b t).val)
    (w := fun t => ((a.descend (f t)).A ((a.descend (f t)).B (b t))).val) hb hab
  exact tangent_smul_smooth_along (M := D.total)
    (contMDiffAt_const (c := (Real.sqrt 2)⁻¹)) hadd

theorem twist_inverse_smooth (hb : SmoothVerticalAt I f b p) :
    SmoothVerticalAt I f (fun t => (a.laws (f t)).twist.symm (b t)) p := by
  have hab := a.A_smooth h (a.B_smooth hb)
  have hsub := tangent_sub_smooth_along (M := D.total) (v := fun t => (b t).val)
    (w := fun t => ((a.descend (f t)).A ((a.descend (f t)).B (b t))).val) hb hab
  exact tangent_smul_smooth_along (M := D.total)
    (contMDiffAt_const (c := (Real.sqrt 2)⁻¹)) hsub

theorem twist_smooth_iff : SmoothVerticalAt I f (fun t => (a.laws (f t)).twist (b t)) p ↔
    SmoothVerticalAt I f b p := by
  refine ⟨fun ht => ?_,a.twist_smooth h⟩
  simpa only [LinearEquiv.symm_apply_apply] using a.twist_inverse_smooth h ht

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
