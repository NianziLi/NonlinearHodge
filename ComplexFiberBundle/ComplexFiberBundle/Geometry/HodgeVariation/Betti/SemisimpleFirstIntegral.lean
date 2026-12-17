import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiTransport
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiLabel
import ComplexFiberBundle.Geometry.ParallelTransport.FirstIntegralPlaques

/-! # Holomorphic first integrals of the Betti splitting

All labels can use the same target even when the individual Betti patches
use different real vector spaces. The dimension is determined by the
two original manifolds and the submersion property.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1900000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches) (o : D.total.carrier)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "IZ" => 𝓘(ℝ,ComplexManifold.model (labelSpace D o))
local notation "JZ" => 𝓘(ℂ,ComplexManifold.model (labelSpace D o))

theorem common_label_equiv (P : BettiPatch D V) {x : D.total.carrier}
    (hc : a.CompatibleAt P x) :
    ∃ L : V ≃L[ℝ] (labelSpace D o).model, ∀ v, L (P.J v) = Complex.I • L v := by
  obtain ⟨L,hL⟩ := a.exists_label_equiv P hc
  obtain ⟨T⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    ((labelSpace_finrank D x).trans (labelSpace_finrank D o).symm)
  let U : (labelSpace D x).model ≃L[ℝ] (labelSpace D o).model :=
    ⟨T.restrictScalars ℝ,T.toContinuousLinearEquiv.continuous,
      T.toContinuousLinearEquiv.symm.continuous⟩
  refine ⟨L.trans U,?_⟩
  intro v
  change T (L (P.J v)) = Complex.I • T (L v)
  rw [hL,map_smul]

variable (P : BettiPatch D V) (L : V ≃L[ℝ] (labelSpace D o).model)
  (hL : ∀ v, L (P.J v) = Complex.I • L v)
  {x : D.total.carrier}

def label : (a.bettiSpace h).carrier → (labelSpace D o).carrier := L ∘ P.marking.betti

theorem label_real (hc : a.CompatibleAt P x) :
    HasMFDerivAt IX IZ (L ∘ P.marking.betti) x (L.toContinuousLinearMap.comp (P.db x)) := by
  have hd : HasMFDerivAt IV IZ L (P.marking.betti x) L.toContinuousLinearMap :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  exact hd.comp x ((P.marking.betti_smooth (a.compatible_marking P hc).1).mdifferentiableAt
    (by simp)).hasMFDerivAt

include hL

theorem label_holomorphic (hc : a.CompatibleAt P x) :
    MDifferentiableAt JA JZ (a.label h o P L) (show (a.bettiSpace h).carrier from x) := by
  have hd := a.label_real o P L hc
  apply (a.bettiAtlas h).holomorphicAt_from (labelSpace D o)
    (L ∘ P.marking.betti) x hd.mdifferentiableAt
  intro v
  change mfderiv IX IZ (L ∘ P.marking.betti) x (a.bettiJ x v) =
    Complex.I • (show (labelSpace D o).model from mfderiv IX IZ (L ∘ P.marking.betti) x v)
  rw [hd.mfderiv]
  change L (P.db x (a.bettiJ x v)) = Complex.I • L (P.db x v)
  rw [a.bettiJ_marked P hc]
  exact hL _

theorem label_deriv (hc : a.CompatibleAt P x) (v : D.total.model) :
    mfderiv JA JZ (a.label h o P L) (show (a.bettiSpace h).carrier from x)
      ((a.bettiAtlas h).change x v) = L (P.db x v) := by
  have eq := (a.bettiAtlas h).change_apply (labelSpace D o) (x := x)
    (f := a.label h o P L) (a.label_holomorphic h o P L hL hc) v
  have he : mfderiv IX IZ (L ∘ P.marking.betti) x v = L (P.db x v) := by
    rw [(a.label_real o P L hc).mfderiv]
    rfl
  exact eq.trans he

theorem label_kernel (hc : a.CompatibleAt P x) :
    LinearMap.ker (mfderiv JA JZ (a.label h o P L)
      (show (a.bettiSpace h).carrier from x)).toLinearMap = LinearMap.range (a.bettiLift h x).val := by
  ext w
  obtain ⟨v,rfl⟩ := ((a.bettiAtlas h).change_bijective x).surjective w
  erw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,a.label_deriv h o P L hL hc,
    LinearMap.mem_range]
  have eq : L (P.db x v) = 0 ↔ ∃ μ : S.model, (a.descend x).gm.val μ = v := by
    exact (L.map_eq_zero_iff).trans
      (a.gm_horizontal_iff P.marking (a.compatible_marking P hc) v).symm
  erw [eq]
  apply exists_congr
  intro μ
  erw [← a.transport_gm h x μ]
  exact ((a.bettiAtlas h).change_bijective x).injective.eq_iff.symm

theorem label_surjective (hc : a.CompatibleAt P x) :
    Function.Surjective (mfderiv JA JZ (a.label h o P L)
      (show (a.bettiSpace h).carrier from x)) := by
  intro z
  obtain ⟨i,hi,⟨c⟩⟩ := hc
  obtain ⟨v,hv⟩ := c.vertical_surjective (L.symm z)
  refine ⟨(a.bettiAtlas h).change x v.val,?_⟩
  erw [a.label_deriv h o P L hL ⟨i,hi,⟨c⟩⟩,hv,L.apply_symm_apply]

omit hL in
theorem betti_first_integral (x : D.total.carrier) :
    Nonempty (FirstIntegral (X := a.bettiSpace h) (B := S) (f := a.bettiProjection h)
      (a.bettiLift h) (labelSpace D o) x) := by
  obtain ⟨i,hi,Q,hQ⟩ := h x
  obtain ⟨T,hT⟩ := a.common_label_equiv o Q hQ.self_of_nhds
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp hQ
  exact ⟨⟨U,hu,hx,a.label h o Q T,
    fun _ hy => a.label_holomorphic h o Q T hT (hU hy),
    fun _ hy => a.label_kernel h o Q T hT (hU hy),
    a.label_surjective h o Q T hT (hU hx)⟩⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
