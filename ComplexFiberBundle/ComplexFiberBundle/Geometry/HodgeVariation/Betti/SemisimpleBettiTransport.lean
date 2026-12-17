import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiSubmersion
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasDiffeomorph

/-! # Differential comparison of the two native tangent sequences

The identity of the underlying topological space becomes a real
diffeomorphism. Its differential has to be applied when comparing
splittings written in the two native coordinate systems.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

namespace IntegrableAtlas

variable {M : ComplexManifold.{u}} {K : M.carrier → M.model →ₗ[ℝ] M.model}
  (c : IntegrableAtlas M K)

local notation "IM" => 𝓘(ℝ,M.model)
local notation "IA" => 𝓘(ℝ,c.manifold.model)

def change (x : M.carrier) : M.model →L[ℝ] c.manifold.model :=
  mfderiv IM IA c.realDiffeomorph x

theorem change_bijective (x : M.carrier) : Function.Bijective (c.change x) := by
  have smooth : (c.chart x).MDifferentiable IM IM :=
    ⟨fun z hz => ((c.forward x z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun z hz => ((c.inverse x z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have he : (c.change x : M.model → M.model) = fun v => mfderiv IM IM (c.chart x) x v :=
    funext (c.realDiffeomorph_derivative x)
  change Function.Bijective (c.change x : M.model → M.model)
  rw [he]
  exact smooth.mfderiv_bijective (c.mem x)

/-- The differential of any holomorphic map out of the new atlas, expressed
back in the original tangent coordinates. -/
theorem change_apply (N : ComplexManifold.{u}) {f : c.manifold.carrier → N.carrier}
    {x : M.carrier} (hf : MDifferentiableAt 𝓘(ℂ,c.manifold.model) 𝓘(ℂ,N.model) f
      (show c.manifold.carrier from x)) (v : M.model) :
    mfderiv 𝓘(ℂ,c.manifold.model) 𝓘(ℂ,N.model) f (show c.manifold.carrier from x) (c.change x v) =
    mfderiv IM 𝓘(ℝ,N.model) (f ∘ c.realDiffeomorph) x v := by
  have hd := ChernConnection.mfderiv_real_of_holomorphic hf
  have dt : MDifferentiableAt IM IA c.realDiffeomorph x :=
    c.realDiffeomorph.contMDiffAt.mdifferentiableAt (by simp)
  have e := mfderiv_comp_apply (f := c.realDiffeomorph) x hd.mdifferentiableAt dt v
  rw [c.realDiffeomorph_apply, hd.mfderiv] at e
  exact e.symm

end IntegrableAtlas

namespace VariationAtlas

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IA" => 𝓘(ℝ,ComplexManifold.model (a.bettiSpace h))

theorem transport_gm (x : D.total.carrier) (μ : S.model) :
    (a.bettiAtlas h).change x ((a.descend x).gm.val μ) = (a.bettiLift h x).val μ := by
  have hp := a.leaf_horizontal h x
  have hd := (a.horizontal_holomorphic h hp).self_of_nhds
  have dt : MDifferentiableAt IX IA (a.bettiAtlas h).realDiffeomorph x :=
    (a.bettiAtlas h).realDiffeomorph.contMDiffAt.mdifferentiableAt (by simp)
  have hσ := hp.2.self_of_nhds.2
  have e := mfderiv_comp_apply_of_eq (D.projection x) dt
    (hσ.1.mdifferentiableAt (by simp)) hp.1 μ
  have he : mfderiv IB IA (a.bettiSection h (a.leaf h x)) (D.projection x) μ =
      (a.bettiAtlas h).change x ((a.descend x).gm.val μ) := by
    have hμ := hσ.2 μ
    rw [hp.1] at hμ
    exact e.trans (congrArg ((a.bettiAtlas h).change x) hμ)
  rw [(ChernConnection.mfderiv_real_of_holomorphic hd).mfderiv] at he
  exact he.symm

theorem transport_projection (x : D.total.carrier) (v : D.total.model) :
    mfderiv 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h)) 𝓘(ℂ,S.model)
      (a.bettiProjection h) (show (a.bettiSpace h).carrier from x)
      ((a.bettiAtlas h).change x v) = proj (D := D) x v := by
  have eq := (a.bettiAtlas h).change_apply S (f := a.bettiProjection h) (x := x)
    ((a.bettiProjection h).holomorphic x) v
  have hπ : mfderiv IX IB D.projection x v = proj (D := D) x v := by
    rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv]
    rfl
  exact eq.trans hπ

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
