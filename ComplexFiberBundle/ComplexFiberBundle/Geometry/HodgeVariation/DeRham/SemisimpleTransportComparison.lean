import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimplePullHorizontal
import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFromHorizontalProducts
import ComplexFiberBundle.Geometry.FlatBundles.CompletePrincipalMonodromy

/-! # Parallel transport under a comparison of horizontal products

A comparison intertwining the splittings is an isomorphism of complete
bundles. Naturality of monodromy gives the corresponding equality of
transport maps on the original geometric fibers, including based loops.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

set_option synthInstance.maxHeartbeats 60000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 450000

universe u

namespace CompleteBundle

variable {S : ComplexManifold.{u}} (P : CompleteBundle S)

/-- Transport along a path class, expressed on the original fibers. -/
def geometricTransport {s t : FundamentalGroupoid S.carrier} (a : s ⟶ t)
    (x : {x : P.total.carrier // P.projection.toFun x = s.as}) :
    {x : P.total.carrier // P.projection.toFun x = t.as} :=
  P.originalFiberFrame t.as
    ((((monodromy (B := S)).obj P).map a).toFun ((P.originalFiberFrame s.as).symm x))

variable {P} {Q : CompleteBundle S} (m : P ⟶ Q)

private theorem frame_map (s : FundamentalGroupoid S.carrier) (y : P.fiber.carrier) :
    (Q.originalFiberFrame s.as ((((monodromy (B := S)).map m).app s).toFun y)).val =
      m.val.toFun (P.originalFiberFrame s.as y).val := by
  let z : {x : Q.total.carrier // Q.projection.toFun x = s.as} :=
    ⟨m.val.toFun (P.originalFiberFrame s.as y).val,
      (m.property.1 _).trans (P.originalFiberFrame s.as y).property⟩
  have h : (((monodromy (B := S)).map m).app s).toFun y =
      (Q.originalFiberFrame s.as).symm z := rfl
  rw [h, Equiv.apply_symm_apply]

/-- A morphism of complete bundles commutes with transport on geometric fibers. -/
theorem geometricTransport_map {s t : FundamentalGroupoid S.carrier} (a : s ⟶ t)
    (x : {x : P.total.carrier // P.projection.toFun x = s.as}) :
    m.val.toFun (P.geometricTransport a x).val =
      ((Q).geometricTransport a ⟨m.val.toFun x.val, (m.property.1 _).trans x.property⟩).val := by
  let N := (monodromy (B := S)).map m
  let U := (monodromy (B := S)).obj P
  let V := (monodromy (B := S)).obj Q
  let y := (P.originalFiberFrame s.as).symm x
  let z : {x : Q.total.carrier // Q.projection.toFun x = s.as} :=
    ⟨m.val.toFun x.val, (m.property.1 _).trans x.property⟩
  have start : (N.app s).toFun y = (Q.originalFiberFrame s.as).symm z := by
    apply (Q.originalFiberFrame s.as).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (frame_map m s y).trans
      (congrArg (fun w => m.val.toFun w.val) ((P.originalFiberFrame s.as).apply_symm_apply x))
  have nat : (N.app t).toFun ((U.map a).toFun y) = (V.map a).toFun ((N.app s).toFun y) :=
    congrArg (fun k : U.obj s ⟶ V.obj t => k.toFun y) (N.naturality a)
  have finish := frame_map m t ((U.map a).toFun y)
  rw [nat, start] at finish
  exact finish.symm

end CompleteBundle

namespace HorizontalProducts

variable {M X S Y : ComplexManifold.{u}} {ι : Type u}
  {p : M.carrier → S.carrier} {π : X.carrier → S.carrier}
  {σ : ∀ x, TangentSequence.HorizontalLift (E := M.model) (B := S.model) p x}
  {τ : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π x}
  (A : HorizontalProducts X S Y π τ ι)
  (e : M.carrier ≃ₜ X.carrier)
  (he : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,X.model) e)
  (he' : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,M.model) e.symm)
  (over : ∀ x, π (e x) = p x)
  (transport : ∀ x (μ : S.model), mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,X.model) e x ((σ x).val μ) =
    (τ (e x)).val μ)

include A in
theorem projection_holomorphic : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) π := by
  intro x
  let i := A.indexAt (π x)
  have hx : x ∈ (A.chart i).source := (A.chart i).mem_source.mpr (A.covers _)
  apply (mdifferentiableAt_fst.comp x (A.forward i x hx)).congr_of_eventuallyEq
  exact ((A.chart i).coe_fst_eventuallyEq_proj hx).symm

local notation "C" => (A.pullComparison e he he' over transport)
local notation "P" => (toCompleteBundle C (projection_holomorphic C))
local notation "Q" => (A.toCompleteBundle A.projection_holomorphic)

/-- The comparison and its inverse preserve the actual tangent splittings. -/
def pullComparisonIso : P ≅ Q where
  hom := ⟨⟨e,he⟩, over, transport⟩
  inv := ⟨⟨e.symm,he'⟩, fun z => (over (e.symm z)).symm.trans
    (congrArg π (e.apply_symm_apply z)), inverse_horizontal e he he' transport⟩
  hom_inv_id := CompleteBundle.Hom.ext fun x => e.symm_apply_apply x
  inv_hom_id := CompleteBundle.Hom.ext fun x => e.apply_symm_apply x

/-- The induced natural isomorphism on all path classes. -/
def pullComparisonMonodromy :
    (CompleteBundle.monodromy (B := S)).obj P ≅ (CompleteBundle.monodromy (B := S)).obj Q :=
  (CompleteBundle.monodromy (B := S)).mapIso (A.pullComparisonIso e he he' over transport)

theorem pullComparison_transport {s t : FundamentalGroupoid S.carrier} (a : s ⟶ t)
    (x : M.carrier) (hx : p x = s.as) :
    e ((P).geometricTransport a ⟨x,hx⟩).val =
      ((Q).geometricTransport a ⟨e x,(over x).trans hx⟩).val :=
  CompleteBundle.geometricTransport_map (A.pullComparisonIso e he he' over transport).hom a ⟨x,hx⟩

/-- Intertwining for transport along any continuous path. -/
theorem pullComparison_path {s t : S.carrier} (γ : Path s t) (x : M.carrier) (hx : p x = s) :
    e ((P).geometricTransport (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)
      ⟨x,hx⟩).val =
      ((Q).geometricTransport (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)
        ⟨e x,(over x).trans hx⟩).val :=
  A.pullComparison_transport e he he' over transport
    (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧) x hx

/-- The comparison conjugates the based monodromy actions on the original fibers. -/
theorem pullComparison_loop {s : S.carrier} (ℓ : FundamentalGroup S.carrier s)
    (x : M.carrier) (hx : p x = s) :
    e ((P).geometricTransport ℓ.asHom ⟨x,hx⟩).val =
      ((Q).geometricTransport ℓ.asHom ⟨e x,(over x).trans hx⟩).val :=
  A.pullComparison_transport e he he' over transport ℓ.asHom x hx

end HorizontalProducts

end NonlinearHodge.PaperGeometry.FlatCharts
