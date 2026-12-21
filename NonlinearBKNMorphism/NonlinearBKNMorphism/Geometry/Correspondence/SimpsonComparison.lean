import NonlinearBKNMorphism.Geometry.Correspondence.GeometricFunctor

/-!
# Changing the harmonic metrics of the geometric functor

The identity of path classes gives an isomorphism even when *both*
harmonic metrics are changed. The same argument identifies the
degree-zero comparison with the functor on its admissible arrows.
-/

noncomputable section
open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms

namespace NonlinearBKNMorphism.Graphs.Suspension

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 6

namespace PathCover.SimpsonGauges

open SimpsonRealization (totalMap totalMap_over totalMap_higgs_at)

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]
    {R : HiggsGerms.Reduction L} {T : HiggsGerms.Reduction M} {A : Sheets K}
    (P : SimpsonGauges R A) (Q : SimpsonGauges T A)

def transfer (f : L ⟶ M) : HiggsMorphisms.Hom P.object Q.object := by
  have h s v y := R.naturality A T R.regular T.regular f.val f.property s v y
  have hg := totalMap_higgs_at P.realization Q.realization f.val
    (fun s v y => (h s v y).1) (fun s v y => (h s v y).2)
  exact ⟨⟨totalMap P.realization Q.realization f.val,fun x => (hg x).1⟩,
    totalMap_over P.realization Q.realization f.val,fun x => (hg x).2⟩

theorem transfer_apply (f : L ⟶ M) (t : L.Total) :
    (P.transfer Q f).map (P.gauged.identify t) = Q.gauged.identify (f.val.onTotal t) := by
  change totalMap P.realization Q.realization f.val (P.realization.e t) =
    Q.realization.e (f.val.onTotal t)
  simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply]

variable {U : HiggsGerms.Reduction L} (W : SimpsonGauges U A)

theorem transfer_id (t : L.Total) :
    (P.transfer W (𝟙 L)).map (P.gauged.identify t) = W.gauged.identify t := by
  rw [P.transfer_apply]
  exact congrArg W.gauged.identify (Quot.inductionOn t fun _ => rfl)

def metricIso : P.object ≅ W.object where
  hom := P.transfer W (𝟙 L)
  inv := W.transfer P (𝟙 L)
  hom_inv_id := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := P.gauged.identify.surjective x
    change (W.transfer P (𝟙 L)).map ((P.transfer W (𝟙 L)).map (P.gauged.identify t)) = _
    rw [P.transfer_id,W.transfer_id]
    rfl
  inv_hom_id := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := W.gauged.identify.surjective x
    change (P.transfer W (𝟙 L)).map ((W.transfer P (𝟙 L)).map (W.gauged.identify t)) = _
    rw [W.transfer_id,P.transfer_id]
    rfl

end PathCover.SimpsonGauges

namespace SimpsonFamily

variable {K : KahlerBase.{0}} (P Q : SimpsonFamily K)
    (U : P.Frames) (V : (P.withReductions Q).Frames)

def metricComparison : P.geometric U ≅ (P.withReductions Q).geometric V :=
  NatIso.ofComponents (fun X => (U X).metricIso (V X)) (by
    intro X Y f
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := (U X).gauged.identify.surjective x
    change ((U Y).transfer (V Y) (𝟙 Y.base)).map
      (HiggsMorphisms.Hom.map ((P.geometric U).map f) ((U X).gauged.identify t)) =
      HiggsMorphisms.Hom.map (((P.withReductions Q).geometric V).map f)
        (((U X).transfer (V X) (𝟙 X.base)).map ((U X).gauged.identify t))
    have h₁ := congrArg ((U Y).transfer (V Y) (𝟙 Y.base)).map (P.geometric_map U f t)
    have h₂ := congrArg (HiggsMorphisms.Hom.map (((P.withReductions Q).geometric V).map f))
      ((U X).transfer_id (V X) t)
    exact (h₁.trans ((U Y).transfer_id (V Y) (f.val.onTotal t))).trans
      (h₂.trans ((P.withReductions Q).geometric_map V f t)).symm)

theorem metricComparison_apply (X : FlatBundle K) (t : X.base.Total) :
    HiggsMorphisms.Hom.map ((P.metricComparison Q U V).hom.app X)
      ((U X).gauged.identify t) = (V X).gauged.identify t :=
  (U X).transfer_id (V X) t

end SimpsonFamily
end NonlinearBKNMorphism.Graphs.Suspension
