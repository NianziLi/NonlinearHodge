import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FaithfulHiggsFunctor

/-!
# The faithful functor of Theorem 1.4

Use the harmonic family and functor of Proposition 5.22 of the first
paper. On fixed sheets, changing the harmonic reductions gives a natural
isomorphism by the original identity maps of the path suspensions.
-/

noncomputable section
open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms

namespace NonlinearBKNMorphism.Graphs.Suspension

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxSynthPendingDepth 6

structure SimpsonFamily (K : KahlerBase.{0}) where
  sheets : Sheets K
  baseForm : Form K.S
  reduction : ∀ X : ReductiveOfKahlerType K, Reduction X
  compatible : ∀ X, (reduction X).ωS = baseForm ∧ FromMetric X (reduction X)

namespace SimpsonFamily

theorem exists_family (K : KahlerBase.{0}) : Nonempty (SimpsonFamily K) := by
  obtain ⟨_,A,ω,R,_,h,_⟩ := nonlinearHodgeFunctor K
  exact ⟨A,ω,R,h⟩

def harmonic (K : KahlerBase.{0}) : SimpsonFamily K := Classical.choice (exists_family K)

variable {K : KahlerBase.{0}} (P : SimpsonFamily K) {X Y : ReductiveOfKahlerType K}

theorem smooth (X : ReductiveOfKahlerType K) :
    RegularCoefficients X (P.reduction X) :=
  regular_coefficients X _

def operators : ReductiveOfKahlerType K ⥤ HiggsGerms.Object K :=
  simpsonFunctor P.sheets P.reduction (fun X => (P.reduction X).regular)

instance : P.operators.Faithful := by unfold operators; infer_instance

theorem onTotal (f : X ⟶ Y) (t : X.Total) :
    HiggsGerms.Hom.map (P.operators.map f) t = f.val.onTotal t := rfl

theorem onFiber (f : X ⟶ Y) (p : K.Cover) (y : X.Y.carrier) :
    HiggsGerms.Hom.map (P.operators.map f) (X.bracket p y) =
      Y.bracket p (f.val.ψ y) := rfl

theorem faithful (K : KahlerBase.{0}) :
    ∃ H : ReductiveOfKahlerType K ⥤ HiggsGerms.Object K, H.Faithful :=
  ⟨(harmonic K).operators,inferInstance⟩

/-- The comparison is canonical for any second choice of reduction,
using the sheets of the first family. -/
def withReductions (Q : SimpsonFamily K) : SimpsonFamily K :=
  { Q with sheets := P.sheets }

private def change (Q : SimpsonFamily K) (X : ReductiveOfKahlerType K) :
    P.operators.obj X ⟶ (P.withReductions Q).operators.obj X :=
  (P.reduction X).lift (Q.reduction X) P.sheets (P.reduction X).regular
    (Q.reduction X).regular (show X ⟶ X from 𝟙 X).val (show X ⟶ X from 𝟙 X).property

private theorem change_apply (Q : SimpsonFamily K) (X : ReductiveOfKahlerType K) (t : X.Total) :
    HiggsGerms.Hom.map (P.change Q X) t = t :=
  Quot.inductionOn t fun _ => rfl

def comparison (Q : SimpsonFamily K) :
    P.operators ≅ (P.withReductions Q).operators :=
  NatIso.ofComponents (fun X =>
    { hom := P.change Q X
      inv := (P.withReductions Q).change P X
      hom_inv_id := by
        apply HiggsGerms.Hom.ext
        intro t
        exact Quot.inductionOn (show X.Total from t) fun _ => rfl
      inv_hom_id := by
        apply HiggsGerms.Hom.ext
        intro t
        exact Quot.inductionOn (show X.Total from t) fun _ => rfl })
    (by
      intro X Y f
      apply HiggsGerms.Hom.ext
      intro t
      exact Quot.inductionOn (show X.Total from t) fun _ => rfl)

theorem comparison_apply (Q : SimpsonFamily K) (X : ReductiveOfKahlerType K) (t : X.Total) :
    HiggsGerms.Hom.map ((P.comparison Q).hom.app X) t = t := P.change_apply Q X t

end SimpsonFamily
end NonlinearBKNMorphism.Graphs.Suspension
