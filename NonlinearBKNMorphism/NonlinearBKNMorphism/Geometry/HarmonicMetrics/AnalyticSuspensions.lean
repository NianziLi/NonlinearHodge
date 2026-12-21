import NonlinearBKNMorphism.Geometry.HarmonicMetrics.BasedUniversalCover
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticFiberAction

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Lemma511
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)

def analyticMonodromy : B.Loops →* p.G.carrier :=
  p.e.toMonoidHom.comp (X.ρ.comp B.basedAut.toMonoidHom)

theorem analyticTranslation (γ : B.Loops) (y : X.Y.carrier) :
    let _ := X.analyticAction p
    X.analyticMonodromy p γ • y = X.act (X.ρ (B.basedAut γ)) y := by
  let _ := X.analyticAction p
  change X.act (p.e.symm (p.e (X.ρ (B.basedAut γ)))) y = _
  rw [p.e.symm_apply_apply]

/-- The suspension formed with the analytic group and the actual simply
connected path covering has precisely the original underlying quotient. -/
def analyticSuspension :
    let _ := X.analyticAction p
    let _ := B.pathAction
    X.Total ≃ FlatTotal B.Paths (X.analyticMonodromy p) X.Y.carrier := by
  let _ := X.analyticAction p
  let _ := B.pathAction
  let ρ := X.analyticMonodromy p
  refine {
    toFun := Quot.lift (fun q => xRep ρ (B.toPaths q.1) q.2) ?_
    invFun := Quotient.lift (fun q : B.Paths × X.Y.carrier =>
      X.bracket (B.toPaths.symm q.1) q.2) ?_
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨a,y⟩ _ ⟨γ,rfl⟩
    obtain ⟨δ,rfl⟩ := B.basedAut.surjective γ
    apply Eq.symm
    apply Quotient.sound
    refine ⟨δ,?_⟩
    change (δ • B.toPaths a, X.analyticMonodromy p δ • y) =
      (B.toPaths (B.deck (B.basedAut δ) a),X.act (X.ρ (B.basedAut δ)) y)
    rw [B.toPaths_deck, X.analyticTranslation]
  · rintro ⟨a,y⟩ ⟨b,z⟩ ⟨γ,hγ⟩
    change (γ • b,X.analyticMonodromy p γ • z) = (a,y) at hγ
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hγ
    apply Eq.symm
    apply Quot.sound
    refine ⟨B.basedAut γ,?_⟩
    change (B.toPaths.symm (γ • b),X.analyticMonodromy p γ • z) =
      (B.deck (B.basedAut γ) (B.toPaths.symm b), X.act (X.ρ (B.basedAut γ)) z)
    rw [X.analyticTranslation]
    apply Prod.ext _ rfl
    apply B.toPaths.injective
    exact (B.toPaths.apply_symm_apply (γ • b)).trans
      ((B.toPaths_deck γ (B.toPaths.symm b)).trans
        (congrArg (γ • ·) (B.toPaths.apply_symm_apply b))).symm
  · intro q
    exact Quot.inductionOn q fun _ => rfl
  · intro q
    exact Quotient.inductionOn q fun _ => rfl

theorem analyticSuspension_bracket (a : B.Cover) (y : X.Y.carrier) :
    let _ := X.analyticAction p
    let _ := B.pathAction
    X.analyticSuspension p (X.bracket a y) =
      xRep (X.analyticMonodromy p) (B.toPaths a) y := rfl

theorem analyticSuspension_onTotal {Y : ReductiveOfKahlerType B}
    (q : Y.G.AnalyticPresentation) (F : FlatMorphism X Y) (a : B.Paths) (y : X.Y.carrier) :
    let _ := X.analyticAction p
    let _ := Y.analyticAction q
    let _ := B.pathAction
    Y.analyticSuspension q (F.onTotal ((X.analyticSuspension p).symm
      (xRep (X.analyticMonodromy p) a y))) =
        xRep (Y.analyticMonodromy q) a (F.ψ y) := rfl

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
end
