import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity
import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open private asRealPair baseAxis derivativeValue frameCoordinate frameOnto
  reductionD associated_relative
  from ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
  (i : Reduction.WeakReduction π J K D R)
  (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
  (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
  (hh : ∀ r b, A.horizontal (i.inc r) b = i.di r (AK.horizontal r b))
  (η : RelativeKahlerOn Q) (μ : Y.carrier → K →L[ℝ] ℝ) (θ : Y.carrier → Form Y.model)
  (hInd : ∀ (r : R) (y : Y.carrier) (a b : D × Y.model),
    η.form (Q.q (i.inc r,y))
      (productD ℝ D Y.model X.model (fun z : R × Y.carrier => Q.q (i.inc z.1,z.2)) r y a)
      (productD ℝ D Y.model X.model (fun z : R × Y.carrier => Q.q (i.inc z.1,z.2)) r y b) =
      symplecticCoupling AK.form μ θ r y a b)

include hh hInd in
/-- The mixed component vanishes on the horizontal lift. Both chart
derivatives of the pairing in the fiber direction are derivatives of
the zero function, by linearity and the connection equation. -/
private theorem orthogonal_at_frame (r : R) (y : Y.carrier) (b : S.model) :
    tangentD ℂ X.model S.model Q.f (Q.q (i.inc r,y))
      (((smoothAssociated Q A).val (Q.q (i.inc r,y))).val b) = b ∧
    ∀ v : X.model, tangentD ℂ X.model S.model Q.f (Q.q (i.inc r,y)) v = 0 →
      η.form (Q.q (i.inc r,y))
        (((smoothAssociated Q A).val (Q.q (i.inc r,y))).val b) v = 0 := by
  let p := i.inc r
  let x := Q.q (p,y)
  let T : (P.model × Y.model) →L[ℂ] X.model :=
    mfderiv ((𝓘(ℂ,P.model)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,X.model) Q.q (p,y)
  let z : X.model := ((smoothAssociated Q A).val x).val b
  have hd := (asRealPair (Q.holQ (p,y))).comp p
    (baseAxis (U := P.model) (V := Y.model) p y)
  have hz : z = T (A.horizontal p b,0) := by
    have he : tangentD ℝ P.model X.model (fun a : P.carrier => Q.q (a,y)) p
        (A.horizontal p b) = T (A.horizontal p b,0) :=
      derivativeValue hd (A.horizontal p b)
    exact ((smoothAssociated Q A).property.2 p y b).trans he
  change tangentD ℂ X.model S.model Q.f x z = b ∧
    ∀ v : X.model, tangentD ℂ X.model S.model Q.f x v = 0 →
      η.form x z v = 0
  constructor
  · exact ((smoothAssociated Q A).val x).property b
  · intro v hv
    obtain ⟨w,hw⟩ := (frameCoordinate Q p y).2 v hv
    let W := productD ℝ D Y.model X.model (fun a : R × Y.carrier => Q.q (i.inc a.1,a.2)) r y
    have hW (a : D × Y.model) : W a =
        T (tangentD ℝ D P.model i.inc r a.1,a.2) :=
      reductionD (j := i.inc) (r := r) (q := Q.q)
        ((i.smooth r).mdifferentiableAt (by simp)) Q.holQ y a
    have hwz : W (AK.horizontal r b,0) = z := by
      rw [hW]
      change T (i.di r (AK.horizontal r b),0) = z
      rw [← hh]
      exact hz.symm
    have hwv : W (0,w) = v := by
      rw [hW]
      change T (tangentD ℝ D P.model i.inc r 0,w) = v
      rw [map_zero]
      exact hw
    rw [← hwz,← hwv]
    exact (hInd r y (AK.horizontal r b,0) (0,w)).trans (by
      simp [symplecticCoupling,productExterior,productVariation,coefficientDerivative,
        AK.kills])

include hh hInd in
/-- Relative holomorphicity of the orthogonal splitting needs only
the horizontal compatibility of the two connections and the pullback
formula on the reduction. -/
theorem orthogonal_associated_lift :
    ∃ L : ∀ x : X.carrier, TangentSequence.HorizontalLift
        (E := X.model) (B := S.model) Q.f x,
      OrthogonalLift S X Q.f η.form L ∧ RelativelyHolomorphic S X Q.f L := by
  refine ⟨(smoothAssociated Q A).val,?_,
    associated_relative (S := S) (H := H) (P := P) (Y := Y) (X := X) π Q A⟩
  intro x b
  obtain ⟨O,σ,τ,hO,hx,hσ,hτ⟩ := i.bundle.frames (Q.f x)
  let r := σ (Q.f x)
  have hp : Q.f x = π.proj (i.inc r) :=
    ((i.over r).trans (hσ (Q.f x) hx).1).symm
  obtain ⟨y,hy⟩ := frameOnto Q (i.inc r) x hp
  have h := orthogonal_at_frame (S := S) (H := H) (P := P) (Y := Y) (X := X)
    π i Q A AK hh η μ θ hInd r y b
  rw [hy] at h
  obtain ⟨hsplit,horth⟩ := h
  intro u
  constructor
  · intro hu
    rw [hu]
    exact ⟨hsplit,horth⟩
  · rintro ⟨hbase,hvert⟩
    have hnd := η.nondegenerate x
    change ∀ z : X.model, tangentD ℂ X.model S.model Q.f x z = 0 →
      (∀ v : X.model, tangentD ℂ X.model S.model Q.f x v = 0 →
        η.form x z v = 0) → z = 0 at hnd
    let z : X.model := ((smoothAssociated Q A).val x).val b
    let df : X.model →L[ℂ] S.model := tangentD ℂ X.model S.model Q.f x
    have he : df u = df z := hbase.trans hsplit.symm
    have hker : df (u - z) = 0 := (map_sub df u z).trans (sub_eq_zero.mpr he)
    have hrad (w : X.model) (hw : df w = 0) : η.form x (u - z) w = 0 := by
      rw [map_sub,sub_apply,hvert w hw,horth w hw,sub_self]
    exact sub_eq_zero.mp (hnd (u - z) hker hrad)

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
