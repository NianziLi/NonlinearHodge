import ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFieldSections

noncomputable section

open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.ComplexGeometry.Theorem237
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

/- Li–Sheng, proof of Corollary 3.8. These are the projected principal
   frames in the PrincipalGeometry convention of Theorem 2.37. The
   transition is computed on the original local section. Its action on
   the associated product chart is unchanged by the projection. -/

universe u

variable {R S G : ComplexManifold.{u}} [Group G.carrier]

variable {T H Y : ComplexManifold.{u}} [Group H.carrier]
  [MulAction G.carrier Y.carrier] [MulAction H.carrier Y.carrier]

/-- Reindex the entries using equality of the open chart domains. -/
def transferRows (P : PrincipalGeometry R S G) (Q : PrincipalGeometry T S H)
    (dom : (baseCover Q).U = (baseCover P).U)
    {U : Set S.carrier} {A : Type*} (b : Entries Q U A) : Entries P U A :=
  fun k s hs hk => b k s hs ⟨by
    rw [dom]
    exact hk.down⟩

/-- The direct-image sections agree under the projected product charts. -/
def verticalFrameEquiv (P : PrincipalGeometry R S G) (Q : PrincipalGeometry T S H)
    (h : HolomorphicAction G Y) (hQ : HolomorphicAction H Y)
    (d : FiniteDimensional ℂ (HField Y))
    (dom : (baseCover Q).U = (baseCover P).U)
    (act : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
      ∀ y : Y.carrier, transG Q k l s • y = transG P k l s • y)
    (U : Set S.carrier) (hU : IsOpen U) :
    verticalSections Q hQ d U hU ≃ₗ[ℂ] verticalSections P h d U hU where
  toFun w := ⟨transferRows P Q dom w.val, by
    have hw : w.val ∈ verticalSet Q Y U := w.property
    obtain ⟨f, hf, ef⟩ := hw
    change transferRows P Q dom w.val ∈ verticalSet P Y U
    exact ⟨f, (directImage_in_quotient_frames P Q dom act U f).mp hf,
      congrArg (transferRows P Q dom (U := U) (A := Y.carrier → Y.model)) ef⟩⟩
  invFun w := ⟨transferRows Q P dom.symm w.val, by
    have hw : w.val ∈ verticalSet P Y U := w.property
    obtain ⟨f, hf, ef⟩ := hw
    change transferRows Q P dom.symm w.val ∈ verticalSet Q Y U
    exact ⟨f, (directImage_in_quotient_frames P Q dom act U f).mpr hf,
      congrArg (transferRows Q P dom.symm (U := U) (A := Y.carrier → Y.model)) ef⟩⟩
  left_inv w := by
    apply Subtype.ext
    funext k s hs hk
    cases hk
    rfl
  right_inv w := by
    apply Subtype.ext
    funext k s hs hk
    cases hk
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation from the coefficient bundle of a projected principal
    presentation to the vertical direct image of the original bundle. -/
def projectedEvaluation (P : PrincipalGeometry R S G) (Q : PrincipalGeometry T S H)
    (h : HolomorphicAction G Y) (hQ : HolomorphicAction H Y)
    (d : FiniteDimensional ℂ (HField Y))
    (dom : (baseCover Q).U = (baseCover P).U)
    (act : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
      ∀ y : Y.carrier, transG Q k l s • y = transG P k l s • y)
    (U : Set S.carrier) (hU : IsOpen U) :
    holomorphicSections Q hQ U ≃ₗ[ℂ] verticalSections P h d U hU :=
  (sectionEvaluation Q hQ d U hU).trans (verticalFrameEquiv P Q h hQ d dom act U hU)

end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

end
