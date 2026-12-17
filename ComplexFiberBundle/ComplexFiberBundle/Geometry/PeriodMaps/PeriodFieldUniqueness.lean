import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCotangentField
/-!
Uniqueness is stated for sections on entire chart domains. The defining
law quantifies over every local holomorphic extension of the Hodge vector.
-/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

abbrev FieldChart :=
  ∀ i : Sheet V, {w // w ∈ (V.cotangentAtlas.chart i).target} → E → (E × D k) × Cov k

def descended : FieldChart V := fun i w ξ => theta V i w.val ξ

def DescentLaw (A : FieldChart V) : Prop :=
  ∀ (i : Sheet V) (z : (E × D k) × D k) (hz : z ∈ (V.productAtlas.chart i).target)
    (a : E → D k), DifferentiableAt ℂ a z.1.1 → a z.1.1 = z.2 → ∀ ξ : E,
    A i ⟨V.localForward i z,hz⟩ ξ =
      fderiv ℂ (fun w => V.cotangentAtlas.chart i
        (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w))))) z
        ((0,((V.ch i.id).loc z.1.1).p
          (fderiv ℂ (fun x => ((V.ch i.id).loc x).j (a x)) z.1.1 ξ)),0)

theorem descent_law : DescentLaw V (descended V) := by
  intro i z hz a ha hu ξ
  have hx := ((V.ch i.id).target_iff z.1).mp (i.chart.1 hz)
  have h := (V.ch i.id).ks_extension hx ha ξ
  rw [hu] at h
  rw [h]
  change theta V i (V.localForward i z) ξ = _
  rw [theta_forward,← cotangentKS_apply V i hz ξ]
  exact (cotangentKS_unique V i hz ξ _ rfl).symm

theorem descent_unique : ∃! A : FieldChart V, DescentLaw V A := by
  refine ⟨descended V,descent_law V,?_⟩
  intro A hA
  funext i w ξ
  let z := V.localBackward i w.val
  have hz : z ∈ (V.productAtlas.chart i).target := w.property
  have H := (hA i z hz (fun _ => z.2) (differentiableAt_const _) rfl ξ).trans
    (descent_law V i z hz (fun _ => z.2) (differentiableAt_const _) rfl ξ).symm
  have e : (⟨V.localForward i z,hz⟩ : {u // u ∈ (V.cotangentAtlas.chart i).target}) = w := by
    apply Subtype.ext
    simp [z,localForward,localBackward]
  rw [e] at H
  exact H

/-- A holomorphic, linear, commuting vertical chart field with the
covariant overlap rule and the unique descent law. -/
def Descent : Prop :=
  DescentLaw V (descended V) ∧ (∃! A : FieldChart V, DescentLaw V A) ∧
  ∀ (i : Sheet V) (w : (E × D k) × Cov k), w ∈ (V.cotangentAtlas.chart i).target →
    (∀ ξ : E, DifferentiableAt ℂ
      (fun u : ((E × D k) × Cov k) × E => theta V i u.1 u.2) (w,ξ)) ∧
    (∀ ξ η : E, fderiv ℂ (fun u => theta V i u η) w (theta V i w ξ) = 0) ∧
    (∀ j : Sheet V, (V.cotangentAtlas.chart i).symm w ∈
      (V.cotangentAtlas.chart j).source → ∀ ξ : E,
      fderiv ℂ (fun u => V.cotangentAtlas.chart j ((V.cotangentAtlas.chart i).symm u)) w
        (theta V i w ξ) =
      theta V j (V.cotangentAtlas.chart j ((V.cotangentAtlas.chart i).symm w))
        (fderiv ℂ (fun x => (V.ch j.id).base ((V.ch i.id).base.symm x)) w.1.1 ξ)) ∧
    (∀ (ξ η : E) (r : ℂ), theta V i w (ξ + r • η) =
      theta V i w ξ + r • theta V i w η) ∧
    (∀ (ξ : E) (b : D k), theta V i ((w.1.1, b),w.2) ξ = theta V i w ξ)

theorem holomorphic_descent [FiniteDimensional ℂ E] : Descent V := by
  refine ⟨descent_law V,descent_unique V,fun i w hw => ⟨theta_hol V i hw,
    theta_commute V i w,fun j hj => theta_change V i j hw hj,?_,fun _ _ => rfl⟩⟩
  intro ξ η r
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (0 : E) = 0 + r • 0
    exact (by rw [smul_zero,add_zero])
  · simp [theta,Prod.smul_mk]
  · change (0 : Cov k) = 0 + r • 0
    ext v
    simp

end ComplexFiberBundle.Geometry.PeriodMaps
end
