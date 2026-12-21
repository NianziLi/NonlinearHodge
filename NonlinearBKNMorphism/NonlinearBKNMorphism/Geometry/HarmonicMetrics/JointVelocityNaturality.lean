import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticFiberAction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.EquivariantFiberDerivative
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixPresentationExponential
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.JointZariskiCriterion
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.JointPolynomialHolomorphic
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSuspensions

/-! Proposition 5.22. Apply the regular representation criterion and
differentiate equivariance along a joint one-parameter subgroup. -/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance avTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance avModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance avCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance avCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

variable {B : KahlerBase.{0}} (X Y : ReductiveOfKahlerType B)
    (p : X.G.AnalyticPresentation) (q : Y.G.AnalyticPresentation)

def underlyingPair : p.G.carrier × q.G.carrier →* Ambient X Y where
  toFun z := ((p.e.symm z.1).val,(q.e.symm z.2).val)
  map_one' := by simp
  map_mul' x y := by simp

theorem underlyingPair_monodromy (γ : B.PiOne) :
    underlyingPair X Y p q (p.e (X.ρ γ),q.e (Y.ρ γ)) = pairedMonodromy X Y γ := by
  change ((p.e.symm (p.e (X.ρ γ))).val,(q.e.symm (q.e (Y.ρ γ))).val) = _
  rw [p.e.symm_apply_apply,q.e.symm_apply_apply]
  rfl

/-- Test the differential on the invariant column spaces of holomorphic
representations of the product. The two curves need only be regular at zero. -/
def JointVelocityTest (v : p.G.model) (w : q.G.model) : Prop :=
  ∀ (c : ℝ → p.G.carrier) (d : ℝ → q.G.carrier),
    c 0 = 1 → d 0 = 1 → ContinuousAt c 0 → ContinuousAt d 0 →
    HasDerivAt (fun t => chartAt p.G.model (1:p.G.carrier) (c t)) v 0 →
    HasDerivAt (fun t => chartAt q.G.model (1:q.G.carrier) (d t)) w 0 →
    ∀ n (A : p.G.carrier × q.G.carrier →* HMat n),
    ContMDiff 𝓘(ℂ,p.G.model) 𝓘(ℂ,HMat n) ∞ (fun g => A (g,1)) →
    ContMDiff 𝓘(ℂ,q.G.model) 𝓘(ℂ,HMat n) ∞ (fun h => A (1,h)) →
    ∀ k (C : Matrix (Fin n) (Fin k) ℂ), Function.Injective C.mulVec →
     (∀ γ, ∃ Z : HMat k, A (p.e (X.ρ γ),q.e (Y.ρ γ)) * C = C * Z ∧ IsUnit Z) →
     ∃ Z : HMat k, HasDerivAt (fun t => A (c t,d t) * C) (C * Z) 0

theorem admissible_velocity (F : FlatMorphism X Y) (hF : IsAdmissible F)
    (v : p.G.model) (w : q.G.model) (h : JointVelocityTest X Y p q v w)
    (y : X.Y.carrier) :
    let _ := X.analyticAction p
    let _ := Y.analyticAction q
    mfderiv 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) F.ψ y (actionField p.G X.Y v y) =
      actionField q.G Y.Y w (F.ψ y) := by
  let _ := X.analyticAction p
  let _ := Y.analyticAction q
  obtain ⟨c,_,hc,hcm,_,hct,hcv,hci⟩ := ReductiveGroup.AnalyticPresentation.oneParameter X.G p v
  obtain ⟨d,_,hd,hdm,_,hdt,hdw,hdi⟩ := ReductiveGroup.AnalyticPresentation.oneParameter Y.G q w
  let g := fun t => underlyingPair X Y p q (c t,d t)
  have h₀ : g 0 = 1 := by
    unfold g
    rw [hc,hd]
    exact map_one _
  have hm (t u : ℝ) : g (t+u) = g t * g u := by
    unfold g
    rw [hcm,hdm]
    exact map_mul _ (c t,d t) (c u,d u)
  have he (i : Slot X.G.n ⊕ Slot Y.G.n) :
      DifferentiableAt ℝ (fun t => productEntries (g t) i) 0 := by
    cases i with
    | inl i => exact hci i
    | inr i => exact hdi i
  have hg (t : ℝ) : g t ∈ jointMonodromyClosure X Y := by
    refine RegularOrbit.jointZariskiCriterion (pairedMonodromy X Y) g h₀ hm he ?_ t
    intro n A hA k C hi hs
    let T := A.comp (underlyingPair X Y p q)
    obtain ⟨ha,hb⟩ := polynomial_rep_holomorphic X.G Y.G p q A hA
    have hl : ContMDiff 𝓘(ℂ,p.G.model) 𝓘(ℂ,HMat n) ∞ (fun u => T (u,1)) := by
      change ContMDiff _ _ _ (fun u => A ((p.e.symm u).val,(q.e.symm 1).val))
      rw [map_one]
      exact ha
    have hr : ContMDiff 𝓘(ℂ,q.G.model) 𝓘(ℂ,HMat n) ∞ (fun u => T (1,u)) := by
      change ContMDiff _ _ _ (fun u => A ((p.e.symm 1).val,(q.e.symm u).val))
      rw [map_one]
      exact hb
    refine h c d hc hd hct hdt hcv hdw n T hl hr k C hi ?_
    intro γ
    unfold T
    rw [MonoidHom.comp_apply,underlyingPair_monodromy]
    exact hs γ
  apply equivariant_fiber_derivative p.G q.G X.Y Y.Y
    (X.analyticHolomorphic p) (Y.analyticHolomorphic q) F.ψ hc hd hct hdt hcv hdw y
  exact Eventually.of_forall fun t => joint_equivariant hF ⟨g t,hg t⟩ y

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
